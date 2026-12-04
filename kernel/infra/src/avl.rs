// Copyright (c) 2026 vivo Mobile Communication Co., Ltd.
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//       http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Allocation-free intrusive AVL trees over externally owned, stable nodes.
//!
//! Embed one [`AvlLink`] per index and select it with an [`Adapter`]. The tree
//! neither allocates nor frees nodes. Insertion, removal and ordered lookup are
//! O(log N); in-order traversal is O(N), with O(log N) recursive stack space.
//! Links are mutated through their own `UnsafeCell`, never through `&mut T`, so
//! separate links in one object can be managed under independent external locks.

use crate::intrusive::Adapter;
use core::{cell::UnsafeCell, cmp::Ordering, marker::PhantomData, ops::ControlFlow, ptr::NonNull};

struct Links<T> {
    left: Option<NonNull<T>>,
    right: Option<NonNull<T>>,
    height: u8,
}

impl<T> Links<T> {
    const fn new() -> Self {
        Self {
            left: None,
            right: None,
            height: 0,
        }
    }
}

/// An embedded link for one AVL index. A node may contain several such links.
pub struct AvlLink<T> {
    links: UnsafeCell<Links<T>>,
}

impl<T> AvlLink<T> {
    pub const fn new() -> Self {
        Self {
            links: UnsafeCell::new(Links::new()),
        }
    }

    /// Whether this link belongs to a tree, including a single-node tree.
    ///
    /// # Safety
    /// The caller must exclude concurrent modifications of this link.
    pub unsafe fn is_linked(&self) -> bool {
        // SAFETY: the caller excludes concurrent modification, so reading the
        // link through its `UnsafeCell` cannot race.
        unsafe { (*self.links.get()).height != 0 }
    }
}

impl<T> Default for AvlLink<T> {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InsertError {
    AlreadyLinked,
    DuplicateKey,
}

/// A non-owning AVL index whose adapter selects an embedded `AvlLink<T>`.
///
/// Dropping the tree does not detach or free nodes. Remove nodes before reusing
/// their links. Moving a tree does not move its nodes or invalidate its links.
pub struct AvlTree<T, A: Adapter<T>> {
    root: Option<NonNull<T>>,
    _adapter: PhantomData<A>,
}

// Sending or sharing the index also exposes the externally retained nodes.
// SAFETY: a `Send` tree moves ownership of the index; the adapter must also be
// `Send` and node links are only touched through the tree's exclusive API.
unsafe impl<T: Send + Sync, A: Adapter<T> + Send> Send for AvlTree<T, A> {}
// SAFETY: shared access only reads the root pointer; node link mutation is
// routed through `AvlLink`'s `UnsafeCell` under the caller's external locking.
unsafe impl<T: Sync, A: Adapter<T> + Sync> Sync for AvlTree<T, A> {}

impl<T, A: Adapter<T>> Default for AvlTree<T, A> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T, A: Adapter<T>> AvlTree<T, A> {
    pub const fn new() -> Self {
        Self {
            root: None,
            _adapter: PhantomData,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.root.is_none()
    }

    /// # Safety
    /// `node` must point to a live `T` whose `A::offset()` selects an
    /// initialized `AvlLink<T>`, and the caller must own or share that link
    /// according to the tree's locking contract.
    unsafe fn links(node: NonNull<T>) -> *mut Links<T> {
        // SAFETY: the caller ensures `node` is live and `A::offset()` lands on
        // an initialized `AvlLink<T>` within the same allocation.
        let link = unsafe { node.as_ptr().cast::<u8>().add(A::offset()) }.cast::<AvlLink<T>>();
        // SAFETY: `link` is a valid `AvlLink<T>`; the returned `UnsafeCell`
        // pointer is only used under the caller's link-exclusivity contract.
        unsafe { (*link).links.get() }
    }

    /// # Safety
    /// Every node on the path must be linked in this tree and the caller must
    /// hold the link-exclusivity guarantee; `node` is only read.
    unsafe fn height(node: Option<NonNull<T>>) -> i16 {
        node.map_or(0, |node| {
            // SAFETY: a linked node's offset link is initialized and live.
            let links = unsafe { Self::links(node) };
            // SAFETY: the caller excludes concurrent mutation of this link.
            (unsafe { (*links).height }) as i16
        })
    }

    /// # Safety
    /// `node` must be a live linked node and the caller must have exclusive
    /// access to its selected link.
    unsafe fn update(node: NonNull<T>) {
        // SAFETY: `node` is live and its link is initialized.
        let links = unsafe { Self::links(node) };
        // SAFETY: the caller has exclusive link access, so no read/write races.
        let left = unsafe { (*links).left };
        // SAFETY: same exclusive-access contract as above.
        let right = unsafe { (*links).right };
        // SAFETY: children (if any) are linked nodes owned by the same caller.
        let h = (1 + unsafe { Self::height(left) }.max(unsafe { Self::height(right) })) as u8;
        // SAFETY: exclusive access to this node's link.
        unsafe {
            (*links).height = h;
        }
    }

    /// # Safety
    /// `node` must be a live linked node with a linked right child, and the
    /// caller must have exclusive access to both links.
    unsafe fn rotate_left(node: NonNull<T>) -> NonNull<T> {
        // SAFETY: `node` is live with an initialized link.
        let links = unsafe { Self::links(node) };
        // SAFETY: the caller guarantees a linked right child exists.
        let top = unsafe { (*links).right }.unwrap();
        // SAFETY: `top` is a live linked node.
        let top_links = unsafe { Self::links(top) };
        // SAFETY: exclusive link access as guaranteed by the caller.
        let moved = unsafe { (*top_links).left };
        // SAFETY: exclusive link access; rewiring only touches the two links.
        unsafe {
            (*links).right = moved;
        }
        // SAFETY: same exclusive-access contract.
        unsafe {
            (*top_links).left = Some(node);
        }
        // SAFETY: both nodes remain live and exclusively owned by the caller.
        unsafe {
            Self::update(node);
        }
        // SAFETY: same.
        unsafe {
            Self::update(top);
        }
        top
    }

    /// # Safety
    /// `node` must be a live linked node with a linked left child, and the
    /// caller must have exclusive access to both links.
    unsafe fn rotate_right(node: NonNull<T>) -> NonNull<T> {
        // SAFETY: `node` is live with an initialized link.
        let links = unsafe { Self::links(node) };
        // SAFETY: the caller guarantees a linked left child exists.
        let top = unsafe { (*links).left }.unwrap();
        // SAFETY: `top` is a live linked node.
        let top_links = unsafe { Self::links(top) };
        // SAFETY: exclusive link access as guaranteed by the caller.
        let moved = unsafe { (*top_links).right };
        // SAFETY: exclusive link access; rewiring only touches the two links.
        unsafe {
            (*links).left = moved;
        }
        // SAFETY: same exclusive-access contract.
        unsafe {
            (*top_links).right = Some(node);
        }
        // SAFETY: both nodes remain live and exclusively owned by the caller.
        unsafe {
            Self::update(node);
        }
        // SAFETY: same.
        unsafe {
            Self::update(top);
        }
        top
    }

    /// # Safety
    /// `node` must be a live linked node whose subtree is exclusively owned by
    /// the caller; any linked children are also live and readable.
    unsafe fn balance(node: NonNull<T>) -> NonNull<T> {
        // SAFETY: `node` is live and exclusively owned; update refreshes height.
        unsafe {
            Self::update(node);
        }
        // SAFETY: `node` is live with an initialized link.
        let links = unsafe { Self::links(node) };
        // SAFETY: children are live linked nodes owned by the caller.
        let balance =
            unsafe { Self::height((*links).left) } - unsafe { Self::height((*links).right) };
        if balance > 1 {
            // SAFETY: a balance > 1 implies a linked left child.
            let child = unsafe { (*links).left }.unwrap();
            // SAFETY: `child` is live and belongs to the caller's subtree.
            let child_links = unsafe { Self::links(child) };
            // SAFETY: grandchildren are live and readable.
            if unsafe { Self::height((*child_links).left) }
                < unsafe { Self::height((*child_links).right) }
            {
                // SAFETY: `child` is live with a linked right child.
                let rotated = unsafe { Self::rotate_left(child) };
                // SAFETY: exclusive link access on `node`.
                unsafe {
                    (*links).left = Some(rotated);
                }
            }
            // SAFETY: `node` is live with a linked left child.
            return unsafe { Self::rotate_right(node) };
        }
        if balance < -1 {
            // SAFETY: a balance < -1 implies a linked right child.
            let child = unsafe { (*links).right }.unwrap();
            // SAFETY: `child` is live and belongs to the caller's subtree.
            let child_links = unsafe { Self::links(child) };
            // SAFETY: grandchildren are live and readable.
            if unsafe { Self::height((*child_links).right) }
                < unsafe { Self::height((*child_links).left) }
            {
                // SAFETY: `child` is live with a linked left child.
                let rotated = unsafe { Self::rotate_right(child) };
                // SAFETY: exclusive link access on `node`.
                unsafe {
                    (*links).right = Some(rotated);
                }
            }
            // SAFETY: `node` is live with a linked right child.
            return unsafe { Self::rotate_left(node) };
        }
        node
    }

    /// Insert a node, rejecting a linked node or an equal key without mutation.
    ///
    /// # Safety
    /// `A::offset()` must select an initialized `AvlLink<T>` in every node. The
    /// caller must keep nodes alive at stable addresses until removal or the
    /// tree's last use, and serialize all access to this selected link, including
    /// access through other trees. Comparisons must define a consistent total
    /// order; ordering fields must stay immutable while linked. Shared node
    /// references must permit link mutation through `AvlLink`'s `UnsafeCell`.
    pub unsafe fn insert<F>(&mut self, node: NonNull<T>, compare: F) -> Result<(), InsertError>
    where
        F: Fn(&T, &T) -> Ordering,
    {
        // SAFETY: the outer `insert` contract guarantees every node is live,
        // stably addressed, and exclusively linked; the traversal only mutates
        // links of nodes it reached from `root`.
        //
        /// # Safety
        /// `root` must be a node linked in this tree (or `None`), `node` must be
        /// a live unlinked node with the same `A::offset()` layout, and the
        /// caller must hold exclusive access to every link on the path.
        unsafe fn add<T, A: Adapter<T>, F: Fn(&T, &T) -> Ordering>(
            root: Option<NonNull<T>>,
            node: NonNull<T>,
            compare: &F,
        ) -> Result<NonNull<T>, InsertError> {
            let Some(root) = root else {
                // SAFETY: `node` is a live, unlinked node per `insert`.
                let links = unsafe { AvlTree::<T, A>::links(node) };
                // SAFETY: exclusive link access; this is the node being added.
                unsafe {
                    (*links).height = 1;
                }
                return Ok(node);
            };
            // SAFETY: `root` is a live linked node on the search path.
            let links = unsafe { AvlTree::<T, A>::links(root) };
            // SAFETY: both nodes are live and owned by the caller.
            let node_ref = unsafe { node.as_ref() };
            // SAFETY: `root` is live, as established above.
            let root_ref = unsafe { root.as_ref() };
            match compare(node_ref, root_ref) {
                Ordering::Less => {
                    // SAFETY: the left child (if any) is a live linked node.
                    let child = unsafe { (*links).left };
                    // SAFETY: recursion upholds the same live/exclusive contract.
                    let next = unsafe { add::<T, A, F>(child, node, compare)? };
                    // SAFETY: exclusive link access on `root`.
                    unsafe {
                        (*links).left = Some(next);
                    }
                }
                Ordering::Greater => {
                    // SAFETY: the right child (if any) is a live linked node.
                    let child = unsafe { (*links).right };
                    // SAFETY: recursion upholds the same live/exclusive contract.
                    let next = unsafe { add::<T, A, F>(child, node, compare)? };
                    // SAFETY: exclusive link access on `root`.
                    unsafe {
                        (*links).right = Some(next);
                    }
                }
                Ordering::Equal => return Err(InsertError::DuplicateKey),
            }
            // SAFETY: `root` is live with an exclusively owned subtree.
            unsafe { Ok(AvlTree::<T, A>::balance(root)) }
        }
        // SAFETY: `node` is live with an initialized link.
        let links = unsafe { Self::links(node) };
        // SAFETY: the caller serializes link access, so the height read is race-free.
        if unsafe { (*links).height } != 0 {
            return Err(InsertError::AlreadyLinked);
        }
        // SAFETY: `self.root`, if any, is a live linked node owned by this tree.
        self.root = Some(unsafe { add::<T, A, F>(self.root, node, &compare)? });
        Ok(())
    }

    /// Find a node in O(log N). `compare(node)` compares the sought key with
    /// that node's key, using the same ordering as insertion.
    pub fn find<F: Fn(&T) -> Ordering>(&self, compare: F) -> Option<NonNull<T>> {
        let mut next = self.root;
        while let Some(node) = next {
            // SAFETY: `find` only reads. `node` reached from the root is a live
            // linked node; the tree is not mutated during the search, and the
            // caller upholds the link-exclusivity contract for readers.
            unsafe {
                let links = Self::links(node);
                match compare(node.as_ref()) {
                    Ordering::Less => next = (*links).left,
                    Ordering::Greater => next = (*links).right,
                    Ordering::Equal => return Some(node),
                }
            }
        }
        None
    }

    /// Remove and detach a node in O(log N), using the same key comparison as
    /// `find`. The caller regains exclusive ownership of the selected link.
    pub fn remove<F: Fn(&T) -> Ordering>(&mut self, compare: F) -> Option<NonNull<T>> {
        /// Detach the minimum node of a subtree, returning the repaired subtree
        /// root and the removed node.
        ///
        /// # Safety
        /// `node` must be a live linked node whose whole subtree is exclusively
        /// owned by this call; every child is a live linked node in the same
        /// tree.
        unsafe fn minimum<T, A: Adapter<T>>(node: NonNull<T>) -> (Option<NonNull<T>>, NonNull<T>) {
            // SAFETY: `node` is live with an initialized link.
            let links = unsafe { AvlTree::<T, A>::links(node) };
            // SAFETY: the left child (if any) is a live linked node owned here.
            if let Some(left) = unsafe { (*links).left } {
                // SAFETY: `left` is a live linked subtree under the same contract.
                let (left, found) = unsafe { minimum::<T, A>(left) };
                // SAFETY: exclusive link access on `node`.
                unsafe {
                    (*links).left = left;
                }
                // SAFETY: `node` remains live with an exclusively owned subtree.
                (Some(unsafe { AvlTree::<T, A>::balance(node) }), found)
            } else {
                // SAFETY: exclusive link access; the right subtree becomes the
                // replacement root and is still owned by the caller.
                (unsafe { (*links).right }, node)
            }
        }
        /// Remove the node matching `compare`, repairing the tree on the way back
        /// up.
        ///
        /// # Safety
        /// `root` (if any) must be a live linked node whose entire subtree is
        /// exclusively owned by this call.
        unsafe fn take<T, A: Adapter<T>, F: Fn(&T) -> Ordering>(
            root: Option<NonNull<T>>,
            compare: &F,
            found: &mut Option<NonNull<T>>,
        ) -> Option<NonNull<T>> {
            let root = root?;
            // SAFETY: `root` is live with an initialized link.
            let links = unsafe { AvlTree::<T, A>::links(root) };
            // SAFETY: `root` is a live linked node.
            let root_ref = unsafe { root.as_ref() };
            match compare(root_ref) {
                Ordering::Less => {
                    // SAFETY: the left child (if any) is a live linked node.
                    let child = unsafe { (*links).left };
                    // SAFETY: recursion upholds the live/exclusive contract.
                    let next = unsafe { take::<T, A, F>(child, compare, found) };
                    // SAFETY: exclusive link access on `root`.
                    unsafe {
                        (*links).left = next;
                    }
                }
                Ordering::Greater => {
                    // SAFETY: the right child (if any) is a live linked node.
                    let child = unsafe { (*links).right };
                    // SAFETY: recursion upholds the live/exclusive contract.
                    let next = unsafe { take::<T, A, F>(child, compare, found) };
                    // SAFETY: exclusive link access on `root`.
                    unsafe {
                        (*links).right = next;
                    }
                }
                Ordering::Equal => {
                    *found = Some(root);
                    // SAFETY: exclusive link access; capture both children
                    // before clearing `root`'s link.
                    let (left, right) = (unsafe { (*links).left }, unsafe { (*links).right });
                    // SAFETY: `root` is live and now detached; overwriting its
                    // link resets it to the unlinked state for reuse.
                    unsafe {
                        links.write(Links::new());
                    }
                    return match (left, right) {
                        (None, right) => right,
                        (left, None) => left,
                        (left, Some(right)) => {
                            // SAFETY: `right` is a live linked subtree owned here.
                            let (right, top) = unsafe { minimum::<T, A>(right) };
                            // SAFETY: `top` is a live linked node.
                            let top_links = unsafe { AvlTree::<T, A>::links(top) };
                            // SAFETY: exclusive link access on `top`.
                            unsafe {
                                (*top_links).left = left;
                            }
                            // SAFETY: same exclusive-access contract.
                            unsafe {
                                (*top_links).right = right;
                            }
                            // SAFETY: `top` remains live and exclusively owned.
                            Some(unsafe { AvlTree::<T, A>::balance(top) })
                        }
                    };
                }
            }
            // SAFETY: `root` is live with an exclusively owned subtree.
            Some(unsafe { AvlTree::<T, A>::balance(root) })
        }
        let mut found = None;
        // SAFETY: `self.root`, if any, is a live linked node owned by this tree,
        // and `remove` has `&mut self`, so the whole subtree is exclusive.
        unsafe { self.root = take::<T, A, F>(self.root, &compare, &mut found) };
        found
    }

    /// Visit nodes in key order, stopping immediately on `ControlFlow::Break`.
    /// This traversal allocates no memory and uses O(log N) stack space.
    pub fn try_for_each<B, F: FnMut(&T) -> ControlFlow<B>>(&self, mut visit: F) -> ControlFlow<B> {
        /// In-order visit of a subtree.
        ///
        /// # Safety
        /// `node` (if any) must be a live linked node whose subtree is owned by
        /// the enclosing tree; the caller must not mutate links during the walk.
        unsafe fn walk<T, A: Adapter<T>, B, F: FnMut(&T) -> ControlFlow<B>>(
            node: Option<NonNull<T>>,
            visit: &mut F,
        ) -> ControlFlow<B> {
            if let Some(node) = node {
                // SAFETY: `node` is a live linked node.
                let links = unsafe { AvlTree::<T, A>::links(node) };
                // SAFETY: the left child (if any) is a live linked node.
                let left = unsafe { (*links).left };
                // SAFETY: recursion upholds the live/immutable contract.
                unsafe { walk::<T, A, B, F>(left, visit) }?;
                // SAFETY: `node` is live and not mutated during the walk.
                let node_ref = unsafe { node.as_ref() };
                visit(node_ref)?;
                // SAFETY: the right child (if any) is a live linked node.
                let right = unsafe { (*links).right };
                // SAFETY: recursion upholds the live/immutable contract.
                return unsafe { walk::<T, A, B, F>(right, visit) };
            }
            ControlFlow::Continue(())
        }
        // SAFETY: `self.root`, if any, is a live linked node owned by this tree,
        // and `&self` guarantees no concurrent link mutation.
        unsafe { walk::<T, A, B, F>(self.root, &mut visit) }
    }
}

#[cfg(test)]
#[path = "avl/tests.rs"]
mod tests;
