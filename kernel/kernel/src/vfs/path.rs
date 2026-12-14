// Copyright (c) 2025 vivo Mobile Communication Co., Ltd.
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

//! Provides utility functions for path processing
use crate::{
    error::{code, Error},
    vfs::{
        dcache::{Dcache, SYMLINK_MAX},
        file::{AccessMode, File, OpenFlags},
        inode_mode::{mode_t, InodeFileType, InodeMode},
        root::get_root_dir,
    },
};
use alloc::{string::String, sync::Arc};
use spin::{Mutex as SpinMutex, Once};

// FIXME: move WORKING_DIR to FsEnv
static WORKING_DIR: Once<SpinMutex<Arc<Dcache>>> = Once::new();

pub fn get_working_dir() -> Arc<Dcache> {
    WORKING_DIR
        .call_once(|| {
            let dir: &'static Arc<Dcache> = get_root_dir();
            SpinMutex::new(dir.clone())
        })
        .lock()
        .clone()
}

pub fn set_working_dir(dir: Arc<Dcache>) -> Result<(), Error> {
    let mut working_dir = WORKING_DIR.get().unwrap().lock();
    *working_dir = dir;
    Ok(())
}

enum FilePath<'a> {
    Absolute(&'a str),
    Relative(&'a str),
}

impl<'a> FilePath<'a> {
    pub fn new(path: &'a str) -> Self {
        if path.starts_with('/') {
            FilePath::Absolute(path)
        } else {
            FilePath::Relative(path)
        }
    }
}

/// Maximum number of symbolic links followed during one path lookup.
const MAX_SYMLINK_DEPTH: usize = 8;

/// Resolve `path` to a dcache entry, following symbolic links.
pub fn lookup_path(path: &str) -> Option<Arc<Dcache>> {
    lookup_path_follow(path, true).ok()
}

/// Resolve `path` to a dcache entry.
///
/// Symbolic links met before the final component are always followed. The
/// final component is followed only when `follow` is true; otherwise a
/// symbolic link is returned as-is. Fails with `ELOOP` when the link chain
/// exceeds `MAX_SYMLINK_DEPTH`.
pub fn lookup_path_follow(path: &str, follow: bool) -> Result<Arc<Dcache>, Error> {
    let root = get_root_dir().clone();
    match FilePath::new(path) {
        FilePath::Absolute(path) => lookup_in_dir(&root, root.clone(), path, follow),
        FilePath::Relative(path) => lookup_in_dir(&root, get_working_dir(), path, follow),
    }
}

pub fn find_parent_and_name(path: &str) -> Option<(Arc<Dcache>, &str)> {
    match FilePath::new(path) {
        FilePath::Relative(path) => {
            let (parent, name) = split_path(path)?;
            let dir = get_working_dir();
            let root = get_root_dir().clone();
            let parent = lookup_in_dir(&root, dir, parent, true).ok()?;
            Some((parent, name))
        }
        FilePath::Absolute(path) => {
            let (parent, name) = split_path(path)?;
            let root = get_root_dir().clone();
            let parent = lookup_in_dir(&root, root.clone(), parent, true).ok()?;
            Some((parent, name))
        }
    }
}

pub fn open_path(path: &str, flags: i32, mode: mode_t) -> Result<File, Error> {
    let open_flags = OpenFlags::from_bits_truncate(flags);
    let access_mode = AccessMode::from(flags);
    let follow = !open_flags.contains(OpenFlags::O_NOFOLLOW);
    let dcache = match lookup_path_follow(path, follow) {
        Ok(dcache) => {
            if dcache.type_() == InodeFileType::SymLink {
                return Err(code::ELOOP);
            }
            if open_flags.contains(OpenFlags::O_CREAT) && open_flags.contains(OpenFlags::O_EXCL) {
                return Err(code::EEXIST);
            }
            if open_flags.contains(OpenFlags::O_DIRECTORY)
                && dcache.type_() != InodeFileType::Directory
            {
                return Err(code::ENOTDIR);
            }
            dcache
        }
        Err(err) => {
            // Only a missing final component may be created. A dangling
            // symbolic link, a link loop or a non-directory in the middle of
            // the path keeps its own error.
            if !open_flags.contains(OpenFlags::O_CREAT) || err != code::ENOENT {
                return Err(err);
            }
            if open_flags.contains(OpenFlags::O_DIRECTORY) || path.ends_with('/') {
                return Err(code::ENOTDIR);
            }
            let Some((parent, name)) = find_parent_and_name(path) else {
                return Err(code::ENOENT);
            };
            if !parent.mode().is_writable() {
                return Err(code::EACCES);
            }

            parent.new_child(name, InodeFileType::Regular, InodeMode::from(mode), || None)?
        }
    };
    // Linux applies O_TRUNC only to regular files. Device nodes and other
    // special files ignore it, which allows shell redirection such as
    // `echo 1 > /dev/led_b` to open a character device successfully.
    if open_flags.contains(OpenFlags::O_TRUNC)
        && access_mode.is_writable()
        && dcache.type_().is_regular_file()
    {
        dcache.inode().resize(0)?;
    }

    let file = File::new(dcache, AccessMode::from(flags), open_flags)?;
    Ok(file)
}

/// Split path into parent directory and filename
/// Returns (parent_path, file_name) or None
pub fn split_path(path: &str) -> Option<(&str, &str)> {
    if path.is_empty() {
        return None;
    }

    let (path_clean, end_with_slash) = match path.strip_suffix('/') {
        Some(p) => (p, true),
        None => (path, false),
    };

    if path_clean.is_empty() {
        return Some(("/", "."));
    }

    match path_clean.rsplit_once('/') {
        Some((parent, name)) => {
            let parent = if parent.is_empty() { "/" } else { parent };
            let name = if end_with_slash {
                &path[parent.len() + 1..]
            } else {
                name
            };
            Some((parent, name))
        }
        None => Some((".", path_clean)),
    }
}

/// Normalize path by removing "." and ".."
/// Returns normalized path or None
pub fn normalize_path(path: &str) -> Option<String> {
    if path.is_empty() {
        return None;
    }

    let is_absolute = path.starts_with('/');
    let mut result = String::with_capacity(path.len());
    let mut skip_count = 0;

    // Process path components in reverse order to handle ".." correctly
    for component in path.split('/').rev() {
        match component {
            "" | "." => continue,
            ".." => {
                skip_count += 1;
            }
            _ => {
                if skip_count > 0 {
                    skip_count -= 1;
                } else {
                    if !result.is_empty() {
                        result.insert(0, '/');
                    }
                    result.insert_str(0, component);
                }
            }
        }
    }

    // Handle remaining ".." for relative paths
    if !is_absolute {
        for _ in 0..skip_count {
            if !result.is_empty() {
                result.insert(0, '/');
            }
            result.insert_str(0, "..");
        }
    }

    // Handle empty result
    if result.is_empty() {
        result = if is_absolute {
            String::from("/")
        } else {
            String::from(".")
        };
    } else if is_absolute {
        result.insert(0, '/');
    }

    Some(result)
}

/// Join two paths
/// If path is absolute path then return path directly
pub fn join_path(base: &str, path: &str) -> Option<String> {
    if base.is_empty() {
        return normalize_path(path);
    }

    if path.starts_with('/') {
        return normalize_path(path);
    }

    let mut joined = String::from(base);
    if !base.ends_with('/') {
        joined.push('/');
    }
    joined.push_str(path);

    normalize_path(&joined)
}

/// Check if the path is valid
pub fn is_valid_path(path: &str) -> bool {
    if path.is_empty() {
        return false;
    }

    if path == "/" {
        return true;
    }

    let mut iter = path.split('/');

    // Handle absolute path
    if path.starts_with('/') {
        // First component should be empty for absolute path
        if !iter.next().unwrap_or("").is_empty() {
            return false;
        }
    }

    for component in iter {
        if component.is_empty() || component.contains('\0') {
            return false;
        }
    }

    true
}

/// Resolve `path` starting from the directory `dir`.
///
/// `dir` must be a directory. An empty `path` resolves to `dir` itself.
/// Absolute symbolic-link targets restart from `root`. Symbolic links are
/// followed as described on [`lookup_path_follow`].
fn lookup_in_dir(
    root: &Arc<Dcache>,
    dir: Arc<Dcache>,
    path: &str,
    follow: bool,
) -> Result<Arc<Dcache>, Error> {
    let mut current = dir;
    // Path still to walk. A symbolic link replaces it with its own target
    // followed by whatever was left, so it has to be an owned string.
    let mut rest = String::from(path);
    let mut cursor = 0usize;
    let mut depth = 0usize;

    loop {
        let Some((name, next)) = next_component(&rest, cursor) else {
            return Ok(current);
        };
        cursor = next;
        let has_more = peek_has_component(&rest, cursor);
        let entry = current.lookup(name)?;
        let is_symlink = entry.type_() == InodeFileType::SymLink;
        if !is_symlink || (!follow && !has_more) {
            if has_more && entry.type_() != InodeFileType::Directory {
                return Err(code::ENOTDIR);
            }
            current = entry;
            continue;
        }

        // Follow the symbolic link: its target takes the place of the link.
        depth += 1;
        if depth > MAX_SYMLINK_DEPTH {
            return Err(code::ELOOP);
        }
        let target = read_symlink(&entry)?;
        rest = if has_more {
            let tail = rest[cursor..].trim_start_matches('/');
            alloc::format!("{target}/{tail}")
        } else {
            target
        };
        cursor = 0;
        // A relative target is resolved against the directory containing
        // the link; an absolute one restarts at the root.
        if rest.starts_with('/') {
            current = root.clone();
        } else {
            current = entry.parent().unwrap_or_else(|| root.clone());
        }
    }
}

/// Split off the first path component of `rest` at or after `cursor`.
///
/// Returns the component and the offset just past its separating `/`, or
/// `None` when nothing is left.
fn next_component(rest: &str, cursor: usize) -> Option<(&str, usize)> {
    let trimmed = rest[cursor..].trim_start_matches('/');
    if trimmed.is_empty() {
        return None;
    }
    let start = rest.len() - trimmed.len();
    match trimmed.split_once('/') {
        Some((name, _)) => Some((name, start + name.len() + 1)),
        None => Some((trimmed, rest.len())),
    }
}

/// Whether another component remains in `rest` at or after `cursor`.
fn peek_has_component(rest: &str, cursor: usize) -> bool {
    !rest[cursor..].trim_start_matches('/').is_empty()
}

/// Read the target path of a symbolic link dcache entry.
fn read_symlink(entry: &Arc<Dcache>) -> Result<String, Error> {
    let len = entry.size();
    if len > SYMLINK_MAX {
        return Err(code::ENAMETOOLONG);
    }
    let mut buf = alloc::vec![0u8; len];
    let n = entry.inode().readlink(&mut buf)?;
    if n > buf.len() {
        return Err(code::EIO);
    }
    buf.truncate(n);
    let target = String::from_utf8(buf).map_err(|_| code::EIO)?;
    if target.is_empty() {
        return Err(code::ENOENT);
    }
    Ok(target)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::vfs::{fs::FileSystem, inode::InodeOps};
    use alloc::{format, string::ToString};
    use blueos_test_macro::test;
    #[cfg(use_defmt)]
    use defmt::println;
    #[cfg(not(use_defmt))]
    use semihosting::println;

    /// Build a tmpfs directory tree with symbolic links for resolver tests.
    fn symlink_tree() -> Arc<Dcache> {
        use crate::vfs::tmpfs::TmpFileSystem;
        let fs = TmpFileSystem::new();
        let root = Dcache::new_root(fs.root_inode());
        let dir = root
            .new_child(
                "dir",
                InodeFileType::Directory,
                InodeMode::from(0o755),
                || None,
            )
            .unwrap();
        dir.new_child(
            "real",
            InodeFileType::Regular,
            InodeMode::from(0o644),
            || None,
        )
        .unwrap();
        dir.new_symlink("to_real", "real").unwrap();
        dir.new_symlink("to_root", "/").unwrap();
        dir.new_symlink("up", "../dir/real").unwrap();
        root.new_symlink("abs", "/dir/real").unwrap();
        root.new_symlink("rel", "dir/real").unwrap();
        root.new_symlink("through", "/dir").unwrap();
        root.new_symlink("chain", "rel").unwrap();
        root.new_symlink("loop_a", "loop_b").unwrap();
        root.new_symlink("loop_b", "loop_a").unwrap();
        root.new_symlink("dangling", "missing").unwrap();
        root
    }

    fn from_root(root: &Arc<Dcache>, path: &str, follow: bool) -> Result<Arc<Dcache>, Error> {
        lookup_in_dir(root, root.clone(), path, follow)
    }

    /// Resolve `path` and identify the result by the path of the real entry
    /// it shares an inode with.
    fn resolve(root: &Arc<Dcache>, path: &str) -> Result<String, Error> {
        let entry = from_root(root, path, true)?;
        for probe in ["dir", "dir/real"] {
            if let Ok(other) = from_root(root, probe, true)
                && Arc::ptr_eq(other.inode(), entry.inode())
            {
                return Ok(probe.to_string());
            }
        }
        if Arc::ptr_eq(root.inode(), entry.inode()) {
            return Ok("/".to_string());
        }
        Ok(format!("<other {:?}>", entry.type_()))
    }

    fn inode_of(root: &Arc<Dcache>, path: &str, follow: bool) -> Arc<dyn InodeOps> {
        from_root(root, path, follow).unwrap().inode().clone()
    }

    #[test]
    fn symlink_final_component_is_followed() {
        let root = symlink_tree();
        assert_eq!(resolve(&root, "abs").unwrap(), "dir/real");
        assert_eq!(resolve(&root, "rel").unwrap(), "dir/real");
        assert_eq!(resolve(&root, "chain").unwrap(), "dir/real");
        assert_eq!(resolve(&root, "dir/to_real").unwrap(), "dir/real");
    }

    #[test]
    fn symlink_target_is_relative_to_link_directory() {
        let root = symlink_tree();
        // `up` lives in /dir, so `..` is resolved from /dir, not from /.
        assert_eq!(resolve(&root, "dir/up").unwrap(), "dir/real");
        assert_eq!(resolve(&root, "dir/to_root/dir/real").unwrap(), "dir/real");
    }

    #[test]
    fn symlink_in_middle_of_path_is_followed() {
        let root = symlink_tree();
        assert_eq!(resolve(&root, "through/real").unwrap(), "dir/real");
        assert_eq!(resolve(&root, "through/to_real").unwrap(), "dir/real");
    }

    #[test]
    fn symlink_without_follow_returns_link_itself() {
        let root = symlink_tree();
        let link = from_root(&root, "abs", false).unwrap();
        assert_eq!(link.type_(), InodeFileType::SymLink);
        // Intermediate links are always followed, even without `follow`.
        let real = from_root(&root, "through/real", false).unwrap();
        assert_eq!(real.type_(), InodeFileType::Regular);
    }

    #[test]
    fn symlink_loop_reports_eloop() {
        let root = symlink_tree();
        assert_eq!(resolve(&root, "loop_a"), Err(code::ELOOP));
    }

    #[test]
    fn dangling_symlink_reports_enoent() {
        let root = symlink_tree();
        assert_eq!(resolve(&root, "dangling"), Err(code::ENOENT));
        assert_eq!(resolve(&root, "dangling/x"), Err(code::ENOENT));
    }

    #[test]
    fn non_directory_in_middle_reports_enotdir() {
        let root = symlink_tree();
        assert_eq!(resolve(&root, "dir/real/x"), Err(code::ENOTDIR));
        // A link to a file cannot be traversed further.
        assert_eq!(resolve(&root, "abs/x"), Err(code::ENOTDIR));
    }

    #[test]
    fn plain_lookup_is_unchanged() {
        let root = symlink_tree();
        assert_eq!(resolve(&root, "").unwrap(), "/");
        assert_eq!(resolve(&root, "dir").unwrap(), "dir");
        assert_eq!(resolve(&root, "dir/real").unwrap(), "dir/real");
        assert_eq!(resolve(&root, "./dir//real").unwrap(), "dir/real");
        assert_eq!(resolve(&root, "missing"), Err(code::ENOENT));
    }

    #[test]
    fn readlink_exposes_target_bytes() {
        let root = symlink_tree();
        let mut buf = [0u8; 64];
        let link = inode_of(&root, "abs", false);
        let n = link.readlink(&mut buf).unwrap();
        assert_eq!(&buf[..n], b"/dir/real");
        // A short buffer yields a truncated target rather than an error.
        let n = link.readlink(&mut buf[..4]).unwrap();
        assert_eq!(&buf[..n], b"/dir");
        // Regular files are not symbolic links.
        assert_eq!(
            inode_of(&root, "dir/real", true).readlink(&mut buf),
            Err(code::EINVAL)
        );
    }

    #[test]
    fn test_is_valid_path() {
        // Valid paths
        assert!(is_valid_path("/"));
        assert!(is_valid_path("/usr"));
        assert!(is_valid_path("/usr/bin"));
        assert!(is_valid_path("usr/bin"));
        assert!(is_valid_path("./usr/bin"));
        assert!(is_valid_path("../usr/bin"));

        // Invalid paths
        assert!(!is_valid_path(""));
        assert!(!is_valid_path("//"));
        assert!(!is_valid_path("/usr//bin"));
        assert!(!is_valid_path("/usr/\0bin"));
        assert!(!is_valid_path("usr//bin"));
    }

    #[test]
    fn test_normalize_path() {
        // Absolute paths
        assert_eq!(normalize_path("/"), Some("/".to_string()));
        assert_eq!(normalize_path("/usr/bin"), Some("/usr/bin".to_string()));
        assert_eq!(normalize_path("/usr/./bin"), Some("/usr/bin".to_string()));
        assert_eq!(normalize_path("/usr/../bin"), Some("/bin".to_string()));
        assert_eq!(normalize_path("/usr/../../bin"), Some("/bin".to_string()));

        // Relative paths
        assert_eq!(normalize_path("usr/bin"), Some("usr/bin".to_string()));
        assert_eq!(normalize_path("./usr/bin"), Some("usr/bin".to_string()));
        assert_eq!(normalize_path("../usr/bin"), Some("../usr/bin".to_string()));
        assert_eq!(normalize_path("usr/./bin"), Some("usr/bin".to_string()));
        assert_eq!(normalize_path("usr/../bin"), Some("bin".to_string()));

        // Edge cases
        assert_eq!(normalize_path(""), None);
        assert_eq!(normalize_path("."), Some(".".to_string()));
        assert_eq!(normalize_path(".."), Some("..".to_string()));
    }

    #[test]
    fn test_split_path() {
        // Absolute paths
        assert_eq!(split_path("/usr/bin"), Some(("/usr", "bin")));
        assert_eq!(split_path("/usr/bin/"), Some(("/usr", "bin/")));
        assert_eq!(split_path("/usr/bin/test"), Some(("/usr/bin", "test")));
        assert_eq!(split_path("/usr"), Some(("/", "usr")));
        assert_eq!(split_path("/"), Some(("/", ".")));

        // Relative paths
        assert_eq!(split_path("usr/bin"), Some(("usr", "bin")));
        assert_eq!(split_path("usr/bin/"), Some(("usr", "bin/")));
        assert_eq!(split_path("usr/bin/test"), Some(("usr/bin", "test")));
        assert_eq!(split_path("bin"), Some((".", "bin")));

        // Edge cases
        assert_eq!(split_path(""), None);
    }

    #[test]
    fn test_join_path() {
        // Absolute paths
        assert_eq!(join_path("/usr", "/bin"), Some("/bin".to_string()));
        assert_eq!(join_path("/usr", "bin"), Some("/usr/bin".to_string()));
        assert_eq!(join_path("/usr/", "bin"), Some("/usr/bin".to_string()));

        // Relative paths
        assert_eq!(join_path("usr", "bin"), Some("usr/bin".to_string()));
        assert_eq!(join_path("usr/", "bin"), Some("usr/bin".to_string()));
        assert_eq!(join_path(".", "bin"), Some("bin".to_string()));
        assert_eq!(join_path("..", "bin"), Some("../bin".to_string()));

        // Edge cases
        assert_eq!(join_path("", "bin"), Some("bin".to_string()));
    }
}
