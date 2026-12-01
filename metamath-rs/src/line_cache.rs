//! Utilities for source-offset/line-number mapping.

use crate::util::HashMap;
use std::cmp::Ordering;

const PAGE: usize = 256;

/// An object for efficient repeated byte offset to line conversions.
///
/// The first time a query is made for a given buffer, an index is constructed
/// storing the line number at 256 byte intervals in the file.  Subsequent
/// queries can reuse the index.
///
/// This is expected to be a very short-lived object.  If the line cache
/// outlives any of the buffers it has been queried against, and future buffers
/// receive the same address range, the line cache will return incorrect results
/// (but will not crash).
#[derive(Default, Debug)]
pub struct LineCache {
    map: HashMap<(usize, usize), Vec<u32>>,
}

#[inline(never)]
fn make_index(mut buf: &[u8]) -> Vec<u32> {
    assert!(buf.len() < u32::MAX as usize - 1);
    let mut out = Vec::with_capacity(buf.len() / PAGE + 1);
    out.push(0);
    let mut count = 0u32;

    // record the running total of newlines every PAGE bytes.  Count with a
    // plain unsigned accumulator: an earlier version summed negated `i8`s per
    // 128-byte block, and a toolchain built it so that every block with `n`
    // newlines counted as `256 - n`, giving line numbers far past the end of
    // the file and a "line out of range" panic while rendering diagnostics.
    while buf.len() >= PAGE {
        let (page, rest) = buf.split_at(PAGE);
        buf = rest;
        count += page.iter().map(|&ch| u32::from(ch == b'\n')).sum::<u32>();
        out.push(count);
    }

    out
}

// find the lowest offset for which from_offset would give the target.
// Panics if line number out of range.
fn line_to_offset(buf: &[u8], index: &[u32], line: u32) -> usize {
    let page = index
        .binary_search_by(|&ll| {
            if ll < line {
                Ordering::Less
            } else {
                Ordering::Greater
            }
        })
        .expect_err("cannot match");
    // page*PAGE is the first page-aligned which is >= to the goal line, OR it
    // points at an incomplete end page
    if page == 0 {
        // page 0 always has lineno 0, so inserting before it is only possible
        // if line is 0 or negative
        assert!(line == 0, "line out of range");
        return 0;
    }
    // (page-1)*PAGE, then, is *not* >= to the goal line, but it's close to
    // either the goal line or EOF
    let mut at_lineno = index[page - 1];
    let mut at_pos = (page - 1) * PAGE;
    while at_lineno < line {
        assert!(at_pos < buf.len(), "line out of range");
        if buf[at_pos] == b'\n' {
            at_lineno += 1;
        }
        at_pos += 1;
    }

    at_pos
}

impl LineCache {
    fn get_index(&mut self, buf: &[u8]) -> &Vec<u32> {
        self.map
            .entry((buf.as_ptr() as usize, buf.len()))
            .or_insert_with(|| make_index(buf))
    }

    /// Map a line to a buffer index.  Panics if out of range.
    #[must_use]
    pub fn to_offset(&mut self, buf: &[u8], line: u32) -> usize {
        line_to_offset(buf, self.get_index(buf), line - 1)
    }

    /// Map a buffer index to a (line, column) pair.
    /// ## Panics
    /// Panics if the buffer is larger than 4GiB or if offset is out of range.
    #[must_use]
    pub fn from_offset(&mut self, buf: &[u8], offset: usize) -> (u32, u32) {
        let index = self.get_index(buf);
        // find a start point
        let mut lineno = index[offset / PAGE];
        // fine-tune
        for &ch in &buf[offset / PAGE * PAGE..offset] {
            if ch == b'\n' {
                lineno += 1;
            }
        }
        // now for the column
        let colno = offset - line_to_offset(buf, index, lineno);
        (lineno + 1, u32::try_from(colno).unwrap() + 1)
    }

    /// Find the offset just after the end of the line (usually the
    /// location of a '\n', unless we are at the end of the file).
    #[must_use]
    pub fn line_end(buf: &[u8], offset: usize) -> usize {
        for (pos, &ch) in buf.iter().enumerate().skip(offset) {
            if ch == b'\n' {
                return pos;
            }
        }
        buf.len()
    }
}

#[cfg(test)]
#[allow(clippy::naive_bytecount)] // the naive count is the reference
mod tests {
    use super::{make_index, LineCache, PAGE};

    /// Line (1-based) and column (1-based) of `offset`, counted directly.
    fn naive(buf: &[u8], offset: usize) -> (u32, u32) {
        let before = &buf[..offset];
        let line = before.iter().filter(|&&c| c == b'\n').count() + 1;
        let start = before
            .iter()
            .rposition(|&c| c == b'\n')
            .map_or(0, |p| p + 1);
        (line as u32, (offset - start + 1) as u32)
    }

    /// Buffers whose pages hold no, some, many and only newlines, so that a
    /// per-block miscount (such as `256 - n` for a block of `n` newlines)
    /// cannot go unnoticed.
    fn samples() -> Vec<Vec<u8>> {
        let mut mixed = Vec::new();
        for i in 0..400 {
            mixed.extend_from_slice(format!("line {i} $( filler $)\n").as_bytes());
            mixed.extend(std::iter::repeat_n(b'\n', i % 7));
        }
        vec![
            Vec::new(),
            b"no newline at all".to_vec(),
            vec![b'x'; 3 * PAGE + 17],
            vec![b'\n'; 3 * PAGE + 17],
            (0..5 * PAGE)
                .map(|i| if i % 2 == 0 { b'\n' } else { b'a' })
                .collect(),
            mixed,
        ]
    }

    #[test]
    fn index_counts_newlines_per_page() {
        for buf in samples() {
            let index = make_index(&buf);
            assert_eq!(index.len(), buf.len() / PAGE + 1);
            for (page, &count) in index.iter().enumerate() {
                let expected = buf[..page * PAGE].iter().filter(|&&c| c == b'\n').count();
                assert_eq!(count as usize, expected, "page {page}");
            }
        }
    }

    #[test]
    fn from_offset_and_to_offset_match_naive_count() {
        for buf in samples() {
            let mut lc = LineCache::default();
            for offset in 0..buf.len() {
                let (line, col) = lc.from_offset(&buf, offset);
                assert_eq!((line, col), naive(&buf, offset), "offset {offset}");
                assert_eq!(lc.to_offset(&buf, line), offset + 1 - col as usize);
            }
        }
    }
}
