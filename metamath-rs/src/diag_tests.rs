//! Diagnostics rendered for a database split over files by `$[ $]`.

use crate::database::{Database, DbOptions};
use annotate_snippets::Renderer;
use std::fmt::Write;

/// Renders every diagnostic of a database whose start file is `a.mm`.
fn render(files: &[(&str, String)]) -> Vec<String> {
    let mut db = Database::new(DbOptions::default());
    db.parse(
        "a.mm".to_owned(),
        files
            .iter()
            .map(|(name, text)| ((*name).to_owned(), text.clone().into_bytes()))
            .collect(),
    );
    db.scope_pass();
    db.verify_pass();
    let renderer = Renderer::plain();
    db.render_diags(db.diag_notations(), |msg| renderer.render(msg).to_string())
}

/// Line (1-based) of the first occurrence of `needle` in `text`.
fn line_of(text: &str, needle: &str) -> usize {
    text[..text.find(needle).expect("needle present")]
        .matches('\n')
        .count()
        + 1
}

/// Statements after an include are reported in the including file, at their
/// own line, and statements in the included file at theirs.  Both files span
/// many line-cache pages with dense and sparse newlines (regression for a
/// "line out of range" panic and impossible line numbers seen with a
/// flattened collector that includes `set.mm`).
#[test]
fn include_diagnostics_report_file_and_line() {
    let mut b = String::from("$c wff |- $.\n$v ph $.\nwph $f wff ph $.\n");
    for i in 0..300 {
        writeln!(b, "$( included filler {i} $)").unwrap();
        b.push_str(&"\n".repeat(i % 5));
    }
    b.push_str("  $v t1 $.\n");
    for i in 0..300 {
        writeln!(b, "$( more filler {i} $)\n\n").unwrap();
    }

    let mut a = String::from("$( start $)\n");
    for i in 0..200 {
        writeln!(a, "$( before the include {i} $)").unwrap();
    }
    a.push_str("$[ b.mm $]\n");
    for i in 0..200 {
        writeln!(a, "$( after the include {i} $)\n").unwrap();
    }
    a.push_str("${\n  t1.e $e |- ph $.\n  t1 $p |- ph $= ? $.\n$}\n");
    for i in 0..50 {
        writeln!(a, "$( trailing {i} $)").unwrap();
    }

    let incomplete = format!("a.mm:{}:3", line_of(&a, "t1 $p"));
    let symbol = format!("b.mm:{}:6", line_of(&b, "$v t1 $."));
    let out = render(&[("a.mm", a), ("b.mm", b)]);
    let all = out.join("\n");
    assert_eq!(out.len(), 2, "{all}");
    assert!(all.contains("Proof incomplete"), "{all}");
    assert!(
        all.contains(&incomplete),
        "expected {incomplete} in:\n{all}"
    );
    assert!(all.contains(&symbol), "expected {symbol} in:\n{all}");
}
