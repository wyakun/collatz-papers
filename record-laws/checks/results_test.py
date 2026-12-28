"""Check source locations and ensure altered audit and stream summaries are rejected.

Read-only. Requires saved results and source files, with no Lean build necessary.
The separate reports_test.py and independent/reconcile.py cover the CAP rows.
"""
from collections import defaultdict
import contextlib
import csv
import io

from build import require, ROOT
from results import LEAN, RESULTS, read, parse, stream
from verification_index import paper


def reject(check, data, tag):
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            check(data)
    except SystemExit:
        return
    raise RuntimeError("Accepted changed entry " + tag)


def check_audit():
    data = read(LEAN / "audit.txt")
    with contextlib.redirect_stdout(io.StringIO()):
        parsed, inputs = parse(data)
    require(len(parsed) == 1508 and len(inputs) == 45, "Audit size")
    label = "Explicit I Collatz.Weights.Grid.build_data"
    edits = [
        (
            "Axioms used: [propext, Classical.choice, Quot.sound]",
            "Axioms used: [propext, extra, Quot.sound]",
        ),
        (
            "depends on axioms: [propext, Classical.choice, Quot.sound]",
            "depends on axioms: [propext, extra, Quot.sound]",
        ),
        (
            "Explicit L Collatz.Weights.old_estimate",
            "Explicit L Collatz.Weights.dimension_upper",
        ),
        ("Explicit S Collatz.Weights.total_decrease", ""),
        (label, label + "\n" + label),
        ("Checked the expanded types for L.", ""),
    ]
    for old, new in edits:
        b = data.replace(old, new, 1)
        require(b != data, "Missing test value " + old)
        reject(parse, b, old)
    print(len(edits), "altered audit summaries, reports or explicit inputs rejected")


def check_stream(path):
    data = read(path)

    def inspect(text):
        stream(text, path)

    inspect(data)
    tags = (
        "Original ",
        "Compressed ",
        "Gap minimum ",
        "Fields compared ",
        "Terms ",
        "STREAM PASS",
        "Producer diagnostic Gap ",
        "Producer diagnostic Cap ",
        "PASS",
    )
    selected = [line for line in data.splitlines() if line.startswith(tags)]
    require(len(selected) == 10, "Check marker count")
    total = 0
    for old in selected:
        for new in (old + "0", " " + old, "", old + "\n" + old):
            b = data.replace("\n" + old + "\n", "\n" + new + "\n", 1)
            require(b != data, "Missing stream marker " + old)
            reject(inspect, b, old)
            total += 1
    print(path.parent.name, total, "altered stream entries rejected")


def rows(name):
    with (RESULTS / name).open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def locations():
    tex = read(ROOT / "paper/main.tex").splitlines()
    numbers = {}
    for no, _, _, label, line, digest in paper():
        numbers[no] = (line, digest)
        require("\\label{" + label + "}" in tex[line - 1], "TeX line " + no)
    references = defaultdict(list)
    entries = rows("claims.tsv")
    decls = rows("axioms.tsv")
    require((len(numbers), len(entries), len(decls)) == (33, 609, 1508), "Statement inventory")
    locations = {}
    for r in decls:
        name = r["declaration"]
        path = (ROOT / r["Lean_source"]).resolve()
        require(path.is_relative_to(ROOT.parent), "File outside paper projects")
        require(name not in locations, "Duplicate name " + name)
        require(
            name.split(".")[-1] in read(path).splitlines()[int(r["line"]) - 1],
            "Source line " + name,
        )
        locations[name] = (r["Lean_source"], r["line"])
    for r in entries:
        no, name = r["section"], r["declaration"]
        require(numbers[no] == (int(r["TeX_line"]), r["statement_SHA256"]), "TeX digest " + no)
        require(locations[name] == (r["Lean_source"], r["line"]), "Location mismatch " + name)
        references[name].append(no)
    for r in decls:
        require(r["paper_links"].split() == references[r["declaration"]], "Link mismatch")
    print(
        len(numbers),
        "numbered items,",
        len(entries),
        "links and",
        len(decls),
        "locations checked",
    )


if __name__ == "__main__":
    locations()
    check_audit()
    for system in ("windows", "ubuntu"):
        check_stream(RESULTS / system / "stream.txt")
    print("PASS")
