"""Check the published tables, source hashes and saved numerical reports.

Uses Python 3.10+ and the standard library. No compilation or large computation.
Run audit.py --all --show after a fresh build to supply an additional --compare file.
"""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess
import sys

from audit import ALLOWED, commands, verify_inputs
from integer_input import packets
from nanoda import batches
from packet import generate
from build import ROOT, project, require
from verification_index import declarations, qualify, paper, INDEX, check_index

RESULTS = ROOT / "results"
LEAN = RESULTS / "lean"
CHECKS = ROOT / "checks"


def read(path):
    return path.read_text(encoding="utf-8-sig")


def check_summaries(data, count):
    lines = [s for s in data.splitlines() if s.lstrip().startswith("Axioms used")]
    require(len(lines) == count, "Wrong number of axiom summaries")
    for s in lines:
        m = re.fullmatch(r"Axioms used(?:: \[([^]]+)\]| (.+))", s)
        require(m is not None, "Malformed axiom summary")
        require(sorted((m[1] or m[2]).split(", ")) == sorted(ALLOWED), "Axiom summary mismatch")


def parse(data):
    pat = r"^'([^\n]+)' (?:depends on axioms:\s*\[([^]]*)\]|" r"does not depend on any axioms)$"
    out = {}
    for n, line in re.findall(pat, data, re.M):
        require(n not in out, "Duplicate " + n)
        axs = sorted(s.strip() for s in line.split(",") if s.strip())
        require(set(axs) <= ALLOWED, n)
        out[n] = " ".join(axs)
    refs = defaultdict(set)
    for t, n in re.findall(r"^Explicit ([ISL]) (\S+)$", data, re.M):
        require(n in out and t not in refs[n], "Check input " + n)
        refs[n].add(t)
    check_summaries(data, 2 if refs else 1)
    if refs:
        verify_inputs(data, set(out))
    return out, dict(refs)


def crosswalk(compare, write):
    check_index()
    out, refs = parse(read(LEAN / "audit.txt"))
    require(bool(refs), "Missing explicit input data")
    if compare is not None:
        require(
            (out, refs) == parse(read(compare)), "Different axiom reports or explicit inputs"
        )
        print("The two audits agree on every named axiom report and explicit input.")
    paths = declarations()
    require(len(out) == 1508 and set(out) == {qualify(k) for k in paths}, "Wrong list")
    counts = Counter(t for r in refs.values() for t in r)
    require(counts == {"I": 44, "S": 2, "L": 2}, "Wrong input counts")
    linked = defaultdict(list)
    table = ["section\titem\tTeX_line\tstatement_SHA256\tdeclaration\tLean_source\tline"]
    for no, kind, title, key, lin, h in paper():
        for k in INDEX[key][0].split():
            path, loc, decl = paths[k]
            n = qualify(k)
            linked[n].append(no)
            table.append(f"{no}\t{kind} {title}\t{lin}\t{h}\t{n}\t{path}\t{loc}")
    require(len(linked) == 592 and len(table) == 610, "Wrong paper reference count")
    ax = [
        "declaration\tkind\taxioms\texplicit_input_names\trole\tpaper_links\tLean_source\tline"
    ]
    classify = Counter()
    for k in sorted(paths, key=qualify):
        path, loc, decl = paths[k]
        n = qualify(k)
        sign = " ".join(t for t in "ISL" if t in refs.get(n, set()))
        role = "premise" if sign else "-"
        if k == "Grid.direct_equivalence":
            role = "equivalence"
        if k == "Grid.packed_suffices":
            role = "conclusion"
        classify[(sign, role)] += 1
        items = " ".join(linked.get(n, []))
        ax.append(f"{n}\t{decl}\t{out[n]}\t{sign}\t{role}\t{items}\t{path}\t{loc}")
    require(
        classify[("I", "premise")] == 41
        and classify[("I S L", "premise")] == 1
        and classify[("S L", "premise")] == 1,
        "Different input distribution",
    )
    for name, rows in [("axioms.tsv", ax), ("claims.tsv", table)]:
        s = "\n".join(rows) + "\n"
        if write:
            (RESULTS / name).write_bytes(s.encode("utf-8"))
        require(read(RESULTS / name) == s, "Inspect " + name)
        print(name, len(rows) - 1, "rows")
    print("Distinct references", len(linked))
    print("Classification of named inputs only", classify)


def match_sources():
    logs = read(LEAN / "modules.txt")
    matches = re.findall(r"^(Weights(?:[.]\w+)*) ok [0-9.]+s ([0-9a-f]{64})$", logs, re.M)
    require(len(matches) == len(dict(matches)) == 130, "Missing or repeated module")
    modules = project()

    def digest(path):
        return sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()

    fresh = {m: digest(p) for m, p in modules.items() if m.split(".")[0] == "Weights"}
    require(fresh == dict(matches), "Source change since recorded build")
    deps = [f"{m} {digest(p)}" for m, p in sorted(modules.items()) if m not in fresh]
    h = sha256(("\n".join(deps) + "\n").encode()).hexdigest()
    require(len(deps) == 652 and "Companion inventory SHA256 " + h in logs, "Companion change")
    require(
        "Recompiled from extracted source: 130 modules" in logs
        and logs.splitlines()[-1] == "PASS",
        "Missing rebuild result",
    )
    print("All 130 source hashes and the companion inventory match.")


def formal_reports():
    # Verify the saved proof-body scan against the three explicit input lists.
    _, names, named, *_ = commands(True)
    body = read(LEAN / "bodies.txt")
    check_summaries(body, 1)
    verify_inputs(body, named)
    require(
        body.splitlines()[-1]
        == "PASS including project proof bodies. Checked 11372 visible declarations from 782 project modules.",
        "Missing private scan result",
    )
    # The two numerical digests here concern arguments of the Lean commands.
    # The proof terms themselves must be checked by rerunning packet.py.
    header = packets()[1]
    source, blocks = generate(header, 100)
    record = read(LEAN / "packet.txt")
    require(
        record.splitlines()[:2]
        == [
            "Checker header SHA256 " + sha256(header).hexdigest(),
            "Lean source SHA256 " + sha256(source).hexdigest(),
        ],
        "Kernel block source differs",
    )
    checked, extra = parse(record)
    require(
        len(checked) == 232
        and set(checked) == set(blocks)
        and not extra
        and record.splitlines()[-1] == "PASS",
        "Kernel block report mismatch",
    )
    # Reconstruct both export inventories from the current statements.
    lines = read(LEAN / "nanoda.txt").splitlines()

    def fingerprint(keys):
        return sha256(("\n".join(keys) + "\n").encode()).hexdigest()

    require(
        lines[:2]
        == [f"Requested roots {len(names)}", "Inventory SHA256 " + fingerprint(names)],
        "Nanoda root inventory",
    )
    config = json.loads(lines[2].removeprefix("Nanoda configuration "))
    require(
        config["permitted_axioms"] == sorted(ALLOWED)
        and config["unpermitted_axiom_hard_error"] is True,
        "Nanoda axiom configuration",
    )
    jobs = list(batches(names))
    require(len(jobs) == 2 and sum(jobs, []) == names, "Batch partition")
    for prefix, expected in [
        (
            "Batch ",
            [
                line
                for i, b in enumerate(jobs, 1)
                for line in (
                    f"Batch {i}/{len(jobs)}, {len(b)} roots",
                    "Batch inventory SHA256 " + fingerprint(b),
                )
            ],
        ),
        ("Exit codes", ["Exit codes for exporter and checker 0 0"] * len(jobs)),
        ("Confirmed exported roots", [f"Confirmed exported roots {len(b)}" for b in jobs]),
    ]:
        require([x for x in lines if x.startswith(prefix)] == expected, "Review " + prefix)
    require(
        lines[-1] == f"All requested roots exported and checked {len(names)}",
        "Incomplete export",
    )
    print("Private scan, 232 block reports and Nanoda root inventories match.")


def run(*args):
    proc = subprocess.run(
        [sys.executable, "-X", "utf8", "-B", *args],
        cwd=CHECKS,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    out = proc.stdout.decode("utf-8", errors="replace")
    require(proc.returncode == 0 and "PASS" in out, f"Inspect {args[0]}\n{out}")
    return out


def stream(data, path):
    lines = data.splitlines()
    # These counts and digests are checked separately from the 128 CAP rows.
    expected = [
        "Original range 35 122803888 replaced 145",
        "Fields compared 313677563 range 79943 3508682 padding 6 zero bits. Positions 0 2 4 6 78419391 78419390 78419391 78419391",
        "Gap minimum 1479539907 multiplicity 9 example i,r 1112,28075 zero active outlays 0",
        "Terms 4081466880 active 1535665094 ties 1365432 omitted 94469125",
        "STREAM PASS",
        "Original 1632586752 5c4bc962251fd58bf76f1eef2c03c661c70df71b4583a161034267fe2f1bef59",
        "Compressed 862613299 ae9212d9a741078500d1274f4512b47a875359375e55748d818bcd63e468f439",
        "Producer diagnostic Gap checks 313677563 active terms 1535665094 smallest gap 1479539907",
        "Producer diagnostic Cap checks 45349632 headroom 7366897116550 at 1025",
        "PASS",
    ]
    starts = [
        "Original range ",
        "Fields compared ",
        "Gap minimum ",
        "Terms ",
        "STREAM ",
        "Original ",
        "Compressed ",
        "Producer diagnostic Gap ",
        "Producer diagnostic Cap ",
        "PASS",
    ]
    for tag, row in zip(starts, expected, strict=True):
        got = [
            s
            for s in lines
            if s.lstrip().startswith(tag)
            and not (tag == "Original " and s.lstrip().startswith("Original range "))
        ]
        require(got == [row], f"{path} invalid {tag}")
    require(lines[-1] == "PASS", f"Incomplete {path}")


def arithmetic():
    interp = RESULTS / "scalar.txt"
    require(
        run("independent/scalar.py").splitlines() == read(interp).splitlines(),
        "Recheck the table in Proposition 6.1",
    )
    require("125 values matched" in run("independent/slopes.py", interp), "Slope comparison")
    print("Proposition 6.1: 125 exact entries by two methods.")
    original, packed = [], []
    for machine in ["windows", "ubuntu"]:
        p = RESULTS / machine
        a, b, c = p / "compact.txt", p / "orbit.txt", p / "stream.txt"
        run("reproduce.py", "--reports", p)
        run("compact.py", "--check-log", a)
        run("independent/orbit.py", "--check-log", b, "--reports", p)
        run("reports_test.py", p, "--compact-log", a, "--orbit-log", b)
        run("independent/durations.py", c)
        stream(read(c), c)
        original += [p / "sharp_rate.txt", p / "integer_input.txt", b]
        packed += [a, c]
        print(machine, "direct, compact, orbit, packed stream and duration reports checked")
    out = run(
        "independent/reconcile.py", "--original", *original, "--packed", *packed, "--test"
    )
    print(out.splitlines()[-2])


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--compare", type=Path, help="additional audit.py --all --show transcript")
    ap.add_argument("--write", action="store_true", help="regenerate the two TSV indexes")
    ap.add_argument(
        "--index-only", action="store_true", help="only compare the statement and axiom indexes"
    )
    cfg = ap.parse_args()
    require(__debug__, "Run without -O")
    crosswalk(cfg.compare, cfg.write)
    if not cfg.index_only:
        match_sources()
        formal_reports()
        arithmetic()
    print("PASS. Saved reports only. No Lean invocation or witness generation.")
