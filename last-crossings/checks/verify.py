"""Run the paper checks from any directory with Python 3.10 or later.

Build the Lean library first. Only the standard library is used by Python.
The signature check is structural. Compare the printed definitions with
the mathematical statements and the cited sources separately.
"""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import sys

import audit
from audit import LEAN, read, require

ROOT = LEAN.parent
LOCKED_REVISIONS = {
    "Cli": "50810f72af7618bee62fe9800dc26e806c188703",
    "LeanSearchClient": "4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9",
    "Qq": "ff055a2fcc835935e0ae607339b455a5f5896b4b",
    "aesop": "66ff77cf0c4c898799e4b94d14db55f7a02d0c5a",
    "batteries": "b4b25a3886a16daacaf6615c2eea7170a6e8f458",
    "importGraph": "8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0",
    "mathlib": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
    "plausible": "054b228ce0ac61d767c6e71ba73a24728f191b72",
    "proofwidgets": "2f0f3520daeac2d9310ff25b7a877a0e5cdaa203",
}
OH_TITLE = "Optimal Inverse Histories and Component Energies for the Collatz Map"
NUMBERED = re.compile(
    r"^\\begin\{(theorem|lemma|proposition|corollary)\}(?:\[[^\]]+\])?\\label\{([^}]+)\}")


def configuration():
    require(read(LEAN / "lean-toolchain").strip() == "leanprover/lean4:v4.36.0",
            "Wrong Lean toolchain")
    pkgs = json.loads(read(LEAN / "lake-manifest.json"))["packages"]
    require(len(pkgs) == len({p["name"] for p in pkgs}) == 9, "Unexpected dependency list")
    require(all(p["type"] == "git" and re.fullmatch("[a-f0-9]{40}", p["rev"]) for p in pkgs),
            "Expected locked git dependencies")
    require({p["name"]: p["rev"] for p in pkgs} == LOCKED_REVISIONS,
            "Dependency revisions do not match the article release")
    require('rev = "v4.36.0"' in read(LEAN / "lakefile.toml"), "Unexpected Mathlib tag")
    print("Lean 4.36.0, Mathlib v4.36.0, nine locked dependencies")


def article():
    tex = read(ROOT / "paper/main.tex")
    section = item = 0
    entries = {}
    for number, line in enumerate(tex.splitlines(), 1):
        if line.startswith(r"\section{"):
            section += 1
            item = 0
        result = NUMBERED.match(line)
        if result:
            item += 1
            entries[f"{section}.{item}"] = (result[1].title(), result[2], number)
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    require(len(entries) == len(re.findall(
        r"^\\begin\{(?:theorem|lemma|proposition|corollary)\}", tex, re.M)) == 20,
        "Unexpected result count or unlabelled result")
    require(len(labels) == len(set(labels)), "Duplicate label")
    require(set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex)) <= set(labels),
            "Unresolved reference")
    items = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    used = {k.strip() for keys in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex)
            for k in keys.split(",")}
    require(len(items) == len(set(items)) and set(items) == used, "Check bibliography keys")
    oh = tex.split(r"\bibitem{OH}")[1].split(r"\end{thebibliography}")[0]
    require(OH_TITLE in " ".join(oh.split()), "Check the comparison of path energies")
    require(r"\href{https://hexagonmath.org/2612.09500v1}" in oh, "Check the OH version link")
    print(len(entries), "numbered statements,", len(items), "cited bibliography items")
    return entries


def inputs(entries, doc, claims, external):
    """Match the dependency table and the detailed labels to the Lean profiles."""
    labels = {"ST and NP": (1, 1), "ST alone": (1, 0), "No external input": (0, 0)}
    summary = {(1, 1): "ST and NP", (1, 0): "ST", (0, 0): "Neither"}
    by_name = {}
    numbered = Counter()
    for key, (kind, _, _) in entries.items():
        anchor = "r" + key.replace(".", "-")
        block = doc.split(f'<a id="{anchor}"></a>', 1)[1].split('<a id="r', 1)[0]
        group = claims.split("-- " + key + "   ", 1)[1].split("\n-- ", 1)[0]
        main = re.findall(r"^#check (Crossings\.\S+)$", group, re.M)
        require(main and main[0] in external, "Missing main premise profile at " + key)
        expected = summary[external[main[0]]]
        row = f"| [{kind} {key}](#{anchor}) | "
        lines = [line for line in doc.splitlines() if line.startswith(row)]
        require(len(lines) == 1 and lines[0].endswith(f" | {expected} |"),
                "Incorrect dependency table entry at " + key)
        numbered[expected] += 1
        for label, links in re.findall(
                r"^\*\*(ST and NP|ST alone|No external input)\*\*(.+)$", block, re.M):
            for short in re.findall(r"\[\x60([^\x60]+)\x60\]", links):
                name = "Crossings." + short
                require(name in main and name not in by_name, "Check main result " + name)
                by_name[name] = labels[label]
    require(by_name == external, "Compare detailed input labels with Closure.lean")
    require(numbered == {"Neither": 2, "ST": 7, "ST and NP": 11}, "Check numbered inputs")
    print("Numbered results by external input: 2 neither, 7 ST, 11 ST and NP")


def navigation(entries, contents):
    doc = read(ROOT / "verification.md")
    claims = read(LEAN / "Statements.lean")
    closure = read(LEAN / "Closure.lean")
    cheads = {key: i for i, line in enumerate(claims.splitlines(), 1)
              for key in re.findall(r"^-- (\d+\.\d+)   ", line)}
    require(list(cheads) == list(entries), "Check Statements.lean section order")
    headings = re.findall(r'^<a id="r(\d+)-(\d+)"></a>$', doc, re.M)
    require([".".join(h) for h in headings] == list(entries), "Check verification anchors")
    for key, (kind, label, line) in entries.items():
        anchor = '<a id="r' + key.replace(".", "-") + '"></a>'
        block = doc.split(anchor, 1)[1].split('<a id="r', 1)[0]
        require(f"### {kind} {key} " in block and
                f"[{chr(96)}{label}{chr(96)}](paper/main.tex#L{line})" in block and
                f"(lean/Statements.lean#L{cheads[key]})" in block, "Index mismatch at " + key)
        command_group = claims.split("-- " + key + "   ", 1)[1].split("\n-- ", 1)[0]
        for full in re.findall(r"^#(?:check|print) (Crossings\.\S+)$", command_group, re.M):
            require(full in contents, "Unknown paper name " + full)
            module, n, _ = contents[full]
            href = "lean/" + module.replace(".", "/") + f".lean#L{n}"
            require(f"({href})" in block, f"Missing link to {full} in {key}")
    # Check every declaration link, including those in the overview.
    for short, module, n in re.findall(
            r"\[\x60([^\x60]+)\x60\]\(lean/(Crossings/[\w/]+)\.lean#L(\d+)\)", doc):
        full = "Crossings." + short
        require(full in contents and contents[full][:2] == (module.replace("/", "."), int(n)),
                "Stale declaration link " + short)
    for source in ("README.md", "verification.md"):
        for url in re.findall(r"\]\(([^)\s]+)\)", read(ROOT / source)):
            if url.startswith(("https://", "http://", "#")):
                continue
            dest = (ROOT / url.split("#", 1)[0]).resolve()
            require(ROOT.resolve() in dest.parents and dest.exists(), "Broken link " + url)
    names = re.findall(r"^#check (\S+)$", claims, re.M)
    defs = re.findall(r"^#print (Crossings\.\S+)$", claims, re.M)
    require(names == re.findall(r"^#print axioms (\S+)$", claims, re.M),
            "Unpaired type and axiom queries")
    require(len(set(names + defs)) == len(names + defs), "Repeated paper command")
    rows = re.findall(r'^    \(\x60\x60(Crossings\.\S+), ([01]), ([01]), "[^"]*"\)', closure, re.M)
    external = {n: (int(s), int(p)) for n, s, p in rows}
    require(len(rows) == len(external) and set(external) <= set(names),
            "Check the names in the premise audit")
    require(Counter(external.values()) == {(0, 0): 34, (1, 0): 22, (1, 1): 40},
            "Unexpected external input counts")
    for n, expected in {"Finite.finite_trajectories_endpoint": (1, 1),
                        "Geometry.Window.independent_times_endpoint": (1, 1),
                        "Finite.arity_limit": (1, 1),
                        "Finite.component_exact": (1, 1),
                        "Finite.Mode.reverse_limits": (0, 0),
                        "Finite.Mode.reverse_arity": (0, 0),
                        "Finite.Mode.arity_zero_three": (0, 0),
                        "Sharp.three_term_counterexample": (1, 0),
                        "Sharp.pair_pass": (0, 0),
                        "Geometry.Window.pair_maximal": (0, 0),
                        "Sharp.one_parameter_finite": (0, 0),
                        "Sharp.one_parameter_zero": (0, 0),
                        "Sharp.state_pass": (1, 0),
                        "Sharp.necessary": (1, 0),
                        "Sharp.recovery_iff": (1, 1),
                        "Tail.three_limit": (1, 1),
                        "Geometry.Window.last_crossing_sequences": (1, 1),
                        "Geometry.Window.measured_levels": (1, 0),
                        "Specified.specified_dates": (1, 0),
                        "Finite.optimal_windows": (1, 1),
                        "PrescriptionBridge.construction": (0, 0)}.items():
        require(external.get("Crossings." + n) == expected, "Check input status of " + n)
    inputs(entries, doc, claims, external)
    print(len(names), "paper type and axiom pairs,", len(defs), "printed definitions,",
          len(rows), "premise profiles")
    return names, external


def interface_names():
    src = read(LEAN / "Interfaces.lean")
    tests = re.findall(r"^theorem (\w+)", src, re.M)
    queries = re.findall(r"^#print axioms (\w+)$", src, re.M)
    require(tests == queries and len(set(tests)) == len(tests) == 22,
            "Check the interface tests and their axiom reports")
    require(not audit.FORBIDDEN.search(re.sub(r"^#print axioms \w+$", "", src, flags=re.M)),
            "Unexpected source token in Interfaces.lean")
    print(len(tests), "interface theorems with axiom queries")
    return {"ArticleChecks." + name for name in tests}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--index-only", action="store_true",
                        help="check sources, locks and links without running Lean")
    parser.add_argument("--log-dir", type=Path, help="directory for the full command outputs")
    parser.add_argument("--show", action="store_true", help="print types and definitions")
    args = parser.parse_args()
    if args.log_dir:
        args.log_dir.mkdir(parents=True, exist_ok=True)

    def run(log, command, cwd=LEAN, show=False):
        print("Running", " ".join(str(w) for w in command[1:]), flush=True)
        p = subprocess.run(command, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        s = p.stdout.decode("utf-8-sig", errors="strict").replace("\r\n", "\n")
        if args.log_dir:
            (args.log_dir / log).write_bytes(s.encode("utf-8"))
        diagnostic = re.search(r"^.*:\d+:\d+: (?:warning|error)(?:\(|:)", s, re.M)
        if show or p.returncode or diagnostic:
            sys.stdout.buffer.write(s.encode("utf-8"))
            sys.stdout.buffer.flush()
        require(not p.returncode and not diagnostic, f"Inspect {log}")
        return s

    configuration()
    modules, contents = audit.inventory_data()
    expected = audit.inventory()
    names, external = navigation(article(), contents)
    checks = interface_names()
    if args.index_only:
        return

    def lean(file):
        return run(file + ".log", ["lake", "env", "lean", file + ".lean"],
                   show=file == "Statements" and args.show)

    report = lean("Closure")
    m = re.search(r"Checked (\d+) visible declarations from (\d+) modules\.", report)
    require(m and int(m[1]) >= len(expected) and int(m[2]) == len(modules) + 1,
            "Check the visible declaration inventory, including the aggregate module")
    require(f"Verified the premise profiles of {len(external)} declarations." in report,
            "Missing premise confirmation")
    print(report.strip())

    statements = lean("Statements")
    rows = [l for l in statements.splitlines() if l.startswith("'Crossings.")]
    require(len(rows) == len(names), "Check the statement diagnostics")
    audit.check("\n".join(rows), set(names), paper=True)
    audit.check(lean("Interfaces"), checks, paper=True)
    audit.check(lean("Audit"), expected)
    for file in ("finite", "support", "prescription", "words", "sharpness"):
        command = [sys.executable, "-B", "checks/" + file + ".py"]
        if file == "words":
            command.append("--lean")
        print(run(file + ".log", command, ROOT).strip())
    print("All commands passed. Compare the mathematical statements and input theorems separately.")


if __name__ == "__main__":
    main()
