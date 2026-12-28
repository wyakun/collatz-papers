"""Check the named declaration inventory and the actual Lean axiom report.

Run after lake build. With no argument this calls lake env lean Audit.lean.
With one argument it checks a previously captured UTF-8 or UTF-16 log.
It does not decide whether the theorem statements match the article.
"""
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys

LEAN = Path(__file__).resolve().parents[1] / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(path):
    data = path.read_bytes()
    text = data.decode("utf-16" if data[:2] in (b"\xff\xfe", b"\xfe\xff") else "utf-8-sig")
    return text.replace("\r\n", "\n")


DECL = re.compile(
    r"^(?:@\[[^\]]+\]\s+)*(?:(?:public|noncomputable|protected)\s+)*"
    r"(theorem|lemma|def|abbrev|inductive|structure|instance)\s+([^\s:({\[]+)"
)
FORBIDDEN = re.compile(
    r"\b(?:sorry|admit|sorryAx|axiom|axioms|native_decide|unsafe|implemented_by|"
    r"extern|run_tac|run_elab|run_cmd|opaque|partial_fixpoint|nonrec|trustCompiler|ofReduceBool|ofReduceNat)\b|"
    r"(?:^|\s)(?:#eval|#reduce|#run|set_option\s+(?:debug|trace|pp|trustLevel|autoImplicit))\b"
)


def inventory_data():
    """The project uses one declaration per head line and named namespaces."""
    files = sorted((LEAN / "Crossings").rglob("*.lean"))
    modules, contents = {}, {}
    for path in files:
        name = ".".join(path.relative_to(LEAN).with_suffix("").parts)
        modules[name] = path
        src = read(path)
        require(src.startswith("module\n"), f"Expected a Lean module in {name}")
        require("public section" in src, f"Missing public section in {name}")
        flagged = FORBIDDEN.search(src)
        require(not flagged, f"Unexpected source token {flagged} in {name}")
        stack = []
        for n, line in enumerate(src.splitlines(), 1):
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif stack and line.split()[:2] == ["end", stack[-1]]:
                stack.pop()
            match = DECL.match(line)
            if not match:
                continue
            kind, stem = match.groups()
            ident = ".".join(stack + [stem])
            require(ident not in contents, f"Repeated source name {ident}")
            contents[ident] = (name, n, kind)
        require(not stack, f"Unclosed namespace in {name}: {stack}")
    return modules, contents


def inventory():
    modules, contents = inventory_data()
    entry = read(LEAN / "Crossings.lean")
    require(not FORBIDDEN.search(entry), "Unexpected source token in aggregate")
    imports = re.findall(r"^public import (Crossings\.[\w.]+)$", entry, re.M)
    require(sorted(imports) == sorted(modules), "Aggregate import mismatch")
    names = set(contents)
    queries = re.findall(r"^#print axioms (\S+)$", read(LEAN / "Audit.lean"), re.M)
    require(len(names) == len(queries) and set(queries) == names,
            "Audit.lean does not cover the named public declarations")
    nproof = sum(k in ("theorem", "lemma") for _, _, k in contents.values())
    print(len(modules), "modules,", nproof, "public theorems and lemmas,",
          len(contents), "named public declarations")
    return names


def check(log, expected, *, paper=False):
    results = {}
    for line in log.splitlines():
        if not line.strip():
            continue
        m = re.fullmatch(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])", line)
        require(m is not None, "Unexpected diagnostic or output: " + line)
        name = m[1]
        require(name not in results, "Repeated query: " + name)
        deps = set(m[2].split(", ")) if m[2] else set()
        require(deps <= ALLOWED, f"{name} has unexpected axioms {sorted(deps - ALLOWED)}")
        results[name] = tuple(sorted(deps))
    require(set(results) == expected, f"Inventory difference: {sorted(expected ^ set(results))}")
    for group, size in sorted(Counter(results.values()).items()):
        print(size, ", ".join(group) or "(no axioms)")
    if paper:
        print("All paper queries accounted for.")
    else:
        print("All source-named public declarations accounted for. Inspect Statements.lean separately for premises.")


if __name__ == "__main__":
    require(len(sys.argv) <= 2, "Usage: python -B checks/audit.py [lean-output.txt]")
    expected = inventory()
    if len(sys.argv) == 2:
        output = read(Path(sys.argv[1]))
    else:
        output = subprocess.run(["lake", "env", "lean", "Audit.lean"], cwd=LEAN,
                                stdout=subprocess.PIPE, check=True).stdout.decode("utf-8-sig")
    check(output, expected)
