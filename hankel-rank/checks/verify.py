"""Rebuild the library, check the article index, audit Lean and run the finite tests."""

from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
LOG = LEAN / ".lake" / "audit"
LIB = "CollatzRank"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(test, message):
    if not test:
        raise RuntimeError(message)


def read(path):
    return path.read_text(encoding="utf-8")


def source_modules():
    paths = [LEAN / f"{LIB}.lean", *sorted((LEAN / LIB).rglob("*.lean"))]
    modules = {".".join(p.relative_to(LEAN).with_suffix("").parts): p for p in paths}
    seen, stack = set(), [LIB]
    while stack:
        name = stack.pop()
        if name in seen:
            continue
        require(name in modules, f"Missing local import {name}")
        seen.add(name)
        src = read(modules[name])
        match = re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b", src)
        require(match is None, f"Inspect {name} at {match}")
        for dep in re.findall(r"^(?:public )?import ([\w.]+)", src, re.M):
            require(dep.split(".")[0] in (LIB, "Mathlib"), f"Unexpected import {dep}")
            if dep.startswith(LIB + "."):
                stack.append(dep)
    require(seen == set(modules), f"Unreachable modules {set(modules)-seen}")
    return len(seen)


def paper():
    tex = read(ROOT / "paper/main.tex")
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", tex)
    require(len(set(labels)) == len(labels), "Repeated TeX label")
    require(set(refs) <= set(labels), f"Unresolved labels {set(refs)-set(labels)}")
    bib = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    cites = {k.strip() for group in re.findall(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}", tex)
             for k in group.split(",")}
    require(len(set(bib)) == len(bib), "Repeated bibliography key")
    require(set(bib) == cites, f"Citation mismatch {set(bib) ^ cites}")
    results, digests = [], []
    section, counter = 0, 0
    for n, line in enumerate(tex.splitlines(), 1):
        if line.startswith(r"\section{"):
            section, counter = section + 1, 0
        hit = re.match(r"\\begin\{(theorem|lemma|proposition|corollary)\}(.*)", line)
        if hit:
            counter += 1
            title = re.fullmatch(r"\[([^]]+)\]\\label\{([^}]+)\}", hit[2])
            require(title, f"Missing result title or label at TeX line {n}")
            results.append((f"{section}.{counter}", hit[1].capitalize(), title[1], n))
            end = r"\end{" + hit[1] + "}"
            body, token, _ = "\n".join(tex.splitlines()[n-1:]).partition(end)
            require(token, f"Unclosed statement at line {n}")
            normalized = " ".join((body+end).split())
            digests.append((title[2], sha256(normalized.encode("utf-8")).hexdigest()))
    require(len(results) == 25, f"Expected 25 numbered statements, found {len(results)}")
    recorded = re.findall(r"^-- TeX (\S+) ([a-f0-9]{64})$", read(LEAN / "Statements.lean"), re.M)
    changed = [k for k, v in digests if dict(recorded).get(k) != v]
    require(digests == recorded, f"Review statement order and changes against Lean at {changed}")
    return results, len(bib)


def check_links():
    for path in (ROOT / "README.md", ROOT / "verification.md", ROOT / "checks/README.md"):
        src = read(path)
        for dest in re.findall(r"\[[^\]\n]*\]\(([^)\s]+)\)", src):
            if dest.startswith(("https://", "http://", "mailto:")):
                continue
            relative, _, anchor = dest.partition("#")
            target = (path.parent / relative).resolve() if relative else path
            require(target.is_relative_to(ROOT) and target.exists(), f"Missing {dest} in {path}")
            if re.fullmatch(r"L\d+", anchor):
                require(1 <= int(anchor[1:]) <= len(read(target).splitlines()), dest)
            elif anchor:
                body = read(target)
                headings = {re.sub(r"[^\w -]", "", s.lower()).replace(" ", "-")
                            for s in re.findall(r"^#+ (.*)$", body, re.M)}
                require(f'id="{anchor}"' in body or anchor in headings, f"Missing {dest} in {path}")


def check_index(results):
    index = read(ROOT / "verification.md")
    chunks = index.split('<a id="r')[1:]
    require(len(chunks) == len(results), "Index and paper length differ")
    names = []
    grouped = []
    for (num, kind, title, line), chunk in zip(results, chunks):
        expected = f'{num.replace(".", "-")}"></a>\n\n### [{kind} {num}](paper/main.tex#L{line}) · {title}'
        require(chunk.startswith(expected), f"Index header differs at {num}")
        grouped.append((num, chunk.partition("## Worked example")[0]))
    grouped.append(("worked example", index.partition("## Worked example")[2]))
    for num, group in grouped:
        links = re.findall(r"\[`([\w.]+)`\]\((lean/CollatzRank/[\w/]+\.lean)#L(\d+)\)", group)
        require(links, f"Missing Lean links at {num}")
        for name, file, n in links:
            line = read(ROOT / file).splitlines()[int(n)-1]
            decl = re.search(r"\b(?:theorem|lemma) ([\w.]+)", line)
            require(decl and name in (decl[1], "Blocks."+decl[1]), f"Broken declaration link {name}")
            names.append(f"{LIB}.{name}")
    types = re.findall(r"^#check ([\w.]+)", read(LEAN / "Statements.lean"), re.M)
    axioms = re.findall(r"^#print axioms ([\w.]+)", read(LEAN / "Audit.lean"), re.M)
    require(names == types, "The list in Statements.lean differs from the index")
    require(list(dict.fromkeys(names)) == axioms, "The list in Audit.lean differs from the index")
    return axioms


def run(log, *args):
    result = subprocess.run(args, cwd=LEAN, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    path = LOG / (log + ".log")
    path.write_text(result.stdout, encoding="utf-8")
    if result.returncode:
        raise RuntimeError(f"{' '.join(args)} failed. See {path}\n{result.stdout[-1700:]}")
    print(f"{log} passed", flush=True)
    return result.stdout


def audit(count, names):
    LOG.mkdir(parents=True, exist_ok=True)
    run("Build", "lake", "build")
    run("Interfaces", "lake", "env", "lean", "Interfaces.lean")
    types = run("Statements", "lake", "env", "lean", "Statements.lean")
    for name in names:
        require(re.search("^"+re.escape(name)+r"(?:\.\{|\s|$)", types, re.M),
                f"Type missing in Lean output for {name}")
    reports = run("Audit", "lake", "env", "lean", "Audit.lean")
    rows = re.findall(r"^'([\w.]+)' depends on axioms: \[([^]]*)\]", reports, re.M)
    require([name for name, _ in rows] == names, "Incomplete axiom report")
    for name, data in rows:
        deps = {n.strip() for n in data.split(",") if n.strip()}
        require(deps <= ALLOWED, f"Unexpected axiom in {name} {deps-ALLOWED}")
    report = run("Closure", "lake", "env", "lean", "Closure.lean")
    require(f"from {count} modules." in report, "Module count differs from the local source count")
    print(report.strip())
    tests = run("Examples", sys.executable, "-B", str(ROOT / "checks/examples.py"))
    require(tests.rstrip().endswith("Exact finite checks passed."), "Missing test summary")
    print(f"Full check passed. Logs in {LOG}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true",
                        help="check sources and the index without building or running the tests")
    args = parser.parse_args()
    count = source_modules()
    results, citations = paper()
    check_links()
    names = check_index(results)
    print(f"{count} modules, {len(results)} results, {len(names)} indexed declarations, "
          f"{citations} bibliography entries", flush=True)
    if not args.sources_only:
        audit(count, names)


if __name__ == "__main__":
    main()
