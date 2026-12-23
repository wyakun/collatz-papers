"""Check the numbered results and refresh GitHub line links after source edits.

The parser follows this article's single shared theorem counter and its
top-level Lean declaration style. It fails on missing or ambiguous targets.
It does not assess the mathematical meaning of the linked declarations.
"""
import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / "verification.md"
TEX = ROOT / "paper" / "main.tex"
AUDITS = ("Main", "Statements")
THEOREM = re.compile(
    r"\\begin\{(lemma|theorem|corollary|proposition)\}"
    r"(?:\[([^\n]*?)\])?\s*\\label\{([^}]+)\}")
GROUP = re.compile(r"^-- (\d+\.\d+)  (\S+)  (.+)$", re.M)
ENTRY = re.compile(
    r'^<a id="r(\d+-\d+)"></a>\n\n### (\w+) (\d+\.\d+) · ([^\n]+)\n\n'
    r'\[`([^`]+)`\]\(paper/main.tex#L(\d+)\) · '
    r'\[Audit\]\(lean/Audit/(\w+)\.lean#L(\d+)\)', re.M)
LEAN_LINK = re.compile(r'\[`([^`\n]+)`\]\((lean/Collatz/[^)\n]+?\.lean)#L(\d+)\)')
DECL = re.compile(
    r"^(?:noncomputable )?(?:def|abbrev|theorem|lemma|structure|inductive|class) "
    r"([^\s({:\[]+)")


def read(path):
    return path.read_text(encoding="utf-8")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def paper_results():
    source = read(TEX)
    sections = list(re.finditer(r"^\\section\{", source, re.M))
    results = {}
    for section, start in enumerate(sections, 1):
        end = sections[section].start() if section < len(sections) else len(source)
        for number, hit in enumerate(THEOREM.finditer(source, start.start(), end), 1):
            kind, title, label = hit.groups()
            require(label not in results, f"Duplicate TeX label {label}")
            line = source.count("\n", 0, source.index(r"\label{", hit.start())) + 1
            results[label] = (f"{section}.{number}", kind.title(), title, line)
    count = len(re.findall(r"\\begin\{(?:lemma|theorem|corollary|proposition|definition)\}",
                           source))
    require(count and len(results) == count, "Check the TeX counters and labels.")
    return results


def audit_groups():
    groups = {}
    for stem in AUDITS:
        source = read(ROOT / "lean" / "Audit" / f"{stem}.lean")
        headers = list(GROUP.finditer(source))
        for i, hit in enumerate(headers):
            number, label, title = hit.groups()
            require(label not in groups, f"Duplicate audit group {label}")
            end = headers[i + 1].start() if i + 1 < len(headers) else len(source)
            names = set(re.findall(r"^#check (\S+)$", source[hit.end():end], re.M))
            require(names, f"No checks for {label}")
            line = source.count("\n", 0, hit.start()) + 1
            groups[label] = (number, title, stem, line, names)
    return groups


def declarations():
    # The files use named namespaces and anonymous sections. Track the
    # namespace as well as any explicit qualifier on a declaration.
    locations = {}
    for path in sorted((ROOT / "lean" / "Collatz").rglob("*.lean")):
        stack = []
        for n, line in enumerate(read(path).splitlines(), 1):
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end ") and stack and line.split()[1] == stack[-1]:
                stack.pop()
            elif hit := DECL.match(line):
                name = ".".join([*stack, hit[1]])
                require(name not in locations, f"Ambiguous declaration {name}")
                locations[name] = (path.relative_to(ROOT).as_posix(), n)
    return locations


def check_index(write=False):
    paper, groups = paper_results(), audit_groups()
    require(paper.keys() == groups.keys(), "The TeX and paper audit labels disagree.")
    source = read(INDEX)
    entries = list(ENTRY.finditer(source))
    require([e[5] for e in entries] == list(paper),
            "The numbered index entries must match the TeX labels in order.")
    require(len(entries) == source.count("(paper/main.tex#L") ==
            source.count("[Audit](lean/Audit/"), "Malformed or extra statement links.")
    require(f"**{len(paper)} numbered mathematical statements**" in source,
            "Check the result count in the index.")
    for i, hit in enumerate(entries):
        key, kind, number, title, label, _, stem, _ = hit.groups()
        num, typ, heading, _ = paper[label]
        audit_num, audit_heading, target, _, names = groups[label]
        require(number == num == audit_num and key == num.replace(".", "-")
                and kind == typ and stem == target and heading == title == audit_heading,
                f"Number, heading or audit mismatch for {label}")
        end = entries[i + 1].start() if i + 1 < len(entries) else len(source)
        linked = {m[1] for m in LEAN_LINK.finditer(source, hit.end(), end)}
        missing = names - linked
        require(not missing, f"Missing links in {label}: {sorted(missing)}")

    def statement(hit):
        label = hit[5]
        return re.sub(r"main\.tex#L\d+", f"main.tex#L{paper[label][3]}",
                      re.sub(r"\.lean#L\d+", f".lean#L{groups[label][3]}", hit[0]))

    lean = declarations()

    def declaration(hit):
        name = hit[1]
        require(name in lean, f"Unknown Lean declaration {name}")
        path, n = lean[name]
        return f"[`{name}`]({path}#L{n})"

    updated, count = LEAN_LINK.subn(declaration, ENTRY.sub(statement, source))
    require(count == source.count("](lean/Collatz/"), "Malformed Lean declaration link.")
    if source != updated:
        if not write:
            raise SystemExit("Stale source links. Run python checks/verification_index.py --write")
        INDEX.write_text(updated, encoding="utf-8", newline="\n")
    print(f"{len(entries)} TeX links, {len(entries)} audit links, {count} Lean links checked.")
    return len(entries)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true",
                        help="update the source locations in verification.md")
    check_index(parser.parse_args().write)
