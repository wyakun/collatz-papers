"""After lake build, run lake env python -B ../checks/audit.py --all from lean/."""
from __future__ import annotations

import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess
import sys

from project import (ALLOWED, AUDIT, BANNED, LEAN, REPORT, ROOT, TOOLCHAIN,
                     digest, read, require, store, table, uncommented)
from verification_index import UPSTREAM, generate, pair


def prior_path():
    candidates = {Path(p).resolve() for p in os.environ.get("LEAN_SRC_PATH", "").split(os.pathsep)
                  if p and (Path(p) / "TaoCollatz/Sec6/MixingFromDecay.lean").is_file()}
    require(len(candidates) == 1, "Expected a unique TaoCollatz source in the Lake environment")
    path = candidates.pop()
    require(read(path / "lean-toolchain").strip() == TOOLCHAIN, "Wrong TaoCollatz toolchain")
    return path


def commands(names, definitions):
    header = "import Energy\n"
    source = read(AUDIT / "Closure.lean")
    contract = read(AUDIT / "Contracts.lean")
    require(contract.startswith(header), "Check imports in Contracts.lean")
    require(not BANNED.search(uncommented(contract)), "Inspect the contract checks")
    count = len(re.findall("^example ", uncommented(contract), re.M))
    require(count >= 50, "Missing type and normalization checks")
    cmds = [source, "\nsection", contract[len(header):], "end\n"]
    for name in names:
        cmds.extend(pair(name))
    for name in definitions:
        if name != UPSTREAM[0]:
            cmds.append(f"#print {name}")
    return "\n".join(cmds) + "\n", count


def inspect(text, names, decls, links):
    reports = re.findall(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^]]*)\]|"
                         r"does not depend on any axioms)", text, re.M)
    actual = Counter(n for n, _ in reports)
    expected = Counter(names)
    require(actual == expected, "Axiom reports differ. "
            f"Missing {list(expected-actual)[:6]}, extra {list(actual-expected)[:6]}")
    records = [("declaration", "kind", "axioms", "paper_links", "source", "line")]
    for n, axs in sorted(reports):
        used = {a.strip() for a in axs.split(",") if a.strip()}
        require(used <= ALLOWED, f"Unexpected axioms {used-ALLOWED} in {n}")
        if n in decls:
            kind, path, line = decls[n]
            source = path.relative_to(ROOT).as_posix()
        else:
            require(n in UPSTREAM, f"Unknown external name {n}")
            kind, source, line = "upstream", "TaoCollatz", ""
        records.append((n, kind, " ".join(sorted(used)), " ".join(links.get(n, [])), source, line))
    return table(records)


def closure(text, modules, decls, prior):
    entries = re.findall(r"^Module (\S+) (\d+)$", text, re.M)
    modcount = {m: int(c) for m, c in entries}
    actual = {m for m in modcount if m.split(".")[0] == "Energy"}
    require(actual == modules.keys(), f"Missing or extra modules {actual ^ modules.keys()}")
    original = set(modcount)-actual
    require(len(modcount) == len(entries) and len(original) == 33, "Check the dependency closure")
    lines = [("module", "visible", "source_SHA256_LF")]
    for mod in sorted(modcount):
        path = modules[mod] if mod in actual else prior / (mod.replace(".", "/")+".lean")
        require(path.is_file(), f"Missing source {mod}")
        lines.append((mod, modcount[mod], digest(read(path))))
    for key in ["Mixing", "PairMoment", "CriticalTail", "Entropy.Regular",
                "Entropy.HasDensity", "Entropy.FromBelow"]:
        require(text.count(f"Checked expanded result types for Energy.{key}") == 1,
                f"Missing type inspection for {key}")
    count = sum(n.startswith("Energy.Results.") for n in decls)
    require(text.count(f"Checked {count} result types") == 1, "Result types changed")
    ax = set(re.findall(r"^Permitted axiom (\S+)$", text, re.M))
    require(ax == ALLOWED, f"Inspect visible axioms {ax}")
    print(f"{sum(modcount[m] for m in actual)} visible declarations in {len(actual)} article modules.")
    print(f"{sum(modcount[m] for m in original)} visible declarations in {len(original)} TaoCollatz modules.")
    print(f"Expanded {count} result types. Axioms used: {', '.join(sorted(ax))}.")
    return table(lines)


def audit(args):
    require(Path.cwd().resolve() == LEAN and (LEAN / ".lake/build/lib/lean/Energy.olean").is_file(),
            "Build the project, then run this script from lean/ under lake env")
    prior = prior_path()
    modules, decls, links, definitions = generate()
    names = list(dict.fromkeys([*links, *definitions]))
    if args.all:
        names += sorted(decls.keys() - set(names))
    source, count = commands(names, definitions)
    proc = subprocess.run(["lean", "--stdin"], cwd=LEAN, input=source.encode("utf-8"),
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = proc.stdout.decode("utf-8").replace("\r\n", "\n")
    if args.show or proc.returncode:
        sys.stdout.buffer.write(proc.stdout)
    if proc.returncode:
        raise SystemExit(proc.returncode)
    require(not re.search(r":\d+:\d+: (?:warning|error)", text), "Inspect diagnostics with --show")
    modrows = closure(text, modules, decls, prior)
    axrows = inspect(text, names, decls, links)
    store(REPORT / "modules.tsv", modrows, args.write)
    if args.all:
        store(REPORT / "axioms.tsv", axrows, args.write)
    print(f"{count} interface checks. {len(names)} paired type and axiom reports "
          f"including {len(UPSTREAM)} upstream names.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="check every declaration in the article source inventory")
    parser.add_argument("--write", action="store_true", help="update reports during a full audit")
    parser.add_argument("--show", action="store_true", help="show all Lean output including types")
    opts = parser.parse_args()
    require(not opts.write or opts.all, "Updating reports requires --all")
    audit(opts)
