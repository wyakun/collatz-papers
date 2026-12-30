"""Inventory the proof sources and their direct, version-locked dependencies."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
import tomllib

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
AUDIT = LEAN / "Audit"
REPORT = ROOT / "results"
TEX = ROOT / "paper/main.tex"
TOOLCHAIN = "leanprover/lean4:v4.36.0"
MORRIS = "907302e6dcf796ad64261d668b18b12fecdd7096"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ALLOWED = {"propext", "Quot.sound", "Classical.choice"}
BANNED = re.compile(
    r"\b(?:sorry|admit|sorryAx|native_decide|axiom|unsafe|extern|implemented_by|"
    r"ofReduceBool|ofReduceNat|trustCompiler|opaque|addDecl)\b")
IMPORT = re.compile(r"^(?:(?:public|meta) )*import (?:all )?([\w.]+)\s*$", re.M)
DECL = re.compile(
    r"^(?:@\[.*?\] )?(?:noncomputable )?(?:scoped )?"
    r"(theorem|lemma|abbrev|def|inductive|structure|instance)\s+"
    r"([^\s:({]+)")


def require(ok: bool, message: str) -> None:
    if not ok:
        raise SystemExit(message)


def read(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def digest(data: str) -> str:
    return hashlib.sha256(data.encode("utf-8")).hexdigest()


def store(path: Path, data: str, write: bool) -> None:
    if write:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(data, encoding="utf-8", newline="\n")
    else:
        require(path.is_file() and read(path) == data,
                f"Missing or stale file {path.relative_to(ROOT)}")


def table(rows) -> str:
    return "".join("\t".join(map(str, line)) + "\n" for line in rows)


def uncommented(source: str) -> str:
    # Keep line numbers. This auxiliary scan is supplemented by the imported
    # environment check in Audit/Closure.lean and the external proof replay.
    while "/-" in source:
        new = re.sub(r"/-(?:(?!/-|-/).)*-/", lambda m: " " + "\n"*m[0].count("\n"),
                     source, flags=re.S)
        require(source != new, "Unbalanced block comment")
        source = new
    return re.sub(r"--.*", "", source)


def check_lock() -> None:
    require(read(LEAN / "lean-toolchain").strip() == TOOLCHAIN, "Toolchain changed")
    packages = json.loads(read(LEAN / "lake-manifest.json"))["packages"]
    lock = {p["name"]: p for p in packages}
    require(len(packages) == len(lock) == 10 and
            all(p["type"] == "git" and re.fullmatch("[a-f0-9]{40}", p["rev"])
                for p in packages), "Check the Lake manifest")
    config = tomllib.loads(read(LEAN / "lakefile.toml"))
    require(config["defaultTargets"] == ["Energy"], "Unexpected default target")
    require(config["leanOptions"]["autoImplicit"] is False, "Check implicit parameters")
    direct = {p["name"]: p for p in config["require"]}
    require(set(direct) == {"mathlib", "TaoCollatz"}, "Check direct dependencies")
    for name, repo, rev, specified in [
        ("mathlib", "leanprover-community/mathlib4", MATHLIB, "v4.36.0"),
        ("TaoCollatz", "gotrevor/tao-collatz", MORRIS, MORRIS),
    ]:
        url = "https://github.com/" + repo
        require(direct[name]["git"] == lock[name]["url"] == url and
                direct[name]["rev"] == lock[name]["inputRev"] == specified and
                lock[name]["rev"] == rev, f"Unexpected revision of {name}")


def inventory():
    check_lock()
    paths = sorted([LEAN / "Energy.lean", *(LEAN / "Energy").rglob("*.lean")])
    modules, declarations, imports = {}, {}, {}
    for path in paths:
        mod = ".".join(path.relative_to(LEAN).with_suffix("").parts)
        require(mod not in modules, f"Repeated module {mod}")
        modules[mod] = path
        code = uncommented(read(path))
        require(not BANNED.search(code), f"Review the trust boundary in {mod}")
        imports[mod] = set(IMPORT.findall(code))
        stack = []
        for i, line in enumerate(code.splitlines(), 1):
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            if line.startswith("end "):
                require(stack and stack.pop() == line.split()[1], f"Namespace at {mod}:{i}")
            if match := DECL.match(line):
                kind, suffix = match.groups()
                name = ".".join([*stack, suffix])
                require(name.startswith("Energy.") and name not in declarations,
                        f"Inspect the declaration {name}")
                declarations[name] = (kind, path, i)
        require(not stack, f"Unclosed namespace in {mod}")
    seen, todo = set(), ["Energy"]
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        require(mod in modules, f"No source for {mod}")
        seen.add(mod)
        for dep in imports[mod]:
            if dep.split(".")[0] == "Energy":
                todo.append(dep)
            else:
                require(dep.split(".")[0] in {"Mathlib", "TaoCollatz"},
                        f"Unexpected import {dep} in {mod}")
    require(seen == modules.keys(), f"Unused sources {sorted(modules.keys()-seen)}")
    return modules, declarations


if __name__ == "__main__":
    modules, names = inventory()
    print(f"{len(modules)} modules, {len(names)} explicit names in the source inventory, two direct dependencies.")
