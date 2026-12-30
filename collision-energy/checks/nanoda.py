"""Optional external type check of the article source inventory and four upstream names.

After lake build, from collision-energy/lean run
    lake env python -B ../checks/nanoda.py
Uses leanexport and nanoda_bin from the active toolchain. Adapted
from record-laws/checks/nanoda.py. The dependency closure flows through a
pipe. No exported proof file is saved.
"""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from project import ALLOWED, LEAN as HERE, require, inventory
from verification_index import UPSTREAM


def tool(bin_dir, name):
    path = bin_dir / (name + (".exe" if os.name == "nt" else ""))
    require(path.is_file(), f"{name} is unavailable in this toolchain")
    return path


class RootCheck:
    """Track requested theorem/definition/inductive names in leanexport 3.1."""
    def __init__(self, names):
        self.wanted = set(names)
        self.prefixes = {".".join(n.split(".")[:i]) for n in names
                         for i in range(1, len(n.split("."))+1)}
        self.indices = {0: ""}
        self.found = set()
        self.tail = b""

    def feed(self, data):
        lines = (self.tail + data).split(b"\n")
        self.tail = lines.pop()
        for line in lines:
            if line.startswith(b'{"in":'):
                item = json.loads(line)
                s = item.get("str")
                if s and s["pre"] in self.indices:
                    parent = self.indices[s["pre"]]
                    name = (parent+"." if parent else "") + s["str"]
                    if name in self.prefixes:
                        self.indices[item["in"]] = name
            elif line.startswith((b'{"def":', b'{"thm":', b'{"opaque":', b'{"inductive":')):
                obj = next(iter(json.loads(line).values()))
                for part in obj.get("types", [obj]):
                    name = self.indices.get(part["name"])
                    if name in self.wanted:
                        self.found.add(name)

    def finish(self):
        if self.tail:
            self.feed(b"\n")
        require(self.found == self.wanted,
                f"Missing exported roots {sorted(self.wanted - self.found)}")
        print("Confirmed exported roots", len(self.found), flush=True)


def batches(names, budget=24000):
    """Stay safely below Windows' command length bound, including the executable path."""
    part, size = [], 0
    for name in names:
        cost = len(name.encode("utf-16-le"))//2 + 1
        require(cost < budget, "Unexpectedly long Lean name")
        if size+cost > budget:
            yield part
            part, size = [], 0
        part.append(name)
        size += cost
    if part:
        yield part


def run(config, names):
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    bin_dir = Path(prefix) / "bin"
    exporter, checker = (tool(bin_dir, name) for name in ["leanexport", "nanoda_bin"])
    digest = hashlib.sha256()
    size = 0
    roots = RootCheck(names)
    with subprocess.Popen([exporter, "Energy", "--", *names], stdout=subprocess.PIPE) as source:
        with subprocess.Popen([checker, config], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE) as target:
            try:
                while chunk := source.stdout.read(256*1024):
                    if not size:
                        print(chunk.splitlines()[0].decode("utf-8"), flush=True)
                    size += len(chunk)
                    digest.update(chunk)
                    roots.feed(chunk)
                    target.stdin.write(chunk)
            except BrokenPipeError:
                print("Verifier stopped accepting data", flush=True)
            finally:
                source.stdout.close()
                try:
                    target.stdin.close()
                except BrokenPipeError:
                    pass
            output = target.stdout.read().decode("utf-8", errors="replace")
    print(output.rstrip())
    print("Size of streamed export (bytes)", size)
    print("Stream SHA256", digest.hexdigest())
    print("Exit codes for exporter and checker", source.returncode, target.returncode)
    require(size and source.returncode == 0 and target.returncode == 0 and
            re.search(r"Checked \d+ declarations with no errors", output),
            "External verification did not complete successfully")
    roots.finish()
    reported = set(re.findall(r"^axiom ([\w.]+?)(?:\.\{| |$)", output, re.M))
    require(reported == ALLOWED, f"Inspect printed axiom list {sorted(reported)}")


def main():
    require(Path.cwd().resolve() == HERE and (HERE/".lake/build/lib/lean/Energy.olean").is_file(),
            "Run from collision-energy/lean after lake build")
    names = sorted(inventory()[1])
    names += UPSTREAM
    require(len(set(names)) == len(names), "Repeated exported name")
    print("Requested roots", len(names))
    print("Inventory SHA256", hashlib.sha256(("\n".join(names)+"\n").encode()).hexdigest())
    settings = {"use_stdin": True, "permitted_axioms": sorted(ALLOWED),
                "unpermitted_axiom_hard_error": True, "nat_extension": True,
                "string_extension": True, "print_success_message": True, "pp_to_stdout": True}
    print("Nanoda configuration", json.dumps(settings), flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps(settings), encoding="utf-8")
        parts = list(batches(names))
        require(sum(parts, []) == names, "Missing batch entries")
        for i, part in enumerate(parts, 1):
            print(f"Batch {i}/{len(parts)}, {len(part)} roots", flush=True)
            print("Batch inventory SHA256",
                  hashlib.sha256(("\n".join(part)+"\n").encode()).hexdigest(), flush=True)
            run(config, part)
        print("All requested roots exported and checked", len(names), flush=True)


if __name__ == "__main__":
    main()
