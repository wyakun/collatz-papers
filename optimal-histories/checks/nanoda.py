"""Optional external type check of every named article declaration.

After lake build, from optimal-histories/lean run
    lake env python -B ../checks/nanoda.py
Uses leanexport and nanoda_bin from the active toolchain. The dependency
closure flows through a pipe. No exported proof file is saved.
"""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from audit import ALLOWED, commands
from build import HERE, require
from verification_index import check_index


def tool(bin_dir, name):
    path = bin_dir / (name + (".exe" if os.name == "nt" else ""))
    require(path.is_file(), f"{name} is unavailable in this toolchain")
    return path


def run(config, names):
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    bin_dir = Path(prefix) / "bin"
    exporter, checker = (tool(bin_dir, name) for name in ["leanexport", "nanoda_bin"])
    digest = hashlib.sha256()
    size = 0
    with subprocess.Popen([exporter, "Histories", "--", *names], stdout=subprocess.PIPE) as source:
        with subprocess.Popen([checker, config], stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE) as target:
            try:
                while chunk := source.stdout.read(256*1024):
                    if not size:
                        print(chunk.splitlines()[0].decode("utf-8"), flush=True)
                    size += len(chunk)
                    digest.update(chunk)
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
    reported = set(re.findall(r"^axiom ([\w.]+?)(?:\.\{| |$)", output, re.M))
    require(reported == ALLOWED, f"Inspect printed axiom list {sorted(reported)}")


def main():
    require(Path.cwd().resolve() == HERE and (HERE/".lake/build/lib/lean/Histories.olean").is_file(),
            "Run from optimal-histories/lean after lake build")
    check_index()
    names = commands(True)[1]
    require(len(set(names)) == len(names) == 992, "Unexpected root declaration list")
    print("Requested roots", len(names))
    print("Inventory SHA256", hashlib.sha256(("\n".join(names)+"\n").encode()).hexdigest())
    settings = {"use_stdin": True, "permitted_axioms": sorted(ALLOWED),
                "unpermitted_axiom_hard_error": True, "nat_extension": True,
                "string_extension": True, "print_success_message": True, "pp_to_stdout": True}
    print("Nanoda configuration", json.dumps(settings), flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps(settings), encoding="utf-8")
        run(config, names)


if __name__ == "__main__":
    main()
