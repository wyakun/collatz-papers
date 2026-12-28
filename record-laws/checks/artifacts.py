"""Compare project source and olean files with the local Lake build traces."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

from build import HERE, project, require, read


def compare(modules, verbose=False):
    records = []
    for name, source in sorted(modules.items()):
        base = HERE / ".lake" / "build" / "lib" / "lean" / Path(*name.split("."))
        trace = base.with_suffix(".trace")
        require(trace.is_file(), f"No Lake trace for {name}. Run lake build first.")
        obj = json.loads(read(trace))
        inputs = [v for k, v in obj["inputs"] if k.endswith(".lean")]
        require(len(inputs) == 1, f"Inspect the source trace of {name}")
        records.append((source, inputs[0], name+".lean"))
        outputs = dict(reversed(v.split(".", 1)) for v in obj["outputs"]["o"])
        require(outputs.keys() == {"olean", "olean.server", "olean.private"},
                f"Inspect the olean files for {name}")
        for suffix, value in sorted(outputs.items()):
            records.append((base.with_suffix("."+suffix), value, name+"."+suffix))
    paths = "".join(path.as_posix()+"\n" for path, _, _ in records)
    proc = subprocess.run(["lake", "env", "lean", "--run", "Audit/Hashes.lean"], cwd=HERE,
                          input=paths.encode("utf-8"), stdout=subprocess.PIPE)
    output = proc.stdout.decode("utf-8")
    if proc.returncode:
        raise SystemExit(output)
    hashes = output.splitlines()
    require(len(hashes) == len(records), "Missing file hashes")
    for digest, (path, expected, key) in zip(hashes, records):
        require(digest == expected, f"Stale file for {key} at {path}. Run lake build.")
    inventory = "".join(f"{v}  {key}\n" for _, v, key in records)
    if verbose:
        print(inventory, end="")
    print(f"{len(records)} Lake hashes match the traces for {len(modules)} modules "
          "(source and three olean files per module).", flush=True)
    print("Lake hash inventory SHA256", hashlib.sha256(inventory.encode("utf-8")).hexdigest(),
          flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", action="store_true", help="print each hash")
    compare(project(), parser.parse_args().show)
