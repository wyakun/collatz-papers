"""Follow project declarations through their types, definitions and proofs.

Import the private parts of all project modules. Reuse the checks of
Audit/Closure.lean with additional edges for theorem and opaque values.
Works with the standard source layout and the installed Lean toolchain.
"""
import argparse
import re
import subprocess
import sys

from audit import commands, verify_inputs
from build import HERE, project, read, require
from verification_index import AUDIT, check_index


def extended(modules):
    source = read(AUDIT / "Closure.lean")
    anchor = "import Weights\n"
    require(source.count(anchor) == 1, "Inspect closure import")
    source = source.replace(anchor, "".join(f"import all {name}\n" for name in modules))
    anchor = "            | _ => direct"
    require(source.count(anchor) == 1, "Inspect dependency cases")
    source = source.replace(anchor, """            | .opaqueInfo v => direct ++ v.value.getUsedConstants
            | .thmInfo v => direct ++ v.value.getUsedConstants
""" + anchor)
    anchor = "          for dep in expanded do"
    require(source.count(anchor) == 1, "Inspect dependency loop")
    source = source.replace(anchor, """          if expanded.contains `sorryAx then
            throwError "Body unavailable for {name}"
""" + anchor)
    return source


def audit(show):
    modules = project()
    check_index()
    _, _, named, *_ = commands(True)
    src = extended(modules)
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=src.encode("utf-8"),
                          cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if show or proc.returncode:
        sys.stdout.buffer.write(proc.stdout)
        sys.stdout.buffer.flush()
    require(proc.returncode == 0, "Lean inspection failed")
    text = proc.stdout.decode("utf-8").replace("\r\n", "\n")
    require("warning:" not in text, "Lean warning, see --show")
    verify_inputs(text, named)
    match = re.search(r"Checked (\d+) visible declarations from (\d+) project modules\.", text)
    require(match and int(match[2]) == len(modules), "Incomplete project import")
    print("PASS including project proof bodies.", match[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", action="store_true", help="include the full output")
    audit(parser.parse_args().show)
