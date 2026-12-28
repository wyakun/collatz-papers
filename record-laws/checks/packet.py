"""Check every constant of the direct checker's input packet in the Lean kernel.

Run after lake build. --emit writes a self-contained list of block theorems
for use with lake env lean (with Weights.Packet available). No native evaluation.
"""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re
import subprocess
import sys

from audit import ALLOWED
from build import HERE, require
from integer_input import packets


def generate(packet, size):
    a = list(map(int, packet.split()))
    require(len(a) == 23177 and all(0 <= x < 2**64 for x in a), "Packet length or range")
    require((" ".join(map(str, a)) + "\n").encode("ascii") == packet, "Noncanonical packet")
    lines = ["module", "public import Weights.Packet", "", "public section", "", "open Collatz.Weights.Grid", "",
             "set_option maxRecDepth 4096", "set_option maxHeartbeats 2500000", ""]
    names = []
    covered = []
    for i in range(0, len(a), size):
        row = a[i:i+size]
        v = sum(x << (64*j) for j, x in enumerate(row))
        covered.extend((v >> (64*j)) % 2**64 for j in range(len(row)))
        key = "packetBlock" + str(i)
        names.append(key)
        lines += [f"theorem {key} : ∀ j < {len(row)},",
                  f"    atWord j 0x{v:x} = packetEntry ({i}+j) := by",
                  "  apply packet_correct", "  decide +kernel",
                  "#print axioms " + key, ""]
    require(covered == a, "Incorrect block encoding")
    return "\n".join(lines).encode("utf-8"), names


def check(source, names, show):
    p = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=HERE, input=source,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if show or p.returncode:
        sys.stdout.buffer.write(p.stdout)
        sys.stdout.buffer.flush()
    require(p.returncode == 0, "Lean rejected the packet or failed to complete")
    text = p.stdout.decode("utf-8").replace("\r\n", "\n")
    require("warning:" not in text, "Unexpected Lean warning")
    reports = re.findall(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^]]*)\]|"
                         r"does not depend on any axioms)", text, re.M)
    require(Counter(name for name, _ in reports) == Counter(names), "Incomplete axiom output")
    used = {a.strip() for _, axs in reports for a in axs.split(",") if a.strip()}
    require(used <= ALLOWED, f"Inspect axiom output {used}")
    print(f"Verified {len(reports)} blocks covering all 23177 checker constants.")
    print("11520 multipliers, 11520 upper candidates, 9 tail weights, 128 integer limits.")
    print("Axioms used", ", ".join(sorted(used)) or "none")
    print("This check covers the header, not the 408146688 values of the witness.")
    print("PASS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", type=Path, help="only write a Lean source file")
    parser.add_argument("--show", action="store_true", help="print all block axiom reports")
    args = parser.parse_args()
    require(__debug__, "Enable Python assertions")
    header = packets()[1]
    source, names = generate(header, 100)
    print("Checker header SHA256", hashlib.sha256(header).hexdigest())
    print("Lean source SHA256", hashlib.sha256(source).hexdigest(), flush=True)
    if args.emit:
        args.emit.write_bytes(source)
        return
    check(source, names, args.show)


if __name__ == "__main__":
    main()
