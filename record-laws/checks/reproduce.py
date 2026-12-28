"""Recompute the packets, run both drivers and compare their complete reports.

No positional arguments runs just the packet check. Supply two executable
paths for the two full runs. Build the producer with REPLAY enabled.
"""
import argparse
from fractions import Fraction
import hashlib
from pathlib import Path
import re
import subprocess
import sys

SOURCE = Path(__file__).resolve().parent
EXPECTED = {
    "sweeps": "c5ee1f2d6641848036ff1889a958aba698599584d19fad9ee056bed9daf5d7c7",
    "caps": "26a76f865fab4a83f09cad35c54e6910ee83121501d79910e600a8f827f5e7ca",
    "input": "12d8db3ac161126ba74ae78799447de980e3253179d30141b253c1e6d85cee4a",
    "header": "32a68ec77dd33ae5137fe13ec41034a436446c1ffab371889b3ad60f67b3cb61",
    "witness": "5c4bc962251fd58bf76f1eef2c03c661c70df71b4583a161034267fe2f1bef59",
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def python(script):
    return [sys.executable, "-B", "-u", str(SOURCE / (script+".py"))]


def check_packets():
    a = subprocess.check_output(python("sharp_rate") + ["--data"])
    b = subprocess.check_output(python("integer_input") + ["--data"])
    h = subprocess.check_output(python("integer_input") + ["--header"])
    require(a == b, "The input packets differ")
    for name, packet in (("input", a), ("header", h)):
        digest = hashlib.sha256(packet).hexdigest()
        print(name, "SHA256", digest, flush=True)
        require(digest == EXPECTED[name], f"Unexpected {name} packet")
    # Check the order of both parsers and the inclusion of the extra row.
    src, dst = list(map(int, a.split())), list(map(int, h.split()))
    require(src[:3] == [13, 128, 7] and len(src) == 3+1153*11+9, "Generator dimensions")
    require(len(dst) == 1152*20+9+128, "Checker dimensions")
    for i in range(1,1153):
        x, y = 3+11*i, 20*(i-1)
        require(src[x+1:x+11] == dst[y:y+10] and src[x] == dst[y+10], f"Row {i}")
        require(all(t == 0 for t in dst[y+11:y+20]), "Nonzero high term for exponent >= 2")
    require(src[-9:] == dst[-137:-128], "Tail weights")
    print("Distinct packet constructions agree, including all 11520 coefficient positions.",
          flush=True)
    return dst[-128:]


def run(script, paths, folder):
    lines = []
    prog = python(script) + [str(Path(p).resolve()) for p in paths]
    with subprocess.Popen(prog, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, encoding="utf-8", errors="replace") as proc:
        for line in proc.stdout:
            if not line.startswith("CAP "):
                print(line, end="", flush=True)
            lines.append(line)
    output = "".join(lines)
    if folder:
        (folder / (script+".txt")).write_text(output, encoding="utf-8", newline="\n")
    require(proc.returncode == 0, f"{script} failed with code {proc.returncode}")
    return output


def compare(a, b, limits):
    def rows(report, extra):
        lines = report.splitlines()
        require(lines and lines[-1] == "PASS", "Missing success result")
        # Compare complete lines, with no way to conceal duplicates by
        # including a second line containing the expected substring.
        shared = [
            "input SHA256 "+EXPECTED["input"],
            "values 408500982 min 35 max 122803888",
            "edges 1535665094 gap 35000000000",
            "Replay edges 1535665094 gap 35000000000 checked all 128 maxima",
            "PASS",
        ]
        record = [line for line in lines if not line.startswith(("CAP ", "sweep "))]
        require(sorted(record) == sorted(shared + extra), "Unexpected report fields")
        sweeps = "".join(line+"\n" for line in lines if line.startswith("sweep "))
        require(hashlib.sha256(sweeps.encode("ascii")).hexdigest() == EXPECTED["sweeps"],
                "Altered sweep report")
        caps = [line for line in lines if line.startswith("CAP ")]
        payload = ("\n".join(caps)+"\n").encode("ascii")
        pairs = []
        for line in caps:
            m = re.fullmatch(r"CAP ([1-9][0-9]*) ([1-9][0-9]*)", line)
            require(m, f"Invalid cap {line}")
            pairs.append((int(m[1]), int(m[2])))
        require([i for i, _ in pairs] == list(range(1025,1153)), "Incomplete cap list")
        head = min((lim-v, i) for (i, v), lim in zip(pairs, limits))
        require(head == (7340929922347, 1025), f"Unexpected cap headroom {head}")
        # Recompute each scaled tail bound using the row's own left endpoint.
        def value(i, v):
            x = (128+(i-1)%128) << ((i-1)//128)
            return Fraction((1584962499 * 10**8 - v)*x, 512 * 10**17)
        tail = min((value(i,v), i) for i, v in pairs)
        require(tail == (Fraction(1819840929922347,1562500000000000),1025),
                "Unexpected minimum tail coefficient")
        require(hashlib.sha256(payload).hexdigest() == EXPECTED["caps"], "Altered cap data")
        return pairs

    p = rows(a, [
        "D B T A sweeps slack warm 13 128 7 8/25 198 35 65",
        "minimum tail coefficient 1819840929922347/1562500000000000 at 1025 1.1646981951503022",
        "large-height margin 2675408669/676757812500 0.003953273415665224",
    ])
    q = rows(b, [
        "checker header SHA256 "+EXPECTED["header"],
        "witness bytes 1632586752 SHA256 "+EXPECTED["witness"],
        "Checked entries 408146688 range 35 122803888",
        "Checked.gap 408146688 terms 4081466880 active 1535665094 smallest gap 35000000000",
        "Checked.cap 45349632",
        "minimal cap headroom (7340929922347, 1025)",
    ])
    require(p == q, "Cap disagreement")
    print("Both verification routes agree on all 128 maxima. All counts and margins match.")
    print("CAP lines SHA256", EXPECTED["caps"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executables", nargs="*", help="sharp_grid and integer_check")
    parser.add_argument("--logs", type=Path, help="write both reports here")
    parser.add_argument("--reports", type=Path, help="compare two saved reports without new sweeps")
    args = parser.parse_args()
    if len(args.executables) not in (0,2) or args.executables and args.reports:
        parser.error("Give two executable paths, a report directory or no arguments")
    if args.logs and not args.executables:
        parser.error("--logs requires executable paths")
    limits = check_packets()
    if args.reports:
        compare(*[(args.reports / (name+".txt")).read_text(encoding="utf-8")
                  for name in ("sharp_rate","integer_input")], limits)
        print("Saved report comparison only. No table generated.")
    if args.executables:
        if args.logs:
            args.logs.mkdir(parents=True, exist_ok=True)
        a = run("sharp_rate", args.executables[:1], args.logs)
        b = run("integer_input", args.executables, args.logs)
        compare(a, b, limits)
    print("PASS")


if __name__ == "__main__":
    main()
