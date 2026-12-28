"""Generate, stream, check and hash the 22-bit reduced witness. No table files."""
import argparse
import re
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from subprocess import Popen, PIPE, check_output
import tempfile

from reproduce import EXPECTED, check_packets, python, require

CAP_DIGEST = "220176676749baadb9c70ee6919a209c8e611636af6cee472cd83e0797b39898"
ENTRIES = 313677563
SIZE = (22*ENTRIES+7)//8
DIGEST = "ae9212d9a741078500d1274f4512b47a875359375e55748d818bcd63e468f439"


def check(compact, producer):
    limits = check_packets()
    src = check_output(python("integer_input")+["--data"])
    header = check_output(python("integer_input")+["--header"])
    require(sha256(src).hexdigest() == EXPECTED["input"], "Input changed")
    require(sha256(header).hexdigest() == EXPECTED["header"], "Header changed")
    original, reduced = sha256(), sha256()
    n = m = 0
    with tempfile.TemporaryFile() as log:
        with Popen([str(producer.resolve()), "198", "35", "65", "--stream"],
                   stdin=PIPE, stdout=PIPE) as gen:
            try:
                gen.stdin.write(src)
                gen.stdin.close()
                data = gen.stdout.read(1 << 20)
                require(data, "No witness")
                with Popen([str(compact.resolve())], stdin=PIPE, stdout=PIPE, stderr=log) as chk:
                    try:
                        chk.stdin.write(header)
                        while data:
                            original.update(data)
                            n += len(data)
                            require(n <= 1632586752, "Too much input")
                            require(chk.stdin.write(data) == len(data), "Short write")
                            data = gen.stdout.read(1 << 20)
                        chk.stdin.close()
                        for data in iter(lambda: chk.stdout.read(1 << 20), b''):
                            reduced.update(data)
                            m += len(data)
                            require(m <= SIZE, "Too much output")
                        require(chk.wait() == 0, "Packed verification failed")
                    except BaseException:
                        chk.kill()
                        log.seek(0)
                        print(log.read().decode(errors="replace"))
                        raise
                require(gen.wait() == 0, "Generation failed")
            except BaseException:
                gen.kill()
                raise
        log.seek(0)
        report = log.read().decode("ascii").replace("\r\n", "\n")
    print(report.rstrip())
    print("Original witness", n, "bytes SHA256", original.hexdigest())
    require(n == 1632586752 and original.hexdigest() == EXPECTED["witness"], "Unexpected source")
    print("Reduced witness", m, "bytes SHA256", reduced.hexdigest())
    require(m == SIZE and reduced.hexdigest() == DIGEST, "Unexpected packed witness")
    cap_hash, b = validate(report, limits)
    print("Reduced CAP SHA256", cap_hash)
    print("Reduced minimum tail coefficient", b)
    print("PASS")


def validate(report, limits):
    """Check the entire diagnostic block from compact.cpp."""
    expected = [
        "Intervals for 0,1,2 cells 4821 2680 4019",
        "Stored 313677563 omitted 94469125 width 22",
        "Quotient range 79943 3508682 inactive replacements 145",
        "Gap checks 313677563 active terms 1535665094 smallest gap 1479539907",
        "Active values 2798005 122803870",
        "Cap checks 45349632 headroom 7366897116550 at 1025",
        "Packed bytes 862613299",
    ]
    lines = report.splitlines()
    require(len(lines) == 135 and lines[:5]+lines[-2:] == expected, "Packed summary or length")
    caps = []
    for line in lines[5:-2]:
        require(re.fullmatch(r"CAP [1-9][0-9]{3} [1-9][0-9]{0,17}", line), "Malformed cap row")
        caps.append(tuple(map(int, line.split()[1:])))
    require(len(limits) == 128 and [i for i, _ in caps] == list(range(1025, 1153)), "Cap indices")
    require(all(0 < v <= limit for (_, v), limit in zip(caps, limits)), "Cap bound")
    headroom = min((limit-v, i) for (i, v), limit in zip(caps, limits))
    require(headroom == (7366897116550, 1025), "Unexpected minimum headroom")
    canonical = "".join(f"CAP {i} {v}\n" for i, v in caps).encode("ascii")
    cap_hash = sha256(canonical).hexdigest()
    require(cap_hash == CAP_DIGEST, "Unexpected reduced maxima")

    def coefficient(i, v):
        return Fraction((1584962499*10**8-v) * (128+(i-1)%128), 2*10**17)
    b = min((coefficient(i,v),i) for i,v in caps)
    require(b == (Fraction(36397337942331, 31250000000000), 1025), "Unexpected tail value")
    require(b[0] >= Fraction(29,25), "Tail bound")
    return cap_hash, b


def saved(text, limits):
    """Recheck the verification block from compact.py, excluding producer progress."""
    lines = text.splitlines()
    offsets = [i for i, s in enumerate(lines) if s.startswith("Intervals for ")]
    require(len(offsets) == 1, "Missing or repeated packed summary")
    lines = lines[offsets[0]:]
    cap_hash, b = validate("\n".join(lines[:135]), limits)
    require(lines[135:] == [
        "Original witness 1632586752 bytes SHA256 " + EXPECTED["witness"],
        f"Reduced witness {SIZE} bytes SHA256 " + DIGEST,
        "Reduced CAP SHA256 " + cap_hash,
        f"Reduced minimum tail coefficient {b}",
        "PASS"
    ], "Invalid packed report trailer")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs", nargs="*", type=Path, help="producer and compact checker")
    parser.add_argument("--check-log", type=Path, help="read a saved compact.py report")
    args = parser.parse_args()
    if args.check_log and not args.programs:
        saved(args.check_log.read_text(encoding="utf-8-sig"), check_packets())
        print("PASS. Verified packed report only. No witness generated.")
    elif not args.check_log and len(args.programs) == 2:
        check(args.programs[1], args.programs[0])
    else:
        parser.error("Supply two program paths or --check-log FILE")
