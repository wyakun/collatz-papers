"""Compare the complete CAP blocks across methods and exercise the parser.

Only the maxima and any associated digests are verified here. A saved
report does not replace verification of the table.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re

ORIGINAL = "26a76f865fab4a83f09cad35c54e6910ee83121501d79910e600a8f827f5e7ca"
PACKED = "220176676749baadb9c70ee6919a209c8e611636af6cee472cd83e0797b39898"
MARKS = ("CAP SHA256 ", "Reduced CAP SHA256 ",
         "All 128 compact maxima independently reproduced. Digest ")


def read_log(path):
    raw = path.read_bytes()
    return raw.decode("utf-16" if raw[:2] in (b"\xff\xfe", b"\xfe\xff") else "utf-8-sig")


def maxima(text, digest):
    values = []
    seen = False
    for line in text.splitlines():
        if line.startswith(MARKS):
            if seen or not any(line == prefix + digest for prefix in MARKS):
                raise ValueError("Conflicting or repeated digest")
            seen = True
            continue
        if not line.lstrip().startswith("CAP"):
            continue
        i = len(values) + 1025
        block = re.fullmatch(rf"CAP {i} ([1-9][0-9]{{0,17}})", line)
        if not block:
            raise ValueError(f"Unexpected row at {i}")
        values.append(int(block[1]))
    canonical = "".join(f"CAP {i} {v}\n" for i, v in enumerate(values, 1025))
    if len(values) != 128 or sha256(canonical.encode("ascii")).hexdigest() != digest:
        raise ValueError("Incomplete or changed CAP block")
    return values


def changes(data, target):
    rows = [line for line in data.splitlines() if re.match(r"CAP [0-9]", line)]
    n = 0

    def reject(bad):
        nonlocal n
        assert data != bad
        try:
            maxima(bad, target)
        except ValueError:
            n += 1
        else:
            raise RuntimeError("Altered block accepted")

    for row in rows:
        _, i, v = row.split()
        for change in (f"CAP {i} {int(v)+1}", f"CAP {i} {int(v)-35}", f"CAP {i} 0{v}",
                       f"CAP 0{i} {v}", "", f"{row}\n{row}", " " + row):
            reject(data.replace(row, change))
    for x, y in zip(rows, rows[1:]):
        reject(data.replace(x + "\n" + y, y + "\n" + x))
    for mark in MARKS:
        digest = mark + target
        if digest in data:
            reject(data.replace(digest, digest + "0"))
            reject(data.replace(digest, digest + "\n" + digest))
    return n


def compare(files, target, test):
    series = None
    for p in files:
        data = read_log(p).replace("\r\n", "\n")
        got = maxima(data, target)
        assert series is None or series == got
        series = got
        print(p.name, len(got), "rows", target)
        if test:
            assert maxima(data.replace("\n", "\r\n"), target) == got
            print("LF and CRLF accepted. Alterations rejected", changes(data, target))
    return series


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--original", type=Path, nargs="+", required=True)
    ap.add_argument("--packed", type=Path, nargs="+", required=True)
    ap.add_argument("--test", action="store_true")
    args = ap.parse_args()
    original = compare(args.original, ORIGINAL, args.test)
    packed = compare(args.packed, PACKED, args.test)
    gaps = []
    for i, (x, y) in enumerate(zip(original, packed), 1025):
        assert 0 < y < x and y % 35 == 0
        # Row i uses the mesh at i-1 in the cap inequality.
        mesh = (i-897)*256
        assert 25*mesh*(1584962499*10**8-x) >= 29*512*10**17
        gaps.append((x-y, i))
    assert min(gaps) == (3075128122, 1126)
    assert max(gaps) == (50484287030, 1136)
    print("Reduction in the 128 maxima, min and max", min(gaps), max(gaps))
    print("PASS")


if __name__ == "__main__":
    main()
