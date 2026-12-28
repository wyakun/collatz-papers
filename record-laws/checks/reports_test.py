"""Test the report checker against alterations, without a new table generation."""
import argparse
from pathlib import Path
import re

from reproduce import check_packets, compare, require


def test(folder, packed, orbit):
    limits = check_packets()
    a, b = [(folder / (name+".txt")).read_text(encoding="utf-8")
            for name in ("sharp_rate", "integer_input")]
    compare(a, b, limits)
    print("Accepted the two original reports.")
    caps = [s for s in a.splitlines() if s.startswith("CAP ")]
    same = caps[1]
    first = caps[0]
    altered = same[:9] + str(int(same[9:])-1)
    tests = [
        ("extra digit on a summary", a, b.replace("Checked.cap 45349632", "Checked.cap 453496320")),
        ("duplicate summary", a, b.replace("PASS", "Checked.cap 45349632\nPASS")),
        ("both maxima set to zero", a.replace(first, "CAP 1025 0"), b.replace(first, "CAP 1025 0")),
        ("both maxima off by one", a.replace(same, altered), b.replace(same, altered)),
        ("wrong packet", a.replace("12d8db3a", "12d8db3b"), b),
        ("extra row", a.replace(same, same+"\n"+same), b),
        ("missing row", a, b.replace(first+"\n", "")),
        ("truncated output", a, b.replace("PASS", "")),
        ("truncated gap", a.replace("35000000000", "3500000000"), b),
        ("unexpected warning", a.replace("PASS", "warning\nPASS"), b),
        ("noncanonical number", a, b.replace(same, "CAP 01026 "+same[9:])),
        ("sweep changed", a, b.replace("sweep 198", "sweep 199")),
        ("corrupt digest", a, re.sub("5c4bc962", "5c4bc963", b)),
    ]
    for name, x, y in tests:
        require((x, y) != (a, b), "Ineffective test for "+name)
        try:
            compare(x, y, limits)
        except RuntimeError as exc:
            print(f"Rejected {name} ({exc})")
        else:
            raise SystemExit("Accepted invalid data for "+name)
    print("PASS", len(tests), "alterations rejected")
    if packed:
        from compact import saved, DIGEST, CAP_DIGEST
        text = packed.read_text(encoding="utf-8-sig")
        saved(text, limits)
        print("Accepted the packed report.")
        values = [s for s in text.splitlines() if s.startswith("CAP ")]
        row = values[1]
        altered = f"CAP 1026 {int(row.split()[2])+1}"
        tests = [
            ("one packed maximum off by one", row, altered),
            ("incorrect minimum headroom", values[-1], "CAP 1152 157582748084976760"),
            ("duplicate packed row", row, row+"\n"+row),
            ("bad packed width", "width 22", "width 23"),
            ("missing packed row", row, ""),
            ("tampered packed gap", "1479539907", "1479539906"),
            ("noncanonical packed row", row, row.replace("1026", "01026")),
            ("packed digest", DIGEST, DIGEST[::-1]),
            ("packed cap digest", CAP_DIGEST, CAP_DIGEST[::-1]),
            ("truncated packed report", "PASS", ""),
        ]
        reject(text, tests, lambda x: saved(x, limits))
    if orbit:
        from independent.orbit import packet, audit_result, CAP_DIGEST
        text = orbit.read_text(encoding="utf-8-sig")
        _, _, bounds, mesh = packet()
        check = lambda x: audit_result(x, bounds, mesh, folder)
        check(text)
        print("Accepted the orbit report.")
        line = "CAP SHA256 "+CAP_DIGEST
        reject(text, [
            ("duplicate orbit digest", line, line+"\n"+line),
            ("tampered orbit digest", CAP_DIGEST, CAP_DIGEST[::-1]),
            ("wrong orbit row", same, "CAP 1026 "+str(int(same[9:])+1)),
            ("duplicate orbit row", same, same+"\n"+same),
            ("missing orbit row", same, ""),
            ("noncanonical orbit row", same, "CAP 01026 "+same[9:]),
        ], check)


def reject(text, tests, check):
    for name, before, after in tests:
        x = text.replace(before, after)
        require(x != text, "Ineffective alteration for "+name)
        try:
            check(x)
        except (AssertionError, RuntimeError, ValueError):
            print("Rejected", name)
        else:
            raise SystemExit("Accepted invalid data for "+name)
    print("PASS", len(tests), "additional alterations rejected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", type=Path)
    parser.add_argument("--compact-log", type=Path)
    parser.add_argument("--orbit-log", type=Path)
    args = parser.parse_args()
    test(args.reports, args.compact_log, args.orbit_log)
