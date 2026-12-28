"""Build both integer packets and stream the witness through a separate checker.

python -B integer_input.py ./sharp_grid ./integer_check
python -B integer_input.py --data  (same ASCII packet as sharp_rate.py --data)
python -B integer_input.py --header (first line consumed by integer_check)

Only the Python standard library is required. No local imports. The large
witness goes through pipes. No persistent binary file is created.
"""
import hashlib
import subprocess
import sys
from pathlib import Path

DEN, VAL = 10**9, 10**8
PU, GU, RHO = 630929755, 369070248, 1584962499
N, ROWS = 354294, 1152


def mesh(i):
    return (128 + i % 128) * 2**(i//128)


def wall(i):
    return 3*mesh(i) + 512


def ceil_root(x, y, p):
    """1 + floor(((x-1)//y)^(1/p)), computed with integer Newton steps."""
    if x == 0:
        return 0
    n = (x-1)//y
    z = 1 << ((n.bit_length() + p-1)//p)
    while z > 0:
        u = ((p-1)*z + n//z**(p-1))//p
        if u >= z:
            break
        z = u
    assert z**p*y < x <= (z+1)**p*y
    return z+1


def tip(i, a):
    d = 512*2**a
    if 128*d >= wall(i):
        return 0
    return ceil_root((25*wall(i) - 8*d)*VAL, 25*wall(i), 1)


def coefficients(i):
    j = max(0, i-1)
    for k in range(10):
        yield ceil_root((PU*GU**k)**84 * wall(j)**41,
                        (DEN**k)**84 * (3*mesh(j))**41, 84)


def tail(k):
    return ceil_root(GU**k*DEN, DEN**k, 1)


def limit(i):
    """The largest admissible bandSum, exact division after rearrangement."""
    a = 25*mesh(i-1)
    b = a*RHO*VAL - 29*512*DEN*VAL
    z = b//a
    assert 0 < z < 2**60 and a*z <= b < a*(z+1)
    return z


def line(numbers):
    return (" ".join(map(str, numbers))+"\n").encode("ascii")


def packets():
    producer = [13, 128, 7]
    checker = []
    for i in range(ROWS+1):
        w = list(coefficients(i))
        assert sum(w) < 2*DEN
        producer.extend([tip(i, 1), *w])
        if i:
            checker.extend(w)
            checker.extend(tip(i, a) for a in range(1, 11))
    producer.extend(tail(k) for k in range(9))
    checker.extend(tail(k) for k in range(9))
    checker.extend(limit(i) for i in range(1025, 1153))
    return line(producer), line(checker)


def digest(message):
    return hashlib.sha256(message).hexdigest()


def run(writer, reader, data, header):
    print("input SHA256", digest(data))
    print("checker header SHA256", digest(header), flush=True)
    with (subprocess.Popen([str(Path(writer).resolve()), "198", "35", "65", "--stream"],
                           stdin=subprocess.PIPE, stdout=subprocess.PIPE) as src,
          subprocess.Popen([str(Path(reader).resolve())], stdin=subprocess.PIPE,
                           stdout=subprocess.PIPE) as dst):
        try:
            src.stdin.write(data)
            src.stdin.close()
            dst.stdin.write(header)
            count = 0
            h = hashlib.sha256()
            while True:
                chunk = src.stdout.read(2**22)
                if not chunk:
                    break
                dst.stdin.write(chunk)
                count += len(chunk)
                h.update(chunk)
            dst.stdin.close()
            report = dst.stdout.read().decode("ascii")
            if src.wait() or dst.wait():
                raise RuntimeError("producer or checker failed")
        except BaseException:
            src.kill()
            dst.kill()
            raise
    assert count == 4*N*ROWS
    print("witness bytes", count, "SHA256", h.hexdigest())
    caps = [tuple(map(int, row.split())) for row in report.splitlines()]
    assert [i for i, v in caps] == list(range(1025, 1153))
    for i, v in caps:
        assert v > 0 and 25*mesh(i-1)*v+29*512*DEN*VAL <= 25*mesh(i-1)*RHO*VAL
        print("CAP", i, v)
    print("minimal cap headroom", min((limit(i)-v, i) for i, v in caps))
    print("PASS")


def main():
    if not __debug__:
        raise SystemExit("Enable assertions")
    data, header = packets()
    if sys.argv[1:] == ["--data"]:
        sys.stdout.buffer.write(data)
    elif sys.argv[1:] == ["--header"]:
        sys.stdout.buffer.write(header)
    elif len(sys.argv) == 3:
        run(*sys.argv[1:], data, header)
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
