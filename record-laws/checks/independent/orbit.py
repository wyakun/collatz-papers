"""Independent packet construction, exact arithmetic checks and streaming control.
Run with two executable paths, or pass --check-log FILE to inspect previous output.
No arguments constructs and compares packets only. No project imports or table on disk.
"""
from math import ceil
from fractions import Fraction as F
from hashlib import sha256
from subprocess import Popen, PIPE, check_output
from time import monotonic
from pathlib import Path
import argparse
import os
import sys

if not __debug__:
    raise RuntimeError("assertions required")
ROOT = next(p for p in Path(__file__).resolve().parents
            if (p / 'checks' / 'sharp_grid.cpp').is_file())
P, V, PU, GU, RL = 10**9, 10**8, 630929755, 369070248, 1584962499
N = 2*3**11


def packet():
    # Consecutive base-2 bins, with m_i=512*t_i.
    mesh = [128]
    while mesh[-1] < 65536:
        m = mesh[-1]
        mesh.append(m+(1 << (m.bit_length()-8)))
    assert len(mesh) == 1153 and mesh[-1] == 65536 and mesh[1024] == 32768
    assert all(m == (128+i % 128)*2**(i//128) for i, m in enumerate(mesh))
    src = [13, 128, 7]
    dst = []
    max_sum = -1
    for i, m in enumerate(mesh):
        left = 3*mesh[i-1 if i else 0]
        bound = F(left+512, left)**41
        M = []
        for k in range(10):
            # Obtain a seed only. Certify the rounded answer by exact cross-products.
            z = ceil(PU*(GU/P)**k*(1+512/left)**(41/84))
            fn = bound*F(PU*GU**k, P**k)**84
            while z**84 < fn:
                z += 1
            while (z-1)**84 >= fn:
                z -= 1
            assert (z-1)**84 < fn <= z**84 and 0 < z < 2**32
            M.append(z)
        max_sum = max(max_sum, sum(M))
        tips = []
        for k in range(10):
            high = F(3*m+512, 1024*2**k)
            v = V-int(V*F(8, 25)/high) if high > 128 else 0
            if high > 128:
                assert k == 0 and v-1 < V*(1-F(8, 25)/high) <= v
            tips.append(v)
        src += [tips[0], *M]
        if i:
            dst += M+tips
    T = [ceil(P*F(GU, P)**k) for k in range(9)]
    src += T
    dst += T
    limits = {}
    for i in range(1025, 1153):
        limit = RL*V-ceil(F(P*V*29*512, 25*mesh[i-1]))
        assert 0 < limit < 2**60
        limits[i] = limit
        dst.append(limit)
    assert max_sum < 2*P and sum(T) < 2*P
    print("Max sum of M", max_sum, "sum of T", sum(T), "T", T)
    print("Analytic margin before subtracting 1/500", 2*F(29, 25)
          * F(630929752, P)*F(128, 385)-F(41, 252)-F(8, 25))
    assert len(src) == 3+1153*11+9 and len(dst) == 23177

    def to_bytes(a):
        return (" ".join(map(str, a))+"\n").encode("ascii")
    return to_bytes(src), to_bytes(dst), limits, mesh


def check_packets(src, dst):
    for script, option, packet in [('sharp_rate', '--data', src), ('integer_input', '--data', src), ('integer_input', '--header', dst)]:
        their = check_output([sys.executable, '-B', str(ROOT/'checks'/(script+'.py')), option])
        assert their == packet
        print("Matched", script, option, sha256(packet).hexdigest())
    assert sha256(src).hexdigest() == "12d8db3ac161126ba74ae78799447de980e3253179d30141b253c1e6d85cee4a"
    assert sha256(dst).hexdigest() == "32a68ec77dd33ae5137fe13ec41034a436446c1ffab371889b3ad60f67b3cb61"


CAP_DIGEST = "26a76f865fab4a83f09cad35c54e6910ee83121501d79910e600a8f827f5e7ca"


def cap_rows(txt):
    records = []
    seen_digest = False
    for line in txt.splitlines():
        if line.startswith("CAP SHA256"):
            assert not seen_digest and line == "CAP SHA256 " + CAP_DIGEST
            seen_digest = True
        elif line.lstrip().startswith("CAP"):
            _, i, z = line.split()
            assert line == f'CAP {int(i)} {int(z)}'
            records.append((int(i), int(z)))
    assert [i for i, z in records] == list(range(1025, 1153))
    return records


def audit_result(result, limits, mesh, reports):
    data = cap_rows(result)
    for i, z in data:
        assert 0 < z <= limits[i]
        assert 25*mesh[i-1]*z + 29*512*P*V <= 25*mesh[i-1]*RL*V
    h = min((limits[i]-z, i) for i, z in data)
    b = min(((F(RL, P)-F(z, P*V))*F(mesh[i-1], 512), i) for i, z in data)
    print("Headroom", h, "coefficient", b)
    assert h == (7340929922347, 1025)
    assert b == (F(1819840929922347, 1562500000000000), 1025)
    normalized = ''.join(f'CAP {i} {v}\n' for i, v in data).encode('ascii')
    print("CAP SHA256", sha256(normalized).hexdigest())
    assert sha256(normalized).hexdigest() == CAP_DIGEST
    if reports:
        for name in ("integer_input", "sharp_rate"):
            path = reports/(name+'.txt')
            assert cap_rows(path.read_text(encoding='utf-8')) == data
            print("128 maxima match", path.name)


def write_all(pipe, payload):
    if pipe.write(payload) != len(payload):
        raise RuntimeError("Short pipe write")


def replay(src, dst, writer, reader):
    start = monotonic()
    env = dict(os.environ)
    env.setdefault("OMP_NUM_THREADS", "4")
    writer, reader = writer.resolve(), reader.resolve()
    if not writer.is_file() or not reader.is_file():
        raise FileNotFoundError("Specify the generator and orbit checker executables")
    with Popen([str(writer), '198', '35', '65', '--stream'], stdin=PIPE, stdout=PIPE, env=env) as gen:
        try:
            write_all(gen.stdin, src)
            gen.stdin.close()
            # Start the verifier only after the first chunk is available.
            chunk = gen.stdout.read(1 << 20)
            print("First generated word at", round(monotonic()-start, 1), "s")
            if not chunk:
                raise RuntimeError("The generator produced no table")
            with Popen([str(reader)], stdin=PIPE, stdout=PIPE) as check:
                try:
                    write_all(check.stdin, dst)
                    digest = sha256()
                    count = 0
                    while chunk:
                        count += len(chunk)
                        assert count <= 1152*N*4
                        digest.update(chunk)
                        write_all(check.stdin, chunk)
                        chunk = gen.stdout.read(1 << 20)
                    check.stdin.close()
                    result = check.stdout.read().decode('ascii')
                    if check.wait():
                        raise RuntimeError("The orbit checker failed")
                    print("\n".join(result.splitlines()))
                except BaseException:
                    check.kill()
                    raise
            if gen.wait():
                raise RuntimeError("The generator failed")
        except BaseException:
            gen.kill()
            raise
    print("Third witness", count, "bytes", digest.hexdigest())
    assert count == 1152*N*4
    assert digest.hexdigest() == "5c4bc962251fd58bf76f1eef2c03c661c70df71b4583a161034267fe2f1bef59"
    print("Runtime", round(monotonic()-start, 1), "s")
    return result


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executables", type=Path, nargs="*", help="sharp_grid and orbit_check")
    parser.add_argument("--reports", type=Path, help="compare 128 maxima against two previous reports")
    parser.add_argument("--check-log", type=Path,
                        help="compare maxima from a saved log without generating the table")
    args = parser.parse_args()
    if len(args.executables) not in (0, 2) or (args.executables and args.check_log):
        parser.error("Pass either two executable paths, a saved log, or no arguments")
    if not args.executables and args.reports and not args.check_log:
        parser.error("--reports needs a fresh run or --check-log")
    src, dst, limits, mesh = packet()
    check_packets(src, dst)
    if args.executables:
        audit_result(replay(src, dst, *args.executables), limits, mesh, args.reports)
    elif args.check_log:
        result = args.check_log.read_text(encoding='utf-8-sig')
        audit_result(result, limits, mesh, args.reports)
        print("Checked saved maxima only. No table generated.")
    else:
        print("Checked packets only. No table generated.")
    print('PASS')
