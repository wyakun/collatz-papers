"""Independent stream audit. To run the full generation, give the paths
to sharp_grid, compact, packed_orbit, in that order. A single path to
packed_orbit runs only the inexpensive predecessor and layout checks.
The two large tables exist in pipes and memory only.
"""
import argparse
from fractions import Fraction as F
from hashlib import sha256
from math import ceil
from pathlib import Path
import os
import subprocess as sp
import sys
import tempfile
from reconcile import PACKED, maxima, read_log
from time import monotonic

if not __debug__:
    raise RuntimeError("Assertions required")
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



def checked_write(pipe, data):
    if pipe.write(data) != len(data):
        raise IOError("Short pipe write")


def caps(text):
    assert text.count('CAP SHA256 ') <= 1
    records=[]
    for line in text.splitlines():
        if line.startswith('CAP SHA256 '):
            assert line == 'CAP SHA256 220176676749baadb9c70ee6919a209c8e611636af6cee472cd83e0797b39898'
            continue
        if line.startswith('CAP '):
            _, i, z = line.split()
            assert line == f'CAP {int(i)} {int(z)}'
            records.append((int(i), int(z)))
    assert [i for i, _ in records] == list(range(1025, 1153))
    return records


def validate(canonical, report, audit, limits, mesh, previous):
    assert report.count('CAP ') >= 128
    assert 'Packed bytes 862613299' in report.splitlines()
    assert 'Gap checks 313677563 active terms 1535665094 smallest gap 1479539907' in report.splitlines()
    a=caps(audit)
    assert a==caps(report)
    if previous:
        assert a==list(enumerate(previous,1025))
    for i,z in a:
        assert z>0 and z%35==0
        assert 25*mesh[i-1]*z+29*512*P*V <= 25*mesh[i-1]*RL*V
        print('CAP', i, z)
    dig = sha256(''.join(f'CAP {i} {v}\n' for i,v in a).encode('ascii')).hexdigest()
    assert dig == canonical
    head = min((limits[i]-v,i) for i,v in a)
    tail = min(((F(RL,P)-F(v,P*V))*F(mesh[i-1],512),i) for i,v in a)
    assert head == (7366897116550,1025)
    assert tail == (F(36397337942331,31250000000000),1025)
    print("All 128 compact maxima independently reproduced. Digest",dig)
    print("Minimum headroom",head,"minimum coefficient",tail)


def stream(paths, src, header, limits, mesh, previous, threads):
    writer, compact, independent = [str(p.resolve()) for p in paths]
    start=monotonic()
    env=dict(os.environ,OMP_NUM_THREADS=str(threads))
    programs=[]
    def launch(command, **more):
        p=sp.Popen(command,stdin=sp.PIPE,stdout=sp.PIPE,env=env,**more)
        programs.append(p)
        return p
    # Only the small stderr diagnostics are redirected to a temporary file.
    with tempfile.TemporaryFile(dir=Path.cwd()) as compact_log:
        try:
            generate=launch([writer,'198','35','65','--stream'])
            checked_write(generate.stdin,src)
            generate.stdin.close()
            data=generate.stdout.read(1<<20)
            if not data:
                raise RuntimeError("No table returned")
            print("First chunk after",round(monotonic()-start,2),"seconds",flush=True)
            pack=launch([compact],stderr=compact_log)
            audit=launch([independent])
            checked_write(pack.stdin,header)
            checked_write(audit.stdin,header)
            n=0
            original=sha256()
            # Duplicate the single row-ordered stream into the two processes.
            while data:
                n+=len(data)
                assert n<=1632586752
                checked_write(pack.stdin,data)
                checked_write(audit.stdin,data)
                original.update(data)
                data=generate.stdout.read(1<<20)
            pack.stdin.close()
            assert generate.wait()==0
            assert n==1632586752 and original.hexdigest()=="5c4bc962251fd58bf76f1eef2c03c661c70df71b4583a161034267fe2f1bef59"
            m=0
            reduced=sha256()
            # The audit process now reads the genuine compressed data, checking
            # every field and replacing its stored comparison value with it.
            for data in iter(lambda: pack.stdout.read(1<<20),b''):
                m+=len(data)
                assert m<=862613299
                checked_write(audit.stdin,data)
                reduced.update(data)
            audit.stdin.close()
            assert pack.wait()==0
            assert m==862613299 and reduced.hexdigest()=="ae9212d9a741078500d1274f4512b47a875359375e55748d818bcd63e468f439"
            result=audit.stdout.read().decode('ascii')
            assert audit.wait()==0
            # Print only after the reader has closed its diagnostic stream.
            # A single log may merge stderr and stdout on either system.
            print("Original",n,original.hexdigest(),flush=True)
            print("Compressed",m,reduced.hexdigest(),flush=True)
            compact_log.seek(0)
            report=compact_log.read().decode('ascii')
            for line in report.splitlines():
                if not line.startswith("CAP "):
                    print("Producer diagnostic",line)
            validate("220176676749baadb9c70ee6919a209c8e611636af6cee472cd83e0797b39898",
                     report, result, limits, mesh, previous)
            print("Elapsed",round(monotonic()-start,2),"seconds",flush=True)
        except BaseException:
            for p in programs:
                if p.poll() is None:
                    p.kill()
            for p in programs:
                p.wait()
            compact_log.seek(0)
            print(compact_log.read().decode('ascii',errors='replace'))
            raise
        finally:
            for p in programs:
                p.stdin.close()
                p.stdout.close()

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("programs",nargs="+",type=Path)
    parser.add_argument("--threads",type=int,default=4)
    parser.add_argument("--previous",type=Path,help="optional prior compact log")
    args=parser.parse_args()
    if len(args.programs) not in (1,3) or not all(p.is_file() for p in args.programs):
        parser.error("Supply one checker path or three executable paths")
    if args.previous and not args.previous.is_file():
        parser.error("Prior report missing")
    if args.previous and len(args.programs)!=3:
        parser.error("--previous needs a full generation")
    previous=maxima(read_log(args.previous),PACKED) if args.previous else None
    assert 1<=args.threads<=6
    src,head,limit,mesh=packet()
    for payload,digest in [(src,"12d8db3ac161126ba74ae78799447de980e3253179d30141b253c1e6d85cee4a"),
                           (head,"32a68ec77dd33ae5137fe13ec41034a436446c1ffab371889b3ad60f67b3cb61")]:
        assert sha256(payload).hexdigest()==digest
        print("Input bytes",len(payload),digest,flush=True)
    if len(args.programs)==1:
        sp.run([str(args.programs[0].resolve()),"--setup"],input=head,check=True)
    else:
        stream(args.programs,src,head,limit,mesh,previous,args.threads)
    print("PASS")
