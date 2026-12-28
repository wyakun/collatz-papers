"""Second computation of the threshold-only question, separately from exactness.

For each endpoint y, work backwards to all legal predecessors with odd
or even final gap according to y mod 3. At depth 13 the last predecessor
is itself also the residue of the parent in the grid whenever it is a unit.
"""
from bisect import bisect_right
from collections import Counter

if not __debug__:
    raise SystemExit("Run without -O")
d29,d19,d18 = 2**29, 2**19, 2**18
walls = [3*(128+s%128)*2**(s//128)+512 for s in range(1,1153)]
wrong = Counter()
excess = 0
parents = pairs = 0
h = [(0,0,0)]
for j in range(1,14):
    m = 3*len(h)
    nxt = [(0,0,0)] * m
    for initial in (1,2):
        # For y=1 mod 3 the legal exponents are even, for y=2 mod 3 odd.
        exps = [(a,2**a) for a in range(3-initial, j+3, 2)]
        for y in range(initial,m,3):
            q=t=v=0
            for a,z in exps:
                p = (z*y-1)//3 % (m//3)
                x,l,r = h[p]
                q = max(q,(d29+3*x)//z)
                t = max(t,(d19+3*l)//z)
                v = max(v,(d18+3*r)//z)
            nxt[y] = (q,t,v)
            if j<13:
                continue
            assert q >= t*1024 >= v*2048
            excess += t < q//1024
            for a,z in exps:
                if a>10:
                    break
                p=(z*y-1)//3%(m//3)
                if p%3 == 0:
                    continue
                pairs += 1
                k=bisect_right(walls,(512*z*q)//d29)
                assert k == bisect_right(walls,(512*z*t)//d19)
                s=bisect_right(walls,(512*z*v)//d18)
                assert s <= k
                if s<k:
                    assert s+1==k
                    wrong[a]+=1
                    assert v*512*z < walls[s]*d18
                    assert q*512*z >= walls[s]*d29
                    print("Flipped at 18", "i",k,"r",p,"a",a,"y",y,"values",q,t,v)
    h=nxt
assert sum(wrong.values()) == 30 and pairs == 3542940 and excess == 57353
print("Parent and exponent pairs",pairs,"below exact final floor at 19",excess)
print("Gate differences at 19 are 0, at 18 by exponent",sorted(wrong.items()))
print("PASS")
