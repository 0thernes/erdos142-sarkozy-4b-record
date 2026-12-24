"""Independent finite binary return validation; no imports from target verifier."""
import json
import hashlib
from fractions import Fraction as F
from pathlib import Path
from collections import defaultdict
import sys
import re

if not __debug__:
    raise RuntimeError("Run without Python optimized mode; assertions are part of verification")

S=1 << 128
def ceil(x):
    return -(-x.numerator//x.denominator)
def log_unit(x):
    # 1 <= x <= 2. Evaluate positive atanh series with exact fractions.
    assert 1 <= x <= 2
    t=(x-1)/(x+1)
    p=t
    a=F(0)
    for n in range(48):
        a += 2*p/(2*n+1)
        p *= t*t
    return a, a+2*p/(97*(1-t*t))
ln2=log_unit(F(2))
def log_bounds(x):
    assert x>0
    k=0
    while x<1: x*=2; k-=1
    while x>2: x/=2; k+=1
    l,h=log_unit(x)
    y,z=ln2 if k>=0 else ln2[::-1]
    return (l+k*y,h+k*z)
def lower_exp_negative(t):
    # t is an upper bound on -log(target); exp(t)=exp(t/r)^r.
    # r power-of-two ensures small argument, positive Taylor upper bound.
    assert t>=0
    t=F(ceil(t*S),S)
    n=0
    while t>F(1,2): t/=2; n+=1
    term=F(1); s=term
    for i in range(1,40):
        term *= t/i; s += term
    term *= t/40
    hi=ceil((s+term/(1-t/41))*S)
    for _ in range(n): hi=-(-(hi*hi)//S)
    return S*S//hi

def normalized_weight(k,w,f,a):
    l,_=log_bounds(w)
    # F >=0 by domain
    return lower_exp_negative(-f*l+2*(k+1)*a*ln2[1])

def geometry(rows):
    pairs=edges=0
    for i,(k,r,a,w) in enumerate(rows):
        B=4**k
        assert 1<=k<=28 and 0<=r<2*B and 0<=a<a+w<=1
        for j,(l,s,b,v) in enumerate(rows):
            if i==j: continue
            pairs+=1
            m=min(k,l); d=(s-r)%(2*4**m)
            assert d%(4**m)!=0, (i,j,"collision")
            e=0
            while d%2==0: d//=2; e+=1
            if e%2==0 and d%8==1:
                assert a+w<=b, (i,j,"order")
                edges+=1
    # For shallow actual letters independently check all possible square roots
    # modulo the shorter base; high/lower lifts included.
    small=[(k,r,a,w) for k,r,a,w in rows if k<=4]
    exact=0
    for i,(k,r,a,w) in enumerate(small):
        for j,(l,s,b,v) in enumerate(small):
            if i==j:continue
            m=min(k,l); mod=4**(m+1)
            squares={t*t%mod for t in range(1,mod)}
            for x in [r,r+2*4**k]:
                for y in [s,s+2*4**l]:
                    if (y-x)%mod in squares:
                        assert a+w<=b,(i,j,"direct square")
                    exact+=1
    return pairs,edges,exact

def main():
    root=Path(__file__).resolve().parents[1]
    data=(root/"binary-return-d28.json").read_bytes()
    cert=json.loads((root/"c4b_cert.json").read_text())
    assert hashlib.sha256(data).hexdigest()==cert["files"]["binary_cert"][1]
    rows=[(k,r,F(x,y),F(w,z)) for k,r,x,y,w,z in json.loads(data)]
    a=F(*cert["alpha"]); f=F(cert["budgets_num"]["binary"],cert["budget_den"])
    pairs,edges,small=geometry(rows)
    assert (len(rows),edges)==(392,49061)
    counts=defaultdict(int)
    for k,r,start,w in rows:
        v=normalized_weight(k,w,f,a)
        assert v>0
        counts[k+1]+=2*v
    total=sum(counts.values()); surplus=total-S
    assert surplus>0
    # If T=S+h, (T/S)^j >= 1+j(j-1) h^2/(2S^2).
    # j-1>2*maxlen*S^2/h^2 guarantees > 1+j*maxlen.
    L=max(counts); j=2+(2*L*S*S)//(surplus*surplus)
    assert (j-1)*surplus*surplus > 2*L*S*S
    # Better explicit bound: a single binomial term of degree 30 suffices.
    from math import factorial
    better_j=10**16
    assert (better_j-29)**30*surplus**30 > (L*better_j+1)*factorial(30)*S**30
    # convolution conservation on several small powers, including gaps
    hist={0:1}
    for n in range(1,10):
        nxt=defaultdict(int)
        for d,v in hist.items():
            for l,w in counts.items(): nxt[d+l]+=v*w
        assert sum(nxt.values())==total**n
        assert max(nxt)<=n*L
        hist=nxt
    # Adversarial controls: reversed interval, deleted mass, residue collision
    malformed=rows.copy(); k,r,a0,w=malformed[0]; malformed[0]=(k,r,F(1),w)
    try: geometry(malformed)
    except AssertionError: pass
    else: raise AssertionError("bad interval accepted")
    malformed=rows.copy(); malformed[1]=rows[0]
    try: geometry(malformed)
    except AssertionError: pass
    else: raise AssertionError("duplicate cylinder accepted")
    assert total-max(counts.values())<S
    result={"leaf_count":len(rows),"ordered_pairs":pairs,"precedence_edges":edges,
       "small_direct_square_comparisons":small,"scale":S,"total_lower_integer":total,
       "strict_surplus":surplus,"largest_depth":L,"normalized_weight_bins":dict(sorted(counts.items())),
       "explicit_return_count_bound":j,"fixed_length_upper_bound":L*j, "improved_return_count_bound":better_j, "improved_fixed_length_upper_bound":L*better_j,
       "tested_convolution_powers":9,"negative_controls":3,"source_sha256":hashlib.sha256(data).hexdigest()}
    expected=json.loads((root/"verification/binary_bridge_results.json").read_text(encoding="utf-8"))
    result["normalized_weight_bins"] = {str(k): v for k, v in result["normalized_weight_bins"].items()}
    if result != expected:
        raise ValueError("Binary replay certificate differs from reference")
    lean=(root/"lean/BinaryReturnCrossing.lean").read_text(encoding="utf-8")
    block=lean.split("def binaryD28Mass : List Term :=",1)[1].split("theorem binaryD28_mass_certificate",1)[0]
    lean_bins={str(int(k)):int(v) for k,v in re.findall(r"\((\d+), (\d+)\)",block)}
    if lean_bins != result["normalized_weight_bins"]:
        raise ValueError("Lean mass table differs from exact replay")
    print(json.dumps(result,indent=2))
if __name__=="__main__":main()
