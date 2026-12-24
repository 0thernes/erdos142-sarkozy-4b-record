"""Exact nine-component budget certificate using the independent base-437 code.
No dependence on the doubled chord histogram or original numerical verifier.
"""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from math import factorial
from functools import lru_cache
import json,hashlib,sys
if not __debug__: raise RuntimeError('The exact verifier must not be run with Python optimization')
S=1<<128
def ceil(a,b):
    assert b>0
    return -(-a//b)
def unitlog(a,b):
    assert b<=a<=2*b
    n,d=a-b,a+b
    lo=S*n//d; hi=ceil(S*n,d)
    l=h=0
    for j in range(48):
        k=2*j+1
        l+=lo//k; h+=ceil(hi,k)
        lo=lo*n*n//(d*d); hi=ceil(hi*n*n,d*d)
    # hi now bounds S*y^97, y<=1/3. Remainder <= (9/4)*hi/97.
    return 2*l,2*h+ceil(9*hi,4*97)
LOG2=unitlog(2,1)
@lru_cache(None)
def logq(a,b):
    assert a>0 and b>0
    k=a.bit_length()-b.bit_length()
    if k>=0:b<<=k
    else:a<<=-k
    if a<b:a*=2;k-=1
    l,h=unitlog(a,b)
    if k>=0:return l+k*LOG2[0],h+k*LOG2[1]
    return l+k*LOG2[1],h+k*LOG2[0]
def exp_negative_lower(z):
    """Return integer <= S*exp(-z/S), z nonnegative integer."""
    assert z>=0
    k=0
    while 2*z>S:z=ceil(z,2);k+=1
    term=S;upper=S
    for i in range(1,40):
        term=ceil(term*z,S*i);upper+=term
    term=ceil(term*z,S*40)
    # z<=S/2; ratios of remaining terms <= 1/(2*41).
    upper+=ceil(82*term,81)
    for _ in range(k):upper=ceil(upper*upper,S)
    return S*S//upper
@lru_cache(None)
def power_lo(a,b,fnum,fden):
    l,h=logq(a,b)
    if a>b or fnum<0:raise ValueError("power requires 0<x<=1 and f>=0")
    z=ceil(-l*fnum,fden)
    return exp_negative_lower(z)

def validate_binary(leaves):
    assert len(leaves)==392
    edges=0
    for i,(k,r,a,b,w,z) in enumerate(leaves):
        ai,wi=F(a,b),F(w,z)
        assert 1<=k<=28 and 0<=r<2*4**k and 0<=ai<ai+wi<=1 and wi<1
        for j,(l,s,c,e,v,f) in enumerate(leaves):
            if i==j:continue
            m=min(k,l);h=(s-r)%(2*4**m)
            if h%(4**m)==0:raise ValueError("binary prefix collision")
            valuation=0
            while h%2==0:h//=2;valuation+=1
            if valuation%2==0 and h%8==1:
                if ai+wi>F(c,e):raise ValueError("binary interval precedence")
                edges+=1
    return edges

def read_inputs(root,d):
    f=d/"q437_base_opt.txt";b=f.read_bytes()
    assert hashlib.sha256(b).hexdigest()=="96c0fba19c2a8ddbb7ec1f927d2849bd400092acef815f4783aa675fe08817a0"
    rows=[list(map(int,x.split())) for x in b.decode().splitlines()]
    assert rows[0]==[3645] and len(rows)==3646
    bs=json.loads((d/"base437_results.json").read_text(encoding="utf-8-sig"))
    assert bs["vertices"]==3645 and bs["backwards"]==0
    assert bs["forward_span"]==bs["backward_span"]==10000000000000037
    assert 0<bs["min_weight"]<=bs["max_weight"]<bs["forward_span"]
    b=(root/"q215_kikuchi_d6.json").read_bytes()
    assert hashlib.sha256(b).hexdigest()=="51a59b80579860c8f32cbb1dbbcd029a4c7cf5e18c80e4bf2dda7c57048f908b"
    k=json.loads(b);W=k["W3_int"];R=k["R_int"]
    sw=json.loads((d/"sweep215_results.json").read_text())
    assert sw["source_sha256"]==hashlib.sha256(b).hexdigest()
    assert sw["forward"]["span"]==sw["backward"]["span"]==1000000014629546798274553148179668593860329669955
    b=(root/"binary-return-d28.json").read_bytes()
    assert hashlib.sha256(b).hexdigest()=="054d7eb7fb9dabd696b46e2f8192c10dc2e38d2961a110ed91f8c302eaf183bc"
    leaves=json.loads(b)
    assert validate_binary(leaves)==49061
    return rows[1:],bs["forward_span"],W,R,leaves

def verify(root,d,cert,inp,doubled=None):
    rows,span,W,R,leaves=inp
    alpha=F(*cert["alpha"]);B=cert["budget_den"];bud=cert["budgets_num"]
    required={"3","7","11","31","59","103","5,43","19,23","binary"}
    assert set(bud)==required and type(B)==int and B>0
    assert all(type(x)==int and 0<x<B for x in bud.values())
    # Prime chain witnesses separately verified, including reverse nonresidue.
    chains={3:[0,1],7:[0,1,2],11:[0,1,4,5],31:[0,1,8,5,2,9,10],59:[0,1,28,17,22,4,26,20,29],103:[0,1,29,92,2,61,17,30,93,18,19]}
    allprimes=[2,3,5,7,11,19,23,31,43,59,103]
    assert len(set(allprimes))==len(allprimes)
    assert all(not any(p%x==0 for x in range(2,p)) for p in allprimes)
    c=2*alpha-1
    margins={}
    for p,chain in chains.items():
        qr={x*x%p for x in range(1,p)}
        assert all((y-x)%p in qr and (x-y)%p not in qr for i,x in enumerate(chain) for y in chain[i+1:])
        lhs=F(B-bud[str(p)],B)*logq(len(chain),1)[0]
        rhs=c*logq(p,1)[1]
        margins[str(p)]=int(lhs-rhs)
    # Positive factor powers, exact transfer contraction.
    fnum=bud["5,43"]
    L=1000000014629546798274553148179668593860329669955
    M=max(x for a in R for b in a for x in b)
    assert max(w for aa in W for bb in aa for w in bb)*M**3<L
    pw=[[[power_lo(w*M**3,L,fnum,B) for w in u] for u in v] for v in W]
    pr=[[[power_lo(w,M,fnum,B) for w in u] for u in v] for v in R]
    v=[[sum(pw[a][b][c] for a in range(17)) for c in range(17)]for b in range(17)]
    for _ in range(3):
        v=[[sum(v[b][c]*pr[b][c][k] for b in range(17)) for k in range(17)]for c in range(17)]
    num=sum(map(sum,v))
    margins["5,43"]=int(logq(num,S**4)[0]-c*logq(215**6,1)[1])
    # Single base 19,23 code, no doubling or histogram assumption.
    fnum=bud["19,23"]
    if doubled is None:
        moment=sum(power_lo(row[-1],span,fnum,B) for row in rows)
        F437=19**3*23**2
    else:
        dspan,drows=doubled
        moment=0; count_total=0
        for lo,hi,count,excess in drows:
            assert 0<lo<=hi<dspan and count>0 and 0<=excess<=count*(hi-lo)
            a=power_lo(lo,dspan,fnum,B)
            if hi==lo:
                assert excess==0; moment+=count*a
            else:
                b=power_lo(hi,dspan,fnum,B); den=hi-lo
                moment+=((count*den-excess)*a+excess*b)//den
            count_total+=count
        assert count_total==3645**2
        F437=(19**3*23**2)**2
    margins["19,23"]=int(logq(moment,S)[0]-c*logq(F437,1)[1])
    # Finite binary first-return leaf normalized mass.
    fnum=bud["binary"]
    bsum=0
    bins=defaultdict(int)
    for k,r,a,b,w,z in leaves:
        lw=logq(w,z)[0]
        exponent=ceil(-lw*fnum,B)+ceil(2*(k+1)*LOG2[1]*alpha.numerator,alpha.denominator)
        v=2*exp_negative_lower(exponent)
        bins[k+1]+=v;bsum+=v
    margins["binary"]=bsum-S
    if bsum<=S:raise ValueError("binary moment too small")
    n=(10**14 if doubled is None else 10**16);Lmax=max(bins)
    assert (n-29)**30*(bsum-S)**30 > (Lmax*n+1)*factorial(30)*S**30
    if any(x<=0 for x in margins.values()):raise ValueError(("nonpositive component margin",margins))
    surplus=F(sum(bud.values()),B)-alpha
    if surplus<=0:raise ValueError("nonpositive total budget surplus")
    return {"alpha":[alpha.numerator,alpha.denominator],"budget_den":B,"budgets_num":bud,"scale":S,
      "strict_scaled_margins":margins,"budget_surplus":[surplus.numerator,surplus.denominator],
      "binary_lower_mass":bsum,"binary_mass_bins":dict(sorted(bins.items())),"binary_fixed_length_upper_bound":n*Lmax,"moment_215_lower_num":num,"moment_437_lower_num":moment}

def main():
    root=Path(sys.argv[1]);d=Path(__file__).resolve().parent
    cert=json.loads((d/"exploratory_budget.json").read_text())
    inp=read_inputs(root,d)
    result=verify(root,d,cert,inp)
    # negative controls: raised alpha, transplanted budget to unused tenth component.
    from copy import deepcopy
    bad=deepcopy(cert);bad["alpha"][0]+=10000
    try:verify(root,d,bad,inp)
    except ValueError: pass
    else:raise AssertionError("unsupported exponent increase accepted")
    bad=deepcopy(cert);bad["budgets_num"]["71"]=100
    try:verify(root,d,bad,inp)
    except AssertionError: pass
    else:raise AssertionError("invalid component accepted")
    badleaves=inp[-1].copy();badleaves[1]=badleaves[0]
    try:validate_binary(badleaves)
    except ValueError:pass
    else:raise AssertionError("duplicate binary leaf accepted")
    result["negative_controls"]=3
    print(json.dumps(result,indent=2))
    (d/"nine_component_exact_results.json").write_text(json.dumps(result,indent=2)+"\n")
if __name__=="__main__":
    if not __debug__:raise RuntimeError("No -O")
    main()
