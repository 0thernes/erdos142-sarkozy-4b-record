if not __debug__: raise RuntimeError('Run without Python optimization')
"""Independent depth-six longest-path DP using prefix max transforms."""
from pathlib import Path
from itertools import product
import hashlib,json,sys,time
ROOT=Path(sys.argv[1])
data=(ROOT/"q215_kikuchi_d6.json").read_bytes()
assert hashlib.sha256(data).hexdigest()=="51a59b80579860c8f32cbb1dbbcd029a4c7cf5e18c80e4bf2dda7c57048f908b"
raw=json.loads(data)
letters=[tuple(x) for x in raw["kernel_17_topo"]]
W,R=raw["W3_int"],raw["R_int"]
P=17; Q=5
qr5={x*x%5 for x in range(1,5)}
qr43={x*x%43 for x in range(1,43)}
assert len(letters)==len(set(letters))==P and all(0<=x<5 and 0<=y<43 for x,y in letters)
assert all(len(m)==P and all(len(n)==P and all(type(v)==int and v>0 for v in n) for n in m) for m in W+R)
assert len(W)==len(R)==P
def first_ok(x,y,prime,qr):
    for a,b in zip(x,y):
        if a!=b:return (b-a)%prime in qr
    return True
def edge(u,v):
    return u!=v and first_ok([letters[x][0] for x in u],[letters[x][0] for x in v],5,qr5) and first_ok([letters[x][1] for x in u],[letters[x][1] for x in v],43,qr43)
def verify_kernel(arr):
    for i,(a,b) in enumerate(arr):
        for j,(c,d) in enumerate(arr):
            if i==j:continue
            ok=((c-a)%5 in qr5 or a==c) and ((d-b)%43 in qr43 or b==d)
            if ok and (i>=j or b==d): raise ValueError("non-topological or same-43 edge")
verify_kernel(letters)
# This transform uses the unique first differing base-five digit.
# Each target has same-child recursive contribution and two entire
# neighboring child maxima; there are no 5^d x 5^d acceptance tables.
def transform(v):
    if len(v)==1:return v[:]
    s=len(v)//5
    children=[v[i*s:(i+1)*s] for i in range(5)]
    peaks=[max(x) for x in children]
    out=[]
    for j,c in enumerate(children):
        outer=max(peaks[(j-1)%5],peaks[(j+1)%5])
        out.extend(max(x,outer) for x in transform(c))
    return out

def solve(depth,rev=False,retain=False):
    # Reverse direction means reflect the p=43 difference.
    order=list(range(P))[::(-1 if rev else 1)]
    sign=-1 if rev else 1
    all_preds={y:[] for y in order}
    fiber_preds={y:[] for y in order}
    pos={a:i for i,a in enumerate(order)}
    for y in order:
        c,d=letters[y]
        for x in order:
            a,b=letters[x]
            if x==y: continue
            if (sign*(d-b))%43 not in qr43:continue
            if a!=c and (c-a)%5 not in qr5:continue
            assert pos[x]<pos[y]
            (fiber_preds if a==c else all_preds)[y].append(x)
    needs={x for z in fiber_preds.values() for x in z}
    ends={} if retain else None
    calls=[0]*(depth+1)
    # carry contains exact potential contribution from ancestor blocks, one
    # integer per projected base-five suffix (no approximation).
    def visit(path,carry,weight,room):
        calls[room]+=1
        if room==0:
            ans=carry[0]+weight
            if ends is not None:ends[path]=ans
            return [ans]
        s=5**(room-1)
        profiles=[None]*P; maxima=[0]*P; projection=[0]*(s*5)
        for y in order:
            a=letters[y][0]
            whole=max((maxima[x] for x in all_preds[y]),default=0)
            costs=carry[a*s:(a+1)*s]
            if whole:costs=[max(whole,v) for v in costs]
            for x in fiber_preds[y]:
                costs=[max(u,v) for u,v in zip(costs,profiles[x])]
            q=path+(y,)
            if len(q)<3: ww=1
            elif len(q)==3: ww=W[q[0]][q[1]][q[2]]
            else: ww=weight*R[q[-3]][q[-2]][q[-1]]
            # Small depth weights are deterministic prefixes of W3.
            if room==1 and len(q)<3: ww=W[q[0]][q[1] if len(q)>1 else 0][0]
            ret=visit(q,costs,ww,room-1)
            maxima[y]=max(ret)
            for j,w in enumerate(ret):
                k=a*s+j
                if w>projection[k]:projection[k]=w
            if y in needs:profiles[y]=transform(ret)
        return projection
    proj=visit((),[0]*(5**depth),1,depth)
    assert calls[0]==P**depth
    return max(proj),calls,ends

def weight(u):
    a,b,c=(u+(0,0))[:3]
    w=W[a][b][c]
    for i in range(3,len(u)):w*=R[u[i-2]][u[i-1]][u[i]]
    return w

def brute(d,rev):
    order=list(product(range(P),repeat=d))[::(-1 if rev else 1)]
    endpoints={}
    for v in order:
        preds=(x for x in endpoints if (edge(v,x) if rev else edge(x,v)))
        endpoints[v]=weight(v)+max((endpoints[x] for x in preds),default=0)
    return endpoints

def test_transform():
    from random import Random
    rng=Random(20261224)
    checks=0
    for d in range(1,5):
        words=list(product(range(5),repeat=d))
        for _ in range(4):
            values=[rng.randrange(10**10) for x in words]
            got=transform(values)
            exp=[max(values[i] for i,x in enumerate(words) if first_ok(x,y,5,qr5)) for y in words]
            assert got==exp
            checks+=len(got)
    return checks
def main():
    checks=test_transform()
    # Tamper kernel order must fail; choose any actual edge.
    u,v=next((i,j) for i in range(P) for j in range(i+1,P) if edge((i,),(j,)))
    bad=letters[:];bad[u],bad[v]=bad[v],bad[u]
    try:verify_kernel(bad)
    except ValueError:pass
    else:raise AssertionError("bad topology accepted")
    direct=0
    for d in (1,2,3):
        for rev in (False,True):
            m,c,e=solve(d,rev,True)
            b=brute(d,rev)
            assert e==b and m==max(b.values())
            direct+=len(b)
            print("small",d,rev,len(b),flush=True)
    result={"source_sha256":hashlib.sha256(data).hexdigest(),"direct_endpoint_comparisons":direct,"transform_comparisons":checks,"negative_controls":1}
    for rev in (False,True):
        start=time.perf_counter();L,counts,_=solve(6,rev)
        print("full",rev,L,counts,"seconds",round(time.perf_counter()-start,2),flush=True)
        result["backward" if rev else "forward"]={"span":L,"node_visits":counts}
    assert result["forward"]["span"]==result["backward"]["span"]==1000000014629546798274553148179668593860329669955
    Path(__file__).with_name("sweep215_results.json").write_text(json.dumps(result,indent=2)+"\n")
if __name__=="__main__":
    if not __debug__:raise RuntimeError("Do not run with -O")
    main()
