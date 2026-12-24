"""Find omitted Paley tournament chains with positive standalone 4b budget."""
from math import isqrt
from fractions import Fraction
from binary_bridge import log_bounds
import json
from pathlib import Path
USED={3,7,11,19,23,31,43,59,103}
a=Fraction(7580765968129,10**13)
c=2*a-1

def threshold(p):
    pl,ph=log_bounds(Fraction(p))
    for t in range(2,p):
        tl,th=log_bounds(Fraction(t))
        if tl>c*ph: return t
        assert th<c*pl
    raise AssertionError

def solve(p,t):
    qr={x*x%p for x in range(1,p)}
    out=[sum(1<<((x+r)%p) for r in qr) for x in range(p)]
    nodes=0
    def dfs(path, mask):
        nonlocal nodes
        nodes+=1
        need=t-len(path)
        if need==0:return path
        if mask.bit_count()<need:return None
        original=mask
        while mask:
            b=mask&-mask;mask^=b;x=b.bit_length()-1
            # IMPORTANT: cannot exclude earlier tested alternatives from child.
            # Candidate set is intersections of OUT-neighborhoods; ordering is not numeric.
            # Use ORIGINAL candidates (stored separately in each recursion).
            y=dfs(path+[x],original&out[x])
            if y:return y
        return None
    path=dfs([0,1],out[0]&out[1])
    if path:
        assert len(path)==t and all((y-x)%p in qr for i,x in enumerate(path) for y in path[i+1:])
    return path,nodes

def main():
    rows=[]
    for p in range(3,710,4):
        if p in USED or any(p%d==0 for d in range(2,isqrt(p)+1)):continue
        t=threshold(p); path,nodes=solve(p,t)
        row={"p":p,"threshold":t,"chain":path,"nodes":nodes}
        rows.append(row); print(json.dumps(row),flush=True)
    expected=[json.loads(line) for line in Path(__file__).with_suffix(".jsonl").read_text(encoding="utf-8").splitlines()]
    if rows != expected or len(rows) != 56 or sum(row["nodes"] for row in rows) != 25408758:
        raise ValueError("Omitted-prime replay differs from the reference")
    if any(row["chain"] is not None for row in rows):
        raise ValueError("A qualifying chain was found; revise the reported result")
if __name__=="__main__":main()
