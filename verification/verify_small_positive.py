"""Independent exact verifier of the 66 literal inputs and 285 positive rows.

Uses the elementary graph-link incidence-rank formula. Checks every missing
triple for these *given* positive witnesses, never enumerates candidate
hypergraphs for nonexistence. Requires only Python's standard library.
"""
from itertools import combinations
from pathlib import Path
import json
d=json.loads(Path(__file__).with_name('small-positive-complete.json').read_text())
seeds=d['seeds']; rows=d['rows']

def rank(n,pairs):
    parent=list(range(n)); sizes=[1]*n; counts=[0]*n
    def find(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]];x=parent[x]
        return x
    for a,b in pairs:
        u,v=find(a),find(b)
        if u!=v:
            parent[v]=u;sizes[u]+=sizes[v];counts[u]+=counts[v]
        counts[u]+=1
    return sum(min(sizes[x],counts[x]) for x in range(n) if parent[x]==x)

def check(name,n,triples):
    E=set(map(tuple,triples))
    assert len(E)==len(triples),(name,'duplicates')
    assert all(len(e)==3 and 0<=e[0]<e[1]<e[2]<n for e in E),(name,'triple')
    L=[[] for _ in range(n)]
    for a,b,c in E:
        L[a].append((b,c));L[b].append((a,c));L[c].append((a,b))
    R=[rank(n,l) for l in L]
    assert max(R,default=0)<=5,(name,'star')
    for a,b,c in combinations(range(n),3):
        if (a,b,c) not in E:
            assert any(R[v]==5 and rank(n,L[v]+[p])>=6 for v,p in [(a,(b,c)),(b,(a,c)),(c,(a,b))]),(name,'missing triple',(a,b,c))
    return sum(x<5 for x in R)

def allowed(n,m):
    D=10*n-3*m;r=n%6
    upper=[D==0 or D==21 or D>=27,D==10 or D>=19,D==20 or D>=26,D==27 or D>=33,D>=28,D==20 or D>=26][r]
    return D>=0 and 5*n<=3*m+12 and upper and (n,m) not in {(7,8),(7,9),(8,10),(9,11)}

assert len(seeds)==66
deficits={}
for name,s in seeds.items():
    assert len(s['edges'])==s['size']
    deficits[name]=check(name,s['order'],s['edges'])
    assert deficits[name]<=s['deficiency_bound'],(name,deficits[name],s['deficiency_bound'])
print('Verified all 66 literal inputs and their certified deficiency bounds.')
count=0
for n_str,rr in rows.items():
    n=int(n_str)
    got=set()
    for row in rr:
        m,k,recipe=row['m'],row['k'],row['recipe']
        assert m not in got
        got.add(m)
        E=[]; offset=0; bounds=[]
        for name in recipe:
            s=seeds[name];bounds.append(s['deficiency_bound'])
            E.extend(tuple(offset+x for x in e) for e in s['edges'])
            offset+=s['order']
        assert offset==n and len(E)==m,(n,m,'arithmetic')
        assert sum(b>0 for b in bounds)<=1 or sum(bounds)<=2,(n,m,'union bound')
        assert check((n,m),n,E)<=k,(n,m,'deficiency')
        count+=1
    want={m for m in range(10*n//3+1) if allowed(n,m)}
    assert got==want,(n,'formula mismatch',got-want,want-got)
    print(n,len(rr),'positive pairs verified')
assert set(map(int,rows))=={n for n in range(7,23) if n%6}
assert count==285
print('PASS: all 285 literal positive realizations exactly match the small-order formula.')
