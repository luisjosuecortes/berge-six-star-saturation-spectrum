"""Deterministic finite verifier for the accompanying positive certificates.

Only the Python standard library and the two frozen JSON files are used.
No search for a new hypergraph and no negative spectrum enumeration.
"""
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = json.loads((HERE / "seeds.json").read_text())["seeds"]
ROWS = json.loads((HERE / "composed-rows.json").read_text())
assert len({s["name"] for s in DATA}) == len(DATA)
SEEDS = {s["name"]: s for s in DATA}

def rank(n, pairs):
    parent = list(range(n))
    sizes = [1] * n
    counts = [0] * n
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for a, b in pairs:
        u, v = find(a), find(b)
        if u != v:
            parent[v] = u
            sizes[u] += sizes[v]
            counts[u] += counts[v]
        counts[u] += 1
    return sum(min(sizes[i], counts[i]) for i in range(n) if parent[i] == i)

def verify(name, n, triples):
    edges = set(map(tuple, triples))
    assert len(edges) == len(triples), (name, "duplicate triple")
    assert all(len(e) == 3 and 0 <= e[0] < e[1] < e[2] < n for e in edges), (name, "invalid triple")
    links = [[] for _ in range(n)]
    for a,b,c in edges:
        links[a].append((b,c))
        links[b].append((a,c))
        links[c].append((a,b))
    ranks = [rank(n, l) for l in links]
    assert all(r <= 5 for r in ranks), (name, "Berge star")
    for a,b,c in combinations(range(n), 3):
        if (a,b,c) not in edges:
            assert any(ranks[v] == 5 and rank(n, links[v]+[pair]) >= 6
                       for v,pair in [(a,(b,c)),(b,(a,c)),(c,(a,b))]), (name, "unblocked missing triple", (a,b,c))
    return sum(r < 5 for r in ranks)

def union(name, names, expected_n, expected_m):
    orders, edges, deficiencies = 0, [], []
    for k in names:
        s = SEEDS[k]
        edges.extend(tuple(orders+i for i in e) for e in s["edges"])
        orders += s["order"]
        deficiencies.append(DEF[k])
    assert orders == expected_n and len(edges) == expected_m, (name, "wrong parameters")
    assert sum(d > 0 for d in deficiencies) <= 1 or sum(deficiencies) <= 2, (name, "invalid union")
    assert verify(name, orders, edges) == sum(deficiencies)
    return orders, len(edges)

DEF = {}
for s in DATA:
    name = s["name"]
    assert s["size"] == len(s["edges"])
    DEF[name] = verify(name, s["order"], s["edges"])
    if name.startswith(("Min", "bottomCert")) or name in ("active15", "active21", "sparseTwelve", "completeSix"):
        assert DEF[name] == 0, (name, "expected full rank")
    if "exceptions" in s:
        assert DEF[name] <= len(s["exceptions"])
print("Verified", len(DATA), "named literal seed entries (including aliases).")

for b in range(10):
    s = 3 if b <= 3 else 4
    for p in (s,s+1):
        k = f"bottomCert{b}_{p}" if b else f"active{6*p-3}"
        union(f"bottom({p},{b})", [k,"completeThree"], 6*p, 10*p-4+b)
print("Verified all 20 bottom-seed obligations.")

upper = {d:[f"upperCert{d}"] for d in (10,13,14,15,16,17,18,19,25,30)}
upper.update({d:[f"oldDeficit{d}"] for d in (7,9,11,12)})
for d,a,b in [(20,9,11),(21,9,12),(22,11,11),(23,11,12),(24,12,12),(26,9,17),(27,12,15),(28,11,17),(29,12,17)]:
    upper[d] = upper[a]+upper[b]
upper[0] = []
assert set(upper) == {0,7,*range(9,31)}
for d, parts in upper.items():
    n = sum(SEEDS[k]["order"] for k in parts)
    assert n <= 30 and n % 6 == 0
    union(f"upper({d})", parts+["completeSix"]*((30-n)//6), 30, 100-d)
print("Verified all 24 upper-seed obligations on 30 vertices.")

small12 = {s["size"] for s in DATA if s["name"].startswith("smallCert12_")}
small12 |= {SEEDS[k]["size"] for k in ("sparseTwelve","oldDeficit7","oldDeficit9","oldDeficit11","oldDeficit12")}
union("complete twelve", ["completeSix","completeSix"], 12,40)
small12.add(40)
assert set(range(16,32)) | {33,40} <= small12
assert {s["size"] for s in DATA if s["name"].startswith("smallCert18_")} >= set(range(30,36))
print("Verified small-order positive witness lists.")

rows = ROWS["rows"]
assert len(rows) == 92
covered = {r:set() for r in range(1,6)}
for r in rows:
    n,m,d,res = r["n"],r["m"],r["D"],r["residue"]
    assert n <= 23 and 1 <= res <= 5 and n % 6 == res and 10*n-3*m == d and 0 <= d <= 77
    assert d not in covered[res], (res,d)
    union(f"residue {res}, defect {d}", r["recipe"], n, m)
    covered[res].add(d)
for res, ds in covered.items():
    universe = {d for d in range(78) if d % 3 == res % 3}
    missing = set(ROWS["U"][str(res)])
    assert ds.isdisjoint(missing)
    assert ds | missing == universe, (res, "coverage mismatch", universe-(ds|missing))
print("Verified all 89 composed rows and 3 additional rows; exact residue arithmetic coverage.")
print("PASS: finite positive obligations only; no negative enumeration or Lean rebuild.")
