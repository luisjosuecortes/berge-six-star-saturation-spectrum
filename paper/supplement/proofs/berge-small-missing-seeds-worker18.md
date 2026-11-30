# Corte10: small missing-size witnesses and four low-end obstructions

## Scope

This note treats the coordinator's remaining lower/middle sizes for orders
7 through 11. The search targets were exactly

    n=7:  8,9,10,11,13,14
    n=8: 10,11,13
    n=9: 11,13
    n=10:19
    n=11:18,24,25.

All pairs were absent from the coordinator's checked positive inventory at
the start of this task. In particular no target had residue 2 with total
degree defect 23, or residue 3 with total defect 24 or 30; those belong to
other workers. The higher candidate of total defect 25 in residue 4 was
also deliberately excluded. No historical witness or certificate was
regenerated or replayed.

The new search is a bounded positive search, not an exhaustive test of
all hypergraphs. The conventional arguments in section 2, rather than
any negative search outcome, establish the four low-end exclusions.

## 1. Positive witnesses

The new C++ source experimentos/corte10/berge-small-missing-worker18.cpp
uses the already inspected union-find link-rank update and an independent
exact incidence-bipartite matching verifier. The search uses seed 181130,
gain-first greedy completions, varied planted small cliques and linear
partial systems, and mutations of a small pool with preference for the
particular missing size. It takes 2,500 broad trials per order and at most
12,000 additional target trials at orders 7--9 or 6,000 at orders 10--11,
stopping the directed trials when a target is found. It emits only the
assigned new pairs, each with maximum degree at most nine. Every emitted
graph was checked by direct augmenting-path matching for old vertices and
every missing triple.

The search yielded eleven distinct new pairs:

| n | m | Total defect 10n-3m | Exact deficient vertices |
|---:|---:|---:|---:|
| 7 | 10 | 40 | 2 |
| 7 | 11 | 37 | 1 |
| 7 | 13 | 31 | 0 |
| 7 | 14 | 28 | 0 |
| 8 | 11 | 47 | 2 |
| 8 | 13 | 41 | 1 |
| 9 | 13 | 51 | 2 |
| 10 | 19 | 43 | 1 |
| 11 | 18 | 56 | 1 |
| 11 | 24 | 38 | 3 |
| 11 | 25 | 35 | 1 |

In particular the order-7 seeds of sizes 13 and 14 are full-rank pads.
The exact edge lists are recorded in the new search log, and the
new Python emitter reads only this log to form LeafCertificate data.
The emitter imports pure matching and cover construction routines
from the existing dense-residual emitter, not its main program.
It does not read earlier witness logs or perform their checks.

The trusted Lean checker is the already compiled
BergeDenseResidueCertificate. For each new code list it checks
three-uniformity, covers preventing a six-witness, actual five-witnesses
and leaf avoidance, and saturation of all blocked triples. A cover of
size at most four at each specified deficient vertex proves that no
five-witness exists there. A checked five-witness at every other
vertex proves full rank there. The additional incident-code count
bounds every degree by nine. Hence the theorem of type DenseResidueSeed
n m d provides literal saturation, exact size m, exact rank-deficient
count d, and degree at most nine. These new witnesses are genuinely
residual: no complete isolated six-block is present. The two full-rank
seeds may be appended to arbitrary saturated bases; other combinations
must respect the existing componentwise deficiency condition.

## 2. Conventional exclusions of the four unsuccessful low endpoints

The following elementary argument is separate from the search.
Throughout let E be a saturated simple three-uniform Berge-six-star-free
hypergraph, n its order, m its edge count. Let L be the set of vertices
of degree at most four, A=V\L, a=|L|, b=|A|. We call these two sets
low and active only in this section; the term "high" elsewhere in the
campaign can instead mean degree at least eight.

Every missing triple on L would leave every potential new center with
degree at most five after insertion. Since any new six-star must use
the new edge, this is impossible. Thus L spans the complete triple
system, and a<=4: if a>=5, each low vertex would already have at least
choose(a-1,2)>=6 incident edges. Counting degrees gives the established
lower inequality

    3m >= 5b + 3 choose(a,3).

Let p be the number of incidences of low vertices with edges not
contained in L, so that

    p = sum_{v in L} degree(v) - 3 choose(a,3)
      <= 3m - 5b - 3 choose(a,3).

Every mixed edge has at least one low vertex, hence the number of
such edges is at most p. Its active incidences number at most two per
low incidence. Thus the total number of active incidences outside
the entirely active triples is at most 2p. The entirely active
incidences number at most 3 choose(b,3), so

    5b <= 3 choose(b,3)+2p.                     (A)

Also at most 2p distinct active vertices can have a low shadow
neighbor, since each such active vertex contributes an incidence
to a mixed triple.

We use two elementary saturation facts:

(i) If a>=2 and b<=5, every active vertex has a low shadow neighbor.
Indeed otherwise it has at most b-1<=4 shadow neighbors and cannot
possess a five-witness. Choosing two distinct low vertices gives
a missing triple all of whose vertices lack a five-witness. Inserting
such a triple cannot create a six-star, since removing the unique
new edge from any new witness would produce an old five-witness
at its center. This is a contradiction.

(ii) If no mixed edge exists and b<=6, the active set is isolated
and must span every triple. Otherwise insertion of a missing
entirely active triple can create a star only at a center in that
set, which has at most five possible other vertices. This includes
the case b=6; for b<=5 it also contradicts the active degree
condition if the resulting complete system has degrees below five.

### (n,m)=(7,8)

The total degree sum is 24. The lower inequality forces a=3:
for a=0,1,2 the lower numbers are 35,30,25, and for a=4 the
lower number is 27. For a=3, b=4, we have p<=1.
But (A) gives 20<=3*4+2=14, a contradiction.

### (n,m)=(7,9)

The degree sum is 27, and the same lower inequality leaves
a=2,3,4 only.

If a=2, b=5 and p<=2. By (i) all five active vertices
need a low neighbor, but at most 2p<=4 can have one.

If a=4, b=3 and p<=0. Inequality (A) gives 15<=3,
a contradiction.

It remains a=3, b=4 and p<=4. Inequality (A) now reads

    20 <= 12+2p <=20.

Equality everywhere implies that every entirely active triple is
present, all four active vertices have degree exactly five,
and there are exactly four mixed triples each with one low
vertex and two active vertices. Indeed an edge with two low
vertices has one active incidence and two low incidences,
strictly less than twice its low incidence count, so equality
excludes it. Every active vertex has exactly three entirely
active incident edges and exactly two mixed incident edges.

Fix any active vertex v. Since no triple with two lows and
one active vertex is present, inserting one such triple at v
must use v as its center (the two lows have degree at most
five afterwards). Thus v has a five-witness before insertion.
Its three possible active neighbors and its two mixed edges
give at most five shadow neighbors, and the five-witness forces
it to have exactly two distinct low neighbors x,y. The triple
{v,x,y} is missing, yet adding it introduces no new neighbor
at v. Its link still has at most five vertices, so no six-star
can be centered there. Neither low center can have six
incident edges. This contradicts saturation.

Thus size 9 is also excluded at order 7.

### (n,m)=(8,10)

The degree sum is 30. The lower inequality leaves a=2 or a=3.
Indeed a=0,1 give lower bounds 40,35 and a=4 gives 32.
For a=2, b=6 and p<=0, so the active set is isolated and
complete by (ii), with twenty edges, contradicting m=10.
For a=3, b=5 and p<=2. Fact (i) requires all five active
vertices to have low shadow neighbors, contrary to the upper
bound 2p<=4.

### (n,m)=(9,11)

The degree sum is 33. The lower inequality forces a=3:
a=0,1,2 give 45,40,35 and a=4 gives 37. Then b=6 and
p<=33-30-3=0. The active set is an isolated complete
six-vertex system by (ii), with twenty edges. Contradiction.

These arguments use only elementary finite incidence counts,
the low-vertex clique property, and literal insertion necessity
already proved elsewhere in the campaign. They prove actual
exclusions for all four pairs. They are **conventional** at
this stage; this note makes no claim of a new Lean negative
theorem for them. In particular the search's failure to find
the four targets is not itself used in any proof.

## 3. Records and verification

New sources and logs:

- experimentos/corte10/berge-small-missing-worker18.cpp
- experimentos/corte10/berge-small-missing-worker18.log and .exit
- experimentos/corte10/berge-small-missing-worker18-emit.py
- experimentos/corte10/berge-small-missing-worker18-emit.log and .exit
- formalizacion/CampaignII/BergeSmallMissing7.lean through
  BergeSmallMissing11.lean.

All generated positive certificates use the existing
DenseResidueSeed theorem, without native_decide or additional
axioms. The final inventory and log statuses are recorded below
after the new checks complete. No root changes or historical
rebuilds were made.


## 4. Larger-order closures without duplicate witness searches

The read-only deficiency-compatible composition calculation made
(13,30), (14,22), and (14,26) available from the new order-seven
seeds. Explicitly these are, respectively:

    (7,10,d=2) plus a complete six-block;
    (7,10,d=2) plus the full-rank minimum order-seven pad (7,12);
    (7,14,d=0) plus the full-rank minimum order-seven pad (7,12).

For the other order-13 missing sizes, inspection of already
compiled historical certificates smallCert12_23, smallCert12_25,
and smallCert12_27 showed nonempty five-witness lists at all
vertices outside {8}, the empty set, and {3}, respectively.
The new theorem arbitrary_rank_of_leaf_checked in
BergeSmallMissingComposition uses the existing Checked proof
directly. It extracts a rank-deficiency upper bound without
replaying any old saturation or witness validation. Its only
new numeric checks concern cardinality, exceptional-set size,
and nonemptiness of witness lists. Therefore the three old
seeds have certified upper bounds 1,0,1 on deficient vertices.
Appending a single isolated vertex is permitted by the
existing deficiency-aware composition theorem (total upper
bound <=2). This yields (13,23), (13,25), and (13,27).
All six composition conclusions are Lean-certified, not just
arithmetic candidates.

The final two assigned positive gaps, (15,22) and (16,23),
were filled by a separate bounded search with seed 181131
and at most 10,000 trials at each active order. The algorithm
starts with the earlier F gadget at active order 12 or the
G gadget at active order 13, alternates rank-gain-first
completions and targeted mutations, and seeks a full-rank
saturated active system of size 21 or 22 respectively.
Once found, an isolated complete triple is appended.
Since the active component is full rank, every mixed missing
triple has a full-rank center and a new leaf outside its
component. All missing triples inside either component are
already saturating or present. The exact deficiency count
is three, consisting of the vertices of the isolated triple.
Independent direct matching checks verified both entire
new graphs; their exact edge lists are saved in
experimentos/corte10/berge-small-bottom-extensions-worker18.log.

The new emitter checked only these new graphs, and the
modules BergeSmallMissingBottom15 and BergeSmallMissingBottom16
certify DenseResidueSeed 15 22 3 and DenseResidueSeed 16 23 3.

## 5. Final verified inventory

All thirteen direct seed theorems and the six composition
conclusions passed Lean. In particular the initially assigned
23 pairs now have nineteen certified positive realizations
and four conventional negative results.

| Order | Direct certified sizes (rank-deficiency count) | Composed certified sizes |
|---:|---|---|
| 7 | 10(2), 11(1), 13(0), 14(0) | |
| 8 | 11(2), 13(1) | |
| 9 | 13(2) | |
| 10 | 19(1) | |
| 11 | 18(1), 24(3), 25(1) | |
| 13 | | 23, 25, 27, 30 |
| 14 | | 22, 26 |
| 15 | 22(3) | |
| 16 | 23(3) | |

The four exclusions (7,8),(7,9),(8,10),(9,11) remain
conventional, pending a separate formalization. No conclusion
about other workers' high-defect or upper-band targets is
made here. The coordinator assigned (16,25) separately to
worker 19; it was not searched in this task.

Eight new source modules were compiled individually using
the pinned Lean 4.19.0 environment, CPU 0, -j1 and timeout
75 seconds. All eight final exit codes are zero. The thirteen
direct and ten composition/adapter axiom reports are exactly
the standard foundational axioms. The first five successful
log stems are berge-small-missing-worker18-n7 through n11;
the remaining three use the module names
BergeSmallMissingComposition, BergeSmallMissingBottom15,
BergeSmallMissingBottom16. The SHA-256 manifest of the new
sources, compiled artifacts, logs and experiment records
is formalizacion/verificacion/corte10/berge-small-missing-worker18.sha256.
No root import, historical certificate, or Mathlib cache
was edited or rebuilt.
