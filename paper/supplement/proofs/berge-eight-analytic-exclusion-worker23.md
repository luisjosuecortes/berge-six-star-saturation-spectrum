# Analytic cap-eight obstruction on eight vertices

Worker 23, Corte 10. Let E be a saturated simple three-uniform
Berge-K_{1,6}-free hypergraph on eight vertices, with degree d(x)<=8
at every vertex. The theorem proved here is that |E|<=18 (equivalently,
|E|>=19 is impossible). The proof is independent of the local
finite-root enumeration and SAT/RUP certificates. All arguments are
on literal vertex and edge finsets.

## Independent review and coordination

The existing successful log
formalizacion/verificacion/corte10/berge-nine-analytic-high-worker22.log
has exit 0, and reports the standard three axioms for
NineAnalytic.regional_degree_sum, exterior_degree_budget,
degree_nine_sum_bound and degree_nine_impossible. The actual .olean
was present. The final theorem assumes order nine, at least twenty
edges, saturation and degree cap nine, and concludes every degree
is at most eight.

I reviewed its source. The regional count is of actual incidences,
and the exterior of a six-set has three vertices. Every crossing
triple has at most two exterior incidences. Around a degree-nine
center, a weak neighbor pays degree + 2 crossingCount <= 9 using
codegree at least three. A strong wide neighbor must be a port
(the codegree-four narrowness theorem excludes the other case);
its four-vertex link core is internal, so only its exceptional pair
can contribute a crossing edge, and its degree is at most seven.
A crossing edge not meeting a charged neighbor cannot meet a locked
core vertex. At a remaining narrow port, its four forced core
neighbors and the two other vertices of that crossing edge would
give six distinct shadow neighbors, a contradiction. The disjoint
regional degree sums therefore yield 9 + 5*9 + 3 = 57, incompatible
with at least twenty triples. No material gap was found in this
argument or its literal source correspondence.

The connector refused direct worker-to-worker communication
("Workers may only message the prime agent"). Coordination was
therefore performed through the prime, who confirmed the nine-vertex
branches were already closed and assigned the complementary
eight-vertex cap-eight branch. No nine-vertex proof was duplicated
or rebuilt.

## 1. Weighted cut and degree cost

Write s(x)=|N(x)| for the shadow degree, c(x)=8-d(x), and
C=sum_x c(x). Suppose m=|E|>=19. The exact degree sum gives
C=64-3m<=7. There is a vertex v of degree eight, since otherwise
the total degree is at most 8*7=56, whereas 3m>=57.

For such v, N=N(v) has five vertices by the high-degree shadow
lemma. Let R=V minus ({v} union N), so |R|=2. A neighbor x of v
has v, at least codeg(v,x) distinct neighbors in N, and all its
neighbors in R. Summing and using the codegree sum gives

    5 + 16 + cut(N,R) <= sum_N s(x).

Every vertex in R has no adjacency to v and has at most one
neighbor in R; hence sum_R s(x)<=2+cut(R,N). Symmetry makes the
two cuts equal. Thus

    19 + sum_R s(x) <= sum_N s(x).                 (1)

Let L be the set of vertices of degree at most seven, W the
set with s(x)>=6, and J the set of vertices of degree at most five.
The low-cost inequality |L|+2|J|<=C is immediate. More generally,
for any T subset L,

    |L|-|T|+sum_{x in T} c(x) <= C.                (2)

Each wide vertex belongs to L and entails |L|>=3, by the established
two-low-neighbor lemma. The shadow pair bound d(x)<=choose(s(x),2)
implies s(x)>=4 if d(x)>=5 and s(x)>=5 if d(x)>=7.

## 2. No strong wide vertex

Assume every wide vertex has degree at most five. If W is empty,
(1) yields sum_R s<=6. Write R={a,b}. The pair bound and cap eight
give d(a)+d(b)<=8: if either shadow is at most one, its degree is
zero; if one shadow is two, the other is at most four, giving
at most 1+6=7; otherwise both shadows are three, giving at most
3+3=6. This contradicts d(a)+d(b)>=16-C>=9.

If W is nonempty, then |L|>=3 and W subset J imply |W|<=2.
For w in W, write h(w) for the number of its high (degree-eight)
neighbors. Since codegree with a high neighbor is at least two,
the weighted codegree budget gives s(w)+h(w)<=2d(w). Also
s(w)+1<=h(w)+|L|, by counting the other low neighbors. Hence

    2s(w)+1 <= 2d(w)+|L|.                          (3)

By (2) with T={w}, |L|-1+(8-d(w))<=7, so |L|<=d(w).
Equation (3) with s(w)>=6 gives 13<=3d(w), so d(w)=5.

If W={w}, every vertex has degree at least five. Indeed, a different
vertex x of degree at most four would be low, and (2) for {w,x}
would give C>=1+3+4=8. If s(w)=6, then sum_N s<=26, while
sum_R s>=8, contradicting (1). If s(w)=7, (3) gives |L|>=5.
Equation (2) for {w,x} now rules out every other vertex of degree
at most six, since C>=3+3+2=8. All shadow degrees are at least five;
sum_N s<=27 and sum_R s>=10, again contradicting (1).

If |W|=2, the low-cost budget gives |L|=3 and the two wide vertices
have degree five. Equation (3) implies each has shadow degree six.
Every other vertex has degree at least seven, since otherwise the
two wide vertices and that other vertex alone would consume at
least 3+3+2=8 cost units. Thus all shadow degrees are at least five,
sum_N s<=27, and sum_R s>=10, again impossible.

This proves the complete weak-only case, including the case W empty.

## 3. Strong wide four-core: exact local charges

It remains to suppose a wide vertex w has d(w)>=6. The certified
wide_link_six_seven theorem supplies a four-vertex core S and a
disjoint two-vertex exceptional pair p. Its link is L0 union {p},
with L0 subset choose(S,2) and |L0|=d(w)-1, at least five.
In particular d(w) is six or seven. Put Q=V minus ({w} union S);
Q has three vertices.

For x in S, let a(x)=codeg(w,x) and let b(x) count edges
containing x, containing exactly one vertex of S, and omitting w.
Such an edge has its other two vertices in Q. Every edge
containing both w and x has its remaining vertex in S.
The complete pair family on S has three pairs through x, and L0
misses at most one pair overall. Thus

    2 <= a(x) <= 3.

Moreover x sees w and at least a(x) distinct other S vertices.
The sum of the core codegrees is 2d(w)-2>=10, because the two
members of p each have codegree one to w.

If x is narrow, at most 4-a(x)<=2 of its shadow neighbors lie
in Q. Hence b(x)<=1, and b(x)=0 when a(x)=3.

If x is weak, d(x)<=5, the b(x) edges and the a(x) edges are
disjoint families at x, so b(x)+a(x)<=d(x).

If x is strong wide, its own link has a four-vertex core S'
and a disjoint exceptional pair. Since a(x)>=2, w cannot be in
its exceptional pair; w belongs to S'. The common edges through
w and x give at least a(x) distinct other members of S' in S.
Thus S' has at most one vertex in Q. A pair of Q cannot belong
to the core link on S', and any b(x) edge must therefore use the
single exceptional pair. Consequently b(x)<=1. As x is wide,
d(x)<=7.

In all cases,

    d(x)+b(x)+a(x)<=11.                           (4)

For a narrow x this follows from d(x)<=8, b(x)<=1 and the
a(x)=3 zero-edge case. For a weak x the left side is at most
2d(x)<=10. For a strong wide x it is at most 7+1+3.

If no actual edge is contained in S, a narrow x with b(x)>0
has exactly two shadow neighbors U in S and exactly two T in Q:
there are at least a(x)>=2 internal neighbors and at least two
exterior neighbors, besides w, but at most five in all.
It follows also that a(x)=2. Every incident edge omitting w
corresponds to a pair on U union T which is not contained in U.
There are choose(4,2)-choose(2,2)=5 such pairs, so d(x)<=2+5=7.
Therefore under the absence of S-internal triples all three cases
satisfy the sharper inequality

    d(x)+b(x)<=8.                                 (5)

## 4. Regional incidence count and final contradiction

Let e(S) count the actual triples contained in S. By literal
incidence double counting, sum_S d(x)=sum_{e in E}|e intersect S|.
Likewise sum_S b(x) counts once each edge omitting w with
exactly one S-vertex. For every triple we may charge two units,
and one extra if it is entirely in S, as follows.

* An edge through w either uses a core pair, contributing two S
  incidences, or is the unique possible exceptional triple {w} union p.
* An edge not through w is either wholly in Q, or has one, two or
  three S vertices. In the one-vertex case its additional b-charge
  gives two. The two-vertex case gives two incidences and the
  three-vertex case gives three.

There is at most one triple in Q (|Q|=3) and at most one exceptional
triple. Therefore the exact inequality is

    2m+e(S) <= 4+sum_{x in S}(d(x)+b(x)).           (6)

Summing (4) over the four core vertices and subtracting the
core codegree sum of at least ten gives sum_S(d+b)<=34.
Since m>=19, (6) forces e(S)=0. Apply (5) to every core vertex
to obtain sum_S(d+b)<=32. Now (6) gives 38<=2m<=36,
a contradiction. This closes the strong wide case and hence
the complete cap-eight exclusion.

## 5. Formal correspondence and verification

The new namespace is CampaignII.Berge.EightAnalytic. The final
theorem is

    maxeight_impossible (E : Hypergraph V)
      (hs : BergeSixStarSaturated E)
      (hn : Fintype.card V = 8) (hm : 19 <= E.card)
      (hmax : forall x, degree E x <= 8) : False

where V has DecidableEq and Fintype instances.

| Module | Main mathematical content | Successful session |
|---|---|---:|
| BergeEightAnalyticCut | eight_cut, eight_cost_budget, low_marked_budget, two_small_shadows, weak_wide_low_charge | 49470 |
| BergeEightAnalyticWeak | weak_only_impossible | 92429 |
| BergeEightAnalyticCore | core_codegree_bounds, core_internal_shadow, narrow_singleCore_bound | 31745 |
| BergeEightAnalyticCoreCharge | strong_singleCore_bound, narrow_singleCore_no_inside | 38346 |
| BergeEightAnalyticComplete | singleCore_sum, regional_core_budget, strong_core_impossible, maxeight_impossible | 59992 |

All five individual checks used pinned Lean 4.19.0, cached imports,
taskset -c 6, -j1, timeout 75s, sequentially (one compile at a time).
All final exit files contain zero. All printed axiom reports are
exactly [propext, Classical.choice, Quot.sound]. There are harmless
unused-section-variable linter warnings. Earlier elaboration errors
were corrected; the initial failed checks are retained as failed logs.
No historical rebuild, solver replay, hypergraph enumeration, root
import change or paper edit was performed. No sorry, admit or
native_decide is used in the final sources.

The result eliminates the two cap-eight canonical roots at order
eight for literal saturated systems. It is not a claim that these
same roots admit a standalone kernel UNSAT certificate for arbitrary
non-saturated star-free models, since the analytic proof assumes
saturation. Integration with the independent cap-nine exclusion
belongs to the prime.
