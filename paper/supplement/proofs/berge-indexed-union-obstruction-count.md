# Exact count of failed insertions in a finite disjoint union

**Status:** individually Lean certified, worker-27. The theorem concerns
literal missing three-edges of a tagged union, including unions that are
not saturated. It extends the qualitative indexed-union criterion.

## Statements

Let I be finite, and let E_i be a simple three-uniform hypergraph on a
finite vertex set V_i. Form the tagged disjoint union U on the dependent
sum of the vertex sets. A vertex is deficient when there is no literal
five-edge Berge-star witness centered there. Let D_i be the set of
deficient vertices of E_i, and let d_i=|D_i|. Let F(U) be the set of
three-element subsets e of the vertex set such that e is not an edge of
U and inserting e into U does not create a Berge-K_{1,6}.

**Individual crossing criterion.** If U has no Berge-K_{1,6}, then for
any mixed vertex set e (at least two different tags), inserting e creates
a Berge-K_{1,6} if and only if some vertex of e has a five-witness in U.
The statement actually needs no cardinality or uniformity assumption on
e, and no component-saturation assumption.

**Exact obstruction count.** If every E_i is three-uniform
Berge-K_{1,6}-saturated, then

    |F(U)| = binom(sum_i d_i,3) - sum_i binom(d_i,3).

The natural-number subtraction is exact: the second term does not
exceed the first. This includes empty index sets and empty fibers.
The count can vanish, and the union need not be assumed saturated.

**Padding invariance.** For a subset S of I, if d_i=0 for every i not
in S, the union of the summands in S has exactly as many failed
insertions as U, under the same component-saturation hypotheses.
The vertex type of the smaller union actually removes all the omitted
vertices. In particular, adding saturated full-rank summands never
changes the number of failed insertions, even if the original union
already had an obstruction.

## Proof

For the crossing criterion, any old edge has all its vertices in one
fiber. Therefore a mixed set e is missing. If a six-witness exists after
insertion, it uses the new edge, since U is star-free. Its center is in
e; deleting the new edge and its distinct leaf leaves five distinct
old edges and leaves at that center. This yields a five-witness.

Conversely, take a vertex v in e with a five-witness. Since e is mixed,
there is a vertex u in e with a different tag from v. Every edge of the
five-witness contains v and lies in its fiber, so u is neither v nor
any of the five old leaves. Using e for the sixth edge and u for its
leaf extends the witness. All edges remain distinct because e is
missing. This proves both directions with literal witnesses.

If the components are saturated, U is star-free: any star would have
all its edges in the fiber of its center and would pull back to a
star of one component. Each missing monochromatic triple e pulls back
to a missing triple in its unique fiber. Inserting that triple creates
a star by saturation of that component, and mapping its edges and
vertices forward gives a star in U with e inserted. Thus failed
insertions must be mixed.

Let D be the deficient set of U. The existing exact rank-reflection
theorem gives D as the tagged disjoint union of the D_i, and hence
|D|=sum_i d_i. The crossing criterion implies that a mixed triple
is a failed insertion precisely when all three of its vertices lie
in D. Conversely every such triple is missing (its tags are mixed).

Define A=D.powersetCard(3), the actual set of three-element subsets of
D. For each i let B_i be the set of three-element subsets of the
tagged image of D_i. Each B_i is a subset of A. Moreover B_i and B_j
are disjoint for distinct i,j: a triple in both would have a vertex
(since its cardinality is three), and that vertex would have both
tags i and j. Every monochromatic triple in A belongs to one B_i:
choose a vertex of the triple, use its tag, and all three vertices
then have that tag and reflect to D_i. Therefore the literal identity
holds:

    F(U) = A \ (union_i B_i).

The powerset-cardinality theorem gives |A|=binom(sum_i d_i,3) and
|B_i|=binom(d_i,3). Pairwise disjointness gives
|union_i B_i|=sum_i binom(d_i,3); since this union is contained in A,
subtracting its cardinality counts precisely the elements of F(U).
This proves the formula without a multiplicity argument on ordered
triples or a computational enumeration.

For padding invariance apply the same formula to the family restricted
to S. Every omitted d_i is zero and binom(0,3)=0, so both finite sums
are unchanged. The conclusion is equality of cardinalities, not an
asserted equality between sets with different ambient vertex types.

## Formal correspondence and validation

In `formalizacion/CampaignII/BergeUnionObstructionCount.lean`, the
namespace `CampaignII.Berge.Padding` contains:

- `indexedUnion_insert_mixed_iff_full`: individual crossing criterion.
- `failedInsertions`: the literal finite family of missing triples
  whose insertion fails.
- `insideDeficientTriples_subset`, `insideDeficientTriples_card`,
  `insideDeficientTriples_disjoint`, `mem_insideDeficientTriples_union_iff`:
  cardinality and exact partition facts.
- `indexedUnion_insert_mono`: successful insertion within a saturated
  summand.
- `failedInsertions_indexedUnion`: exact identity of finite families.
- `failedInsertions_indexedUnion_card`: exact obstruction count.
- `failedInsertions_subunion_card_eq`: padding invariance.

The module imports the existing `BergeUnionLocal` and is compiled
individually with the pinned cache. No root import or old module was
changed. The successful command is:

```sh
timeout 75s taskset -c 4 env PATH=/home/penguin/Documentos/investigacion/.local/lean-4.19.0-linux/bin:$PATH lake env lean -j 1 -o .lake/build/lib/lean/CampaignII/BergeUnionObstructionCount.olean CampaignII/BergeUnionObstructionCount.lean
```

The first check exposed dependent equality elaboration issues and a
consumed hypothesis; the second check exposed a doc-comment placement
error. The third check exited zero, and all nine explicit axiom reports
contain only `propext`, `Classical.choice`, `Quot.sound`. The final
source contains no proof holes or unchecked computation. Logs, exit
codes, and source/olean hashes are in `formalizacion/verificacion/corte08/`
with the prefix `berge-union-obstruction-worker27`. An integrated build
and author-distinct review remain the coordinator's responsibility.

No claim is made that this formula counts failed insertions in arbitrary
non-saturated summands: their internal missing triples can also fail.
No claim of literature priority is made.
