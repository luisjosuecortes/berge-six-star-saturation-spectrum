# Local tests for saturation of finite disjoint unions

**Status:** both literal hypergraph characterizations are verified in
`CampaignII/BergeUnionLocal.lean` using Lean 4.19.0. This note extends
`berge-indexed-union-saturation.md`. Author: worker-20. Independent
review has been requested from worker-21 through the coordinator.

## Statements

Let I be any finite index set, with finite vertex sets V_i and
arbitrary simple hypergraphs E_i on V_i. For S contained in I, define
U_S to be the tagged disjoint union of the E_i with i in S. Its
ambient vertex set consists exactly of the pairs (i,v) with i in S
and v in V_i. In particular, deleting a component deletes its vertices
as well as its edges; deleting all components leaves an empty vertex
set. Write U=U_I and d_i for the number of actual vertices of E_i
without a five-witness.

**Local characterization.** U is three-uniform Berge-K_{1,6}-saturated
if and only if U_S is saturated for every S contained in I with
|S|≤3. This includes S empty, S a singleton and the empty index family.

**Equivalent pairwise characterization.** U is saturated if and only if
each of the following holds:

1. Every component E_i is saturated.
2. Every two-component subunion U_{i,j}, for i≠j, is saturated.
3. There do not exist three distinct indices with d_i,d_j,d_k all positive.

The pairwise condition cannot in general replace the last condition.
Three singleton vertex sets with empty hypergraphs are saturated
individually and in every two-component subunion because they have
fewer than three vertices. The full union has three vertices and no
edges, and inserting its missing triple gives one edge, not a
Berge six-star. This conventional example shows that the locality
bound three is sharp in general; it is not separately a Lean
counterexample declaration in this module.

## Proof of the local characterization

The indexed-union theorem already proves the following for a literal
subunion, by applying it to the restricted family indexed by S:

    U_S is saturated iff all E_i, i in S, are saturated, and
       (at most one d_i for i in S is positive
        or sum_{i in S} d_i <= 2).

It also proves d(U_S)=sum_{i in S} d_i, with exact actual deficiency
counts. In Lean, the index type for U_S is the subtype of indices in
the finite set S, and `Finset.sum_coe_sort` identifies the sum over
that subtype with the finite-set sum.

If U is saturated, this criterion holds for I. It persists after
restricting to any S: the individual saturation conditions persist,
the number of positive deficiency counts cannot increase, and the
sum cannot increase because all counts are nonnegative. This proves
necessity, and more generally proves that removing entire summands
from any saturated subunion preserves saturation.

Conversely, assume that every U_S with |S|≤3 is saturated. Taking
singletons shows that every component is saturated. It suffices by
the exact mixed-triple theorem in `BergeUnionIndexed.lean` to show
that every triple of vertices of U with at least two different tags
contains a full-rank vertex. Suppose not. Let e be a literal set of
three distinct vertices, all deficient, with at least two different
tags. Define S to be the set of tags of e, so |S|≤|e|=3.

Relabel each vertex (i,v) of e by the pair ((i,h_i),v), where
h_i is the proof that i belongs to S. This is an injection on the
three vertices: forgetting h_i recovers the original vertex. Thus
the image t is a literal triple of vertices in U_S with three
distinct elements, and its tags remain mixed because equality of
restricted tags would imply equality of original tags. By exact
center-rank reflection in the indexed-union theorem, a vertex
has a five-witness in U if and only if it has one in its component
E_i; the same holds in U_S. Consequently all vertices of t are
deficient in U_S.

This contradicts the saturation of U_S: a mixed triple is missing
because no old edge has two different tags, and a successful
insertion into a star-free system requires a full-rank center
among the three vertices. The exact mixed-triple criterion in
the restricted family supplies that center, contradicting deficiency.
Hence every mixed triple of U contains a full-rank vertex. Together
with component saturation this proves that U is saturated.

The empty-family case is covered without a nonemptiness assumption:
the component conditions are vacuous, the empty sum is zero, and
there are no triples of vertices on an empty dependent sum.

## Proof of the pairwise characterization

By restricting the exact criterion to the two distinct indices i,j,
we get

    U_{i,j} is saturated iff E_i and E_j are saturated, and
       (d_i=0 or d_j=0 or d_i+d_j<=2).

If U is saturated then the components and two-component subunions
are saturated by heredity. The global count criterion also excludes
three distinct positive d_i: under the first alternative there is
at most one positive count, and under the second, three positive
natural numbers would force the total sum to be at least three.

Now suppose all three conditions of the pairwise characterization
hold. If at most one d_i is positive, the global count criterion is
immediately satisfied. Otherwise choose two distinct indices i,j
with d_i,d_j positive. Their saturated subunion gives d_i+d_j≤2.
By the third condition every other d_k is zero. Therefore the sum
of all counts is d_i+d_j≤2. The global count criterion proves
saturation of U. This argument also handles families with fewer
than two components, for which the first alternative applies.

## Formal statements and scope

The module defines the actual hypergraph

```lean
def indexedSubunion (E : ∀ i, Hypergraph (V i)) (s : Finset I) :
    Hypergraph (Σ i : ↥s, V i.val) :=
  indexedUnion (fun i : ↥s => E i.val)
```

and proves, among other declarations,

```lean
theorem indexedUnion_saturated_iff_subunions_card_le_three
    (E : ∀ i, Hypergraph (V i)) :
    BergeSixStarSaturated (indexedUnion E) ↔
      ∀ s : Finset I, s.card ≤ 3 →
        BergeSixStarSaturated (indexedSubunion E s)

theorem indexedUnion_saturated_iff_pairs_no_three_positive
    (E : ∀ i, Hypergraph (V i)) :
    BergeSixStarSaturated (indexedUnion E) ↔
      (∀ i, BergeSixStarSaturated (E i)) ∧
      (∀ i j, i ≠ j →
        BergeSixStarSaturated (indexedSubunion E {i, j})) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        deficientCount (E i) = 0 ∨
        deficientCount (E j) = 0 ∨ deficientCount (E k) = 0)
```

These final statements assume Fintype and DecidableEq instances on I
and the finite vertex fibers. The subunion-only statements do not
require that the ambient index type itself be finite. The proof of
the first theorem explicitly uses `mixed_deficient_triple_localizes`,
which constructs a literal mixed deficient triple in a literal
subunion; this is not solely an arithmetic equivalence about lists
of counts. The proof preserves distinctness using
`Finset.attach.map` along a vertex embedding, and preserves actual
deficiency by the existing center-rank iff.

The empty-subunion and singleton-subunion theorems are separate
declarations. The hereditary theorem concerns removal of whole
summands, not arbitrary vertex deletion inside a component or
arbitrary edge deletion. There is no claimed classification of
connected components, or priority claim.

## Validation

Using the cached indexed-union module and existing Mathlib oleans:

```sh
timeout 60s taskset -c 3 env PATH=/home/penguin/Documentos/investigacion/.local/lean-4.19.0-linux/bin:$PATH lake env lean -j 1 -o .lake/build/lib/lean/CampaignII/BergeUnionLocal.olean CampaignII/BergeUnionLocal.lean
```

The first check found a subtype-sum rewrite elaboration failure and
a missing import for the monotonicity of finite sums. Both were
fixed by supplying the explicit `Finset.sum_coe_sort` arguments and
importing the existing `Mathlib.Algebra.Order.BigOperators.Group.Finset`.
The successful check exited zero, with no warnings. All ten explicit
axiom reports (deficient count, exact subunion criterion, hereditary
saturation, empty, singleton and pair subunions, restriction from a
saturated full union, triple localization and the two main theorems)
list only `propext`, `Classical.choice`, and `Quot.sound`.
No proof holes were introduced, no root import was edited, and no
historical module was rebuilt.
