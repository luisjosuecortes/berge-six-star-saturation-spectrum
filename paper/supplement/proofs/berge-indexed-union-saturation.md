# Saturation of arbitrary finite indexed disjoint unions

**Status:** kernel-verified theorem on literal hypergraphs, in
`CampaignII/BergeUnionIndexed.lean` (Lean 4.19.0). This extends the
binary and ternary criteria to arbitrary finite index and vertex types.
No claim of priority or independent classification of connected components.

## Statement

Let I be a finite index set, let V_i be finite vertex sets, and let E_i
be arbitrary simple hypergraphs on V_i. No nonemptiness assumption is
made. Form the literal tagged disjoint union U on the dependent sum of
the V_i: each edge e in E_i is replaced by the set of tagged vertices
{(i,v): v in e}. There are no additional edges. Write D_i for the actual
set of vertices of E_i without a five-witness, and d_i = |D_i|.

**Theorem.** U is three-uniform Berge-K_{1,6}-saturated if and only if
every E_i is three-uniform Berge-K_{1,6}-saturated and either

* for every distinct pair i,j, d_i=0 or d_j=0; or
* the sum of all d_i is at most two.

In particular the first alternative means at most one component has
positive deficiency, with no bound imposed by the union criterion on
that component's deficiency. The second alternative allows two
deficient components, but then each has exactly one deficient vertex.
The criterion concerns incidence matching rank, not ordinary degree.

## Proof

Every edge in the tagged union that contains a vertex (i,v) is an
embedded edge of E_i, because all vertices of every old edge have the
same tag. Consequently every five-witness at (i,v) is supported on
embedded edges of E_i. The existing injection pullback theorem
`FiveWitness.valid_pull` reflects the witness to the component, and
`FiveWitness.valid_map` gives the reverse implication. Thus a vertex
is deficient in U exactly when its untagged version is deficient in its
own component. In particular

    D(U) = disjoint sum of D_i,    |D(U)| = sum_i d_i.

This equality holds without saturation or uniformity hypotheses. The
same pullback argument for six-witnesses shows that a Berge six-star
exists in U if and only if one exists in a component. In the pullback,
choose preimages of the six witness edges, and then preimages of their
six leaves. The distinctness of the original leaves and edges ensures
distinct preimages; membership of the center and the corresponding
leaf in each edge reflects by injectivity. Uniformity is also preserved
and reflected componentwise.

Suppose U is saturated. Each component is uniform and free of a
Berge six-star by the preceding observations. If e is a missing triple
in E_i, its embedded edge is missing in U. Indeed it contains a vertex
with tag i, so any old union edge equal to it would be an embedded edge
of E_i, and injectivity would contradict its absence from E_i.
Inserting the embedded triple in U is exactly the operation of
inserting e in E_i and forming the union again; the indexed update
identity is formalized. Saturation gives a six-star in the new union.
The star reflection theorem locates it in a component, and only the
updated component can contain it because every other component was
already star-free. Hence E_i is saturated.

Now suppose every component is saturated. The union is uniform and
star-free, and missing triples lying entirely in one tag are saturated
by the internal saturation theorem and the update identity. Consider
a mixed triple, meaning a triple containing vertices with different
tags. It is necessarily missing. By the existing theorem
`insertion_has_full_center`, a successful insertion requires a
five-witness at some vertex of the triple: the inserted edge belongs
to the new six-witness, and deleting its representative pair leaves
a five-witness supported on old edges. Conversely, suppose a mixed
triple contains a vertex x with a five-witness. There is another
vertex y of the triple with a different tag (otherwise it would be
unmixed). All old witness edges contain x, hence all witness leaves
have the tag of x. Therefore y is different from x and every old
witness leaf. Append the new triple and y using the existing
`extend_five` theorem. The resulting six-witness proves that insertion
is successful. We have proved that, conditional on component
saturation, the union is saturated exactly when no mixed triple
consists entirely of deficient vertices.

It remains to translate this last condition into exact counts. If at
most one d_i is positive, all deficient vertices have the same tag,
so no mixed deficient triple exists. If the total count is at most
two, there are not enough distinct deficient vertices for a triple.
Conversely, suppose both alternatives fail. Choose distinct indices
i,j with d_i,d_j positive and choose a deficient vertex x of tag i
and y of tag j. They are distinct. The full deficient set has at least
three elements by count additivity, so there is a deficient vertex z
outside the two-element set {x,y}. Then {x,y,z} is a mixed triple
of deficient vertices. This contradicts saturation. All implications
are proved, without excluding empty families or small vertex sets.

## Relation to the binary and ternary theorems

For two components, the numerical criterion reduces to d_1=0 or
d_2=0 or d_1+d_2<=2. For three components, it is equivalent to the
criterion in `BergeUnionThree.lean`. The new proof works directly on the
dependent sum rather than selecting an enumeration or parenthesization.
It reuses the literal witness transfer and insertion lemmas from the
binary proof; the six-witness pullback is generalized directly because
the original binary helper is private. No additional structural or
rank assumption was introduced.

The distinction from pairwise saturation matters: take three components
each consisting of a single isolated vertex. Each component and every
binary union is saturated vacuously (there are no triples). Their
ternary union has one missing triple; inserting it creates only one
edge and cannot create a six-star. Their deficiency counts are
(1,1,1), exactly the forbidden case. This example is a conventional
illustration here, not a separately formalized declaration.

## Audit and validation

The main theorem has the following literal Lean statement:

```lean
theorem indexedUnion_saturated_iff_components_counts
    (E : ∀ i, Hypergraph (V i)) :
    BergeSixStarSaturated (indexedUnion E) ↔
      (∀ i, BergeSixStarSaturated (E i)) ∧
      ((∀ i j, i ≠ j →
          deficientCount (E i) = 0 ∨ deficientCount (E j) = 0) ∨
        (∑ i, deficientCount (E i)) ≤ 2)
```

Here `indexedUnion` is a finite union of actual embedded edge sets,
with vertex type `Sigma V`. The index type I and each fiber V i have
Fintype and DecidableEq instances. The exact deficient-set theorem uses
`Finset.sigma`, not a chosen exceptional set. The mixed-triple lemma
uses a literal finset of cardinality three, and the third deficient
vertex is obtained by the strict comparison of finite-set cardinalities.
In the sufficiency proof the single-tag case is treated by the literal
component triple and the commuting update identity; the mixed case
does not assume the full center has a particular tag.

Audit checks: no lower bound on component order or number of components;
the nonemptiness of a triple is used only when reflecting a triple
insertion or selecting a tag for an unmixed triple. Empty hyperedges
may belong to arbitrary input hypergraphs, but are ruled out by the
uniformity conclusion, and the witness reflections never use such
edges since they contain the witness center. Both directions of each
saturation implication are unconditional in the final theorem.

Validation command, using the cached binary and ternary modules:

```sh
timeout 60s taskset -c 3 env PATH=/home/penguin/Documentos/investigacion/.local/lean-4.19.0-linux/bin:$PATH lake env lean -j 1 -o .lake/build/lib/lean/CampaignII/BergeUnionIndexed.olean CampaignII/BergeUnionIndexed.lean
```

Exit code: 0. No warnings in the successful run. The first two checks
failed on elaboration of dependent embeddings and were repaired; no
proof holes were introduced. The eight explicit axiom reports for rank
reflection, six-star reflection, saturation reflection, the mixed-triple
criterion, deficient sets and counts, the numerical mixed-triple
criterion, and the main theorem all list only
`propext`, `Classical.choice`, `Quot.sound`.
No `sorryAx` occurs in these successful reports.
No root import or historical module was modified or rebuilt.
