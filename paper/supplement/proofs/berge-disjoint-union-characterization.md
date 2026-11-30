# Exact criterion for saturation of disjoint unions

Let H_i be saturated simple r-uniform hypergraphs for a forbidden Berge star with ell leaves, where r>=2, ell>=2. Call a vertex deficient if its incidence matching rank is less than ell-1. Let H be their disjoint union on disjoint vertex sets.

**Theorem.** H is saturated if and only if there is no r-element set of deficient vertices meeting at least two summands.

Proof. H is free because every star must lie in a single summand. Any missing edge internal to one summand creates a star by the saturation of that summand. For a mixed r-set e, if v in e is not deficient then v has an existing matching of ell-1 edges and leaves (it cannot have ell because H is free). Some u in e lies outside v's summand. Therefore u is a new leaf, and adding e creates the forbidden star centered at v. Conversely if every vertex of e is deficient then any star created by e would have to use e and have center v in e. Deleting its new edge and corresponding leaf would leave a matching of ell-1 old edges at v, contradicting deficiency. This proves the equivalence.

In particular, for r=3, the sufficient condition of at most two deficient vertices can be replaced by the exact condition: either all deficient vertices belong to one summand or there are at most two deficient vertices in total. Indeed if the total is at least three and at least two summands contain deficient vertices, select one deficient vertex from each of two such summands and a third distinct deficient vertex anywhere. This criterion also handles empty summands and vacuous small-order saturation. It permits arbitrarily many deficient vertices in a single summand when all other summands are full.

The proof is conventional, not yet Lean-certified. It generalizes the existing sufficient union theorem without modifying any earlier declarations. Novelty relative to the literature is not asserted.

## Finite families and the obstruction to iterated padding

For a finite family of disjoint finite saturated triple systems, let d_i count vertices without a five-witness. Their union is saturated iff either at most one d_i is positive or sum_i d_i<=2. Indeed every mixed missing triple is saturated precisely when one of its vertices is full: necessity removes the new edge and its assigned leaf from a new star; sufficiency extends the existing five-witness by the new edge and an external leaf. Full rank is unchanged by disjoint union since every old incident edge lies in the original component. If at least two components have deficient vertices and the total is at least three, choose deficient vertices in two distinct components and then a third distinct deficient vertex anywhere. This mixed triple blocks saturation. Conversely under either stated condition no mixed triple is wholly deficient. Component saturation itself is necessary because an insertion internal to one component cannot create a star centered elsewhere. This proof includes empty components and singleton components. In particular three empty singleton systems are individually saturated, all binary unions are saturated, but their threefold union is not saturated. Thus pairwise saturation of binary unions is insufficient for saturation of the whole family.

## Further rank restriction

The deficient vertices induce a complete triple system and number at most five. If there are five, they form an isolated complete five-vertex block. See berge-component-deficit-restriction.md for the direct cyclic five-witness proof and the consequences for small deficits in decompositions with component orders divisible by six.


## Certified arbitrary finite family

The finite-family theorem is now certified for literal dependent sums of
vertex types, not merely for a list of deficiency counts. See
berge-indexed-union-saturation.md and
CampaignII/BergeUnionIndexed.lean: indexedUnion_saturated_iff_components_counts.
The criterion is component saturation and either at most one positive
component deficiency or total deficiency at most two. Empty families
and empty components are included.
