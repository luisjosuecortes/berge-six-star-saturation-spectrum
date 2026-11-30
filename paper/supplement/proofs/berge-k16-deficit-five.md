# Exclusion of deficit five for saturated three-uniform Berge six-stars

**Status:** conventional proof, building on the residual-core lemmas in `equipos/B-K16-next.md`; independent review and Lean formalization pending. No full spectrum claim.

Let H be a simple 3-uniform Berge-K_{1,6}-saturated hypergraph on n vertices, with 6 dividing n. Write d=10n/3-|E(H)|. Then d cannot equal 5.

## Reduction

Assume d=5. Delete isolated complete K_6^(3) components. The degree-defect sum of the remaining saturated hypergraph F is 15, and its order is a multiple of six. By Sections 4–6 of `equipos/B-K16-next.md`, no degree-ten vertex remains; the residual has exactly 12 vertices, of which nine have degree nine and three have degree eight. Its two-shadow G is a simple 5-regular graph, and the hyperedges of F are exactly the triangles of G. For each degree-nine vertex v, the induced graph G[N_G(v)] is K_5 minus one edge; for each degree-eight vertex it is K_5 minus two disjoint edges. (Only the degree-nine neighborhood and 5-regularity are needed below.)

## A graph obstruction

**Lemma.** A 5-regular simple graph G on 12 vertices in which every edge belongs to a triangle cannot have a vertex whose neighborhood induces K_5 minus a single edge.

**Proof.** Take such a vertex v, let B={v} union N_G(v), and let A be the six remaining vertices. Then G[B] has 14 edges. Since G is 5-regular, the cut has size 5*6-2*14=2. Applying the same degree sum to A gives e(G[A])=14. Thus G[A] is also K_6 minus one edge.

In each part, the two endpoints of its missing edge have internal degree four and hence exactly one neighbor across the cut; all other vertices have internal degree five and no cross-neighbor. The two cross-edges therefore form a matching. Neither lies in a triangle: a triangle meeting both parts would use two cut edges sharing a vertex. This contradicts the edge-in-triangle hypothesis. QED.

Every edge of the two-shadow of a 3-uniform hypergraph belongs to a triangle, because it is contained in a hyperedge. The lemma applies to G and any of its nine degree-nine vertices, yielding the desired contradiction.

## Equivalent complement check

The complement Q is 6-regular on 12 vertices. Set A=N_Q(v), B=V(Q)\A for a degree-nine v. The equal part sizes and regularity give e(Q[A])=e(Q[B])=1. Each internal edge's endpoints miss one cross-neighbor, and the two missing cross-edges form a matching. Each internal edge then lies in exactly four triangles with the third vertex in the opposite part. There are exactly eight triangles in Q, contradicting the five triangles predicted by the deficit-five neighborhood counts. This is the same obstruction viewed in the complement; the direct shadow proof avoids needing the triangle-count identity.

## Scope

Together with the earlier independently audited exclusion of d=1,2,3,4, this establishes conventionally that there is no positive deficit at most five, conditional only on the stated residual lemmas. Deficits six through nine remain to be decided. This is not a formalized theorem, and no publication or priority claim is made.
