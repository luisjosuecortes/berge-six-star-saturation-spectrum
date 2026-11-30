# Explicit canonical residual at edge deficit seven

Let $E$ be a finite simple three-uniform Berge-six-star-saturated
hypergraph on $6q$ vertices, with $|E|+7=20q$. Let $Z$ be the set of
vertices of degree less than ten. Define a hypergraph $H_7$ on the
labels $0,\ldots,11$ as follows. For finite disjoint sets $C,P$ put

$$B(C,P)=\binom C3\cup\{\{a\}\cup r:a\in P,\ r\in\binom C2\}.$$

Set

$$C_0=\{0,1,2,3\},\quad P_0=\{4,5\},\quad
D_0=\{6,7,8,9\},\quad Q_0=\{10,11\},\quad W_0=\{4,10,11\},$$

and let

$$H_7=B(C_0,P_0)\cup B(D_0,Q_0)\cup\{W_0\}.$$

**Theorem.** There is an injection $f:\{0,\ldots,11\}\to V(E)$ with
image exactly $Z$ such that

$$\{f[e]:e\in H_7\}=\{e\in E:e\subseteq Z\}.$$

In particular, restricting the codomain of $f$ to $Z$ gives a genuine
vertex bijection inducing a bijection of the literal hyperedge sets.
Every realized residual at deficit seven is isomorphic to the same
fixed hypergraph $H_7$.

## Proof

The frozen literal residual edge theorem supplies disjoint regular
blocks $C\cup P$ and $D\cup Q$ partitioning $Z$, with respective core
sizes four and port sizes two. Let $W$ be the set of degree-seven
vertices. It satisfies $W\subseteq P\cup Q$ and $|W|=3$, and

$$E[Z]=B(C,P)\cup B(D,Q)\cup\{W\}.$$

Since $|P\cup Q|=4$, there is a port $b\notin W$. If necessary exchange
the two blocks so that $b\in P$. This exchange changes neither $Z$
nor the displayed edge set. The two-element set $P$ has the form
$\{a,b\}$ with $a\ne b$. Since $W$ is a three-subset of $P\cup Q$ not
containing $b$, it is contained in $\{a\}\cup Q$. The latter set has
cardinality three by block disjointness, so

$$W=\{a\}\cup Q.$$

We construct the vertex labels using five finite classes. The classes
$C_0,\{4\},\{5\},D_0,Q_0$ partition the label set and have cardinalities
$4,1,1,4,2$. The classes $C,\{a\},\{b\},D,Q$ are pairwise disjoint,
have precisely the corresponding cardinalities, and partition $Z$.
For each of the five pairs choose a finite-set equivalence. For a label
$x$, apply the chosen equivalence of its unique class. This defines
$f$. It is injective within each class because the chosen map is an
equivalence, and across distinct classes because their target sets
are disjoint. Every target class is attained by surjectivity of its
individual equivalence. Thus the image of the entire label set is
exactly $Z$. This construction gives, in particular,

$$f[C_0]=C,\quad f[P_0]=P,\quad f[D_0]=D,\quad
f[Q_0]=Q,\quad f[W_0]=\{a\}\cup Q=W.$$

For any injection $f$ and any finite sets $A,B$, injectivity preserves
cardinality of subsets and inclusion under image. Consequently the
image operation on finite sets is a bijection between the three-element
subsets of $A$ and those of $f[A]$, and between the two-element subsets
of $A$ and those of $f[A]$. Also $f[\{u\}\cup r]=\{f(u)\}\cup f[r]$.
Using these identities in both directions proves

$$\{f[e]:e\in B(A,B)\}=B(f[A],f[B]).$$

Images commute with union and singleton edge families. Applying the
last identity to $H_7$ and substituting the five class image identities
therefore gives the asserted exact edge-family equality. Because $f$
is injective and has image $Z$, the induced finite-set image operation
also has an inverse on every subset of $Z$. This is an isomorphism of
the literal hypergraphs, not just an equality of degree sequences or
edge cardinalities. Any two realized residuals are isomorphic by
composing one such labeling with the inverse of the other.

## Formal correspondence

New file: `formalizacion/CampaignII/BergeDeficitSevenIso.lean`.
The five named label sets are `sevenCoreA`, `sevenPortsA`,
`sevenCoreB`, `sevenPortsB`, `sevenWide`; `sevenResidualModel` is $H_7$.
The private `partition_embedding` theorem constructs an embedding from
arbitrary finite label classes with matching disjoint target classes,
using `Finset.equivOfCardEq` in each class. The private
`label_oriented_residual` theorem implements the oriented five-class
construction. `mapGraph_regularBlockEdges` proves that the literal
block construction commutes with an arbitrary injection, with both
directions of edge membership. The public final theorem
`deficit_seven_residual_iso_fin12` has exactly the original saturation
and edge-deficit hypotheses and concludes

```
∃ f : Fin 12 ↪ V,
  Finset.univ.map f = Finset.univ \\ highVertices E ∧
  mapGraph f sevenResidualModel =
    E.filter (fun e => e ⊆ Finset.univ \\ highVertices E)
```

The injection, range equality, and equality of actual edge families
are the explicit formal isomorphism certificate. No separate Lean
declaration of pairwise isomorphisms between two residuals is needed
for this fixed-model statement. The proof uses no search over
hypergraphs; `decide` is used solely on small fixed label classes,
their cardinalities and disjointness, and the twelve-label partition.
The theorem is a classification of every realized deficit-seven
system; existence already follows from the prior seed certificate.

## Verification

Lean 4.19.0 (commit `6caaee842e94`), CPU3, one Lean thread, 75-second
timeout, existing pinned cache only. The first attempt failed due to
dependent index substitution and shadowed local hypothesis names;
both issues were repaired in the new module. The second check exited
zero with no warnings. Both public theorem axiom reports contain only
`propext`, `Classical.choice`, and `Quot.sound`, with the exact final
signature printed. No proof placeholders or unchecked computation.
The frozen edge theorem source was not changed. No root edit, Mathlib
rebuild, old certificate regeneration, or publication was performed.
The module is individually certified; the integrated build and
author-distinct review of this new module are not asserted.

Logs and exit files: `formalizacion/verificacion/corte08/berge-deficit-seven-iso-{01,02}.{log,exit}`.
