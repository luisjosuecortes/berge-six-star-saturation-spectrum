# Matching completions of repeated deficit-seven hypergraphs

Let $E$ be a simple three-uniform hypergraph with no Berge six-star.
Write $D(E)$ for the set of vertices without a literal five-witness.
Call a missing triple *allowed* if its insertion does not create a
Berge six-star. The following structural result concerns extensions
on the same vertex set, with no edge deletion.

**Matching completion theorem.** Suppose:

1. A missing triple is allowed if and only if it lies in $D(E)$.
2. Every $v\in D(E)$ has degree six.
3. No two distinct vertices of $D(E)$ are shadow neighbors.

Let $M$ be any family of new triples, disjoint from the original edge
family. Then $E\cup M$ is Berge-six-star-free if and only if $M$ is a
matching of triples on $D(E)$: every member of $M$ is a three-subset of
$D(E)$, and any two distinct members are disjoint. It is saturated if
and only if, in addition, at most two vertices of $D(E)$ remain
uncovered. Every such base admits a saturated completion, and every
saturated completion adds exactly $\lfloor |D(E)|/3\rfloor$ edges.

## Proof

An edge of $E$ cannot contain two distinct deficient vertices, by
condition 3. In particular every three-subset of $D(E)$ is missing.

If an extension $E\cup M$ is star-free, then $E+e$ is star-free for
each $e\in M$ by monotonicity of the literal witness. Condition 1
therefore forces every new edge to be a triple on $D(E)$.

Suppose two distinct new edges $e,f\in M$ intersect at $v$. By
condition 2 the six old incident edges together with $e,f$ give
degree at least eight in the extension. The certified deficient
high-degree shadow theorem gives exactly four old shadow neighbors
of $v$: its old degree is at least five and it has no five-witness.
The two other vertices of $e$ are distinct, belong to $D(E)$, and are
outside the old shadow by condition 3. The extension thus has at
least six shadow neighbors at $v$. This contradicts the certified
degree-eight shadow theorem, which gives exactly five shadow neighbors
at any vertex of degree at least eight in a star-free triple system.
Consequently the new triples are pairwise disjoint.

Conversely, let $M$ be a matching of deficient triples. Suppose a
literal Berge six-star witness exists in $E\cup M$. If it uses no new
edge, it is a witness in the old system, impossible. Otherwise choose
one new witness edge $e$. Every witness edge contains the center;
the matching condition forces every new witness edge to equal $e$.
The same witness therefore lies in $E+e$. Since $E$ is star-free,
the certified insertion necessity theorem removes the unique new
edge from the witness and produces a five-witness at a vertex of $e$.
But every vertex of $e$ belongs to $D(E)$, a contradiction. This proves
the equivalence for star-freeness.

If at least three deficient vertices remain uncovered, their triple
is missing from both $E$ and $M$ and can be appended to the matching,
preserving star-freeness. Hence a saturated extension cannot leave
three uncovered vertices. Conversely, suppose a matching leaves at
most two deficient vertices uncovered and a missing triple can still
be inserted without a star. Applying the already proved classification
to the extended matching forces that triple to consist entirely of
deficient vertices and to be disjoint from every previous new edge.
It would give three uncovered vertices, impossible. This proves the
saturation criterion. A matching of maximum cardinality exists because
the candidate family is finite and includes the empty matching; it
cannot leave three uncovered vertices. This is a finite existence
argument, not a computational search. Pairwise disjointness implies
that the number of covered vertices is exactly $3|M|$. Consequently
$|D(E)|-3|M|\in\{0,1,2\}$, so $|M|=\lfloor |D(E)|/3\rfloor$.

## Application to arbitrary orders and canonical copies

Take a finite tagged family of saturated summands $E_i$ on $6q_i$
vertices. Each summand is either a deficit-seven system
($|E_i|+7=20q_i$), or a full-rank deficit-zero pad
($|E_i|=20q_i$). The former may include an arbitrary number of complete
six-vertex components, and the latter includes isolated complete
six-vertex blocks. Write $t$ for the number of deficit-seven summands
and $Q=\sum_i q_i$. Their tagged union $U$ has $6Q$ vertices.

By the exact deficit-seven profile, each deficit-seven summand has
exactly one deficient vertex, of degree six; each full-rank summand
has none. Rank reflection under tagged unions identifies the deficient
set of $U$ as the tagged union of these singletons. The degree is
preserved because its incident edges are precisely the embedded
incident edges of the original component. No two deficient vertices
share a tag, and every original edge is monochromatic. Thus the
separation condition holds. The previously certified obstruction
identity says that the initial failed-insertion family consists of the
deficient triples minus the monochromatic deficient triples. The latter
family is empty since each component has at most one deficient vertex.
Thus the allowed triples are exactly the $\binom t3$ distinct triples
on the deficient set. The union is star-free by the tagged union
star-reflection theorem. All the matching completion hypotheses hold.

By disjointness of the mapped edge families, $|U|=20Q-7t$. Every
saturated completion exists and adds precisely $\lfloor t/3\rfloor$
edges. In additive form, with no truncated subtraction,

$$|U\cup M|+7t=20Q+\lfloor t/3\rfloor.$$

Equivalently its edge deficit relative to $20Q$ is
$7t-\lfloor t/3\rfloor$. The construction therefore yields the
following special cases:

* $t=2$: zero initial failed insertions, hence the original union is
  saturated and has deficit 14.
* $t=3$: exactly one initial failed insertion; adding that unique
  triple gives a saturated extension of deficit 20, whereas the
  original deficit-21 union is not saturated.
* Arbitrarily many copies: all saturated extensions are precisely
  maximal matchings of their deficient ports, regardless of the
  independently chosen numbers of complete pads. In particular their
  edge counts are independent of the choice of matching.

These are structural consequences for extensions of the specified
base systems, not a classification of every saturated system at
deficit 14, 20, or larger. The numerical cases follow by substitution
into the general certified statements and the matching criterion.

The fixed labeled `sevenAmbientModel q` is realized for every $q\ge2$:
start with the already certified 33-edge seed on twelve vertices,
pad to order $6q$ using the prior saturation-preserving complete-block
construction, and apply the frozen full ambient isomorphism theorem.
Transport saturation back across that vertex equivalence, which also
preserves the literal edge count. This supplies the canonical
instances without regenerating any seed certificate. Taking arbitrary
$q_i\ge2$ gives the repeated canonical family unconditionally.

## Formal correspondence and verification

New module: `formalizacion/CampaignII/BergeDeficitSevenCompletion.lean`.
The predicates `DeficientCompletionBase` and `DeficientTripleMatching`
state the literal hypotheses and matching property. The central
declarations are `overlapping_deficient_triples_star`,
`deficient_completion_free_iff`, `deficient_completion_saturated_iff`,
`deficient_completion_exists`, and `deficient_completion_added_count`.
The tagged-union bridge is `indexedUnion_completion_base`;
`indexedUnion_completion_obstruction_count` counts actual failed
insertions. `indexed_deficit_seven_completion` certifies the general
edge-count consequence and existence; `sevenAmbientModel_realized`
and `repeated_sevenAmbient_completion` certify the canonical
specialization for arbitrary chosen orders. Every statement uses
literal finite hyperedge sets and the existing witness semantics.

Lean 4.19.0, CPU3 affinity, one thread, 75-second timeout, cached
imports only. Attempts 01–03 revealed local elaboration/import and
arithmetic rewrite issues, which were fixed. Attempt 04 passed the
general matching and family theorem; attempt 05 adds the two canonical
model statements and passes the complete new module. The final log
reports all seventeen public theorem axioms exactly
`[propext, Classical.choice, Quot.sound]` and prints the central
signatures. No historical module, root import, or old certificate was
modified or rebuilt. No Mathlib rebuild was performed. The proof has
individual certification; independent review and integration remain
pending. Logs and exit files are under
`formalizacion/verificacion/corte09/berge-deficit-seven-completion-*`.
No claim of literature priority is made.
