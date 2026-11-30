# Full canonical classification at edge deficit seven

Let $E$ be a finite simple three-uniform Berge-six-star-saturated
hypergraph on a vertex set $V$ of size $6q$, with $|E|+7=20q$.
Let $H_7$ denote the fixed twelve-vertex hypergraph from the previous
residual isomorphism theorem. Let $K_6^{(3)}$ be the complete
three-uniform hypergraph on six vertices (all twenty triples).

**Theorem.** Necessarily $q\ge2$. There is a bijection from

$$\{0,\ldots,11\}\ \sqcup\ (\{0,\ldots,q-3\}\times\{0,\ldots,5\})$$

onto $V$ which maps the literal edge family of the disjoint union

$$H_7\ \sqcup\ \bigsqcup_{i=0}^{q-3}K_6^{(3)}$$

onto $E$. The indexed part is empty for $q=2$. In particular all
realized deficit-seven systems at a given order are isomorphic to one
fixed full hypergraph, not merely to the same nonregular residual.

## Proof

Write $H$ for the degree-ten vertices, $Z=V\setminus H$, and $N[v]$
for the closed shadow neighborhood of $v$. The degree-defect identity
gives total defect 21. The previously certified residual theorem gives
$|Z|=12$ and isolation of $Z$. In particular $12+|H|=6q$ and $q\ge2$.
The previously certified residual labeling is an injection $f_Z$ from
the twelve fixed labels onto $Z$ and maps the entire edge family of
$H_7$ onto $E[Z]$.

For every $v\in H$, the defect-at-most-24 isolation theorem states
that $N[v]$ is an isolated six-set, and every $u\in N[v]$ lies in $H$
and has $N[u]=N[v]$. Let $\mathcal R=\{N[v]:v\in H\}$, with each
distinct closed neighborhood appearing once. For $P\in\mathcal R$,
choose a vertex $v\in H$ with $P=N[v]$. The fiber

$$\{a\in H:N[a]=P\}=P$$

holds in both directions: a vertex lies in its own closed neighborhood,
and every member of $P$ has that neighborhood and belongs to $H$.
Each fiber therefore has cardinality six. Counting the fibers of
$v\mapsto N[v]$ gives $|H|=6|\mathcal R|$ and consequently
$|\mathcal R|=q-2$. This also proves that distinct members of
$\mathcal R$ are disjoint, that their union is $H$, and that no other
vertices belong to them. Each such block contains every triple on its
six vertices by the isolated-six-set completeness theorem.

Choose a bijection from $\operatorname{Fin}(q-2)$ onto $\mathcal R$.
Denote the corresponding six-sets by $P_i$. For each index $i$,
choose a bijection $f_i:\operatorname{Fin}(6)\to P_i$. Define a map $f$
on the disjoint sum of the residual labels and the pairs $(i,x)$ by
$f(\operatorname{inl}(x))=f_Z(x)$ and
$f(\operatorname{inr}(i,x))=f_i(x)$. This is injective within the
residual and within any particular block, and distinct blocks have
disjoint images. The residual image is disjoint from every block since
$Z$ is the complement of $H$. Thus $f$ is injective. It is surjective:
a vertex outside $H$ is reached by $f_Z$; a vertex in $H$ belongs to
its closed neighborhood, which is one of the $P_i$ and is reached by
$f_i$. Hence $f$ is a vertex bijection.

Under an injective vertex map, the image of a complete triple system on
a finite set is exactly the family of three-element subsets of its
image. This follows from the finite-set powerset-cardinality map
identity. Therefore $f$ maps the complete block indexed by $i$ onto
$\binom{P_i}{3}$. Every such triple belongs to $E$, and the residual
edge image is exactly $E[Z]\subseteq E$. Conversely, any edge $e\in E$
is a three-set and hence has a vertex $v$. If $v\in H$, then
$e\subseteq N[v]=P_i$ for some $i$ (every vertex of an edge through
$v$ belongs to its closed shadow neighborhood). Thus $e$ is in the
image of the corresponding complete block. If $v\notin H$, isolation
of $Z$ implies $e\subseteq Z$, so $e$ is in the image of $H_7$.
These two inclusions prove the claimed literal edge-family equality.

The existence of deficit-seven examples at these orders is already
addressed by the previous seed and padding results; the present theorem
proves uniqueness of the full isomorphism type whenever its hypotheses
hold. It is not a new independent existence certificate or an assertion
of literature priority.

## Formal correspondence and verification

New module: `formalizacion/CampaignII/BergeDeficitSevenAmbient.lean`.
`SevenAmbient q` is `Fin 12 ⊕ (Fin (q-2) × Fin 6)`,
`sevenAmbientBlock q i` is the embedding of the ith six-vertex block,
and `sevenAmbientModel q` is the union of the embedded residual edge
family and the indexed union of the complete six-block edge families.
The theorem `deficit_seven_high_block_count` certifies the exact count
of distinct degree-ten closed neighborhoods under total defect 21.
The main theorem `deficit_seven_ambient_iso` certifies, under literal
saturation and the stated edge-deficit hypothesis,

```
2 ≤ q ∧ ∃ f : SevenAmbient q ≃ V,
  mapGraph f.toEmbedding (sevenAmbientModel q) = E
```

In particular the final vertex map is an actual Lean `Equiv`, and the
conclusion is equality of finite sets of finite hyperedges, not a degree
profile or a cardinality surrogate. The proof invokes the frozen
`deficit_seven_residual_iso_fin12` and the established `high_component_24`
and `isolated_six_complete` theorems. No enumeration of hypergraphs
or assumptions about label realizability are used.

The module compiled on the first attempt using Lean 4.19.0
(commit `6caaee842e94`), CPU3 affinity, `lean -j1`, a 75-second timeout,
and only the existing pinned dependency cache. The log records exit
zero, no warnings, the final theorem signature, and both public theorem
axiom reports exactly `[propext, Classical.choice, Quot.sound]`.
Only the new module was compiled; no old source, root import, Mathlib
build or old certificate was modified. Integration and independent
review are pending. See `formalizacion/verificacion/corte09/berge-deficit-seven-ambient-01.log`
and its `.exit` file.
