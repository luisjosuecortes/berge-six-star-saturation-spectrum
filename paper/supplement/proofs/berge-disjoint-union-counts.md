# Exact deficiency counts and saturation under disjoint unions

**Status:** conventional proof and kernel-verified binary criterion in `CampaignII/BergeUnionCounts.lean`. This note supplements, without editing, the earlier `berge-disjoint-union-characterization.md`. No new seed enumeration or priority claim.

## 1. Definitions and statement

For a finite simple triple system H, a five-witness at v consists of five distinct vertices different from v and five distinct edges, each containing v and its corresponding vertex. Write FullRankAt(H,v) if a five-witness exists. In a Berge-six-star-free system this means that the incidence matching rank is exactly five. Define the actual deficient set D(H) to consist of the vertices with no five-witness, and write d(H)=|D(H)|. This is a rank condition, **not** merely an ordinary-degree threshold, nor a chosen exceptional superset. For example a vertex of degree five need not have rank five.

**Theorem.** For arbitrary finite simple hypergraphs E and F (on disjointly tagged vertex sets), their disjoint union is three-uniform Berge-six-star-saturated if and only if both summands are three-uniform Berge-six-star-saturated and

    d(E)=0 or d(F)=0 or d(E)+d(F)<=2.

The latter disjunction is equivalently d(E)=0 or d(F)=0 or (d(E)=d(F)=1). If at least one summand is full rank, there is no restriction on the number of deficient vertices in the other. If both summands contain a deficient vertex, they must each contain precisely one. Empty vertex sets and vacuous saturation at small orders are included.

## 2. Pullback and exact counts

First consider any injective vertex map f:V→W and the image hypergraph f(E) (each edge mapped as a finite set). A five-witness at v in E maps to one at f(v) in f(E). Conversely, suppose a five-witness at f(v) in f(E) has leaves u_i and edges e_i. Every e_i is the image of a source edge d_i in E. By membership of u_i in e_i there is a source leaf a_i in d_i mapping to u_i. Membership of f(v) in e_i and injectivity imply v∈d_i. Since u_i≠f(v), a_i≠v. Distinct image leaves imply distinct source leaves, and distinct image edges imply distinct source edges. Thus these five source pairs form a genuine five-witness at v. This argument does not require a finite ambient vertex type, or uniformity or saturation.

In a disjoint union every edge meeting an embedded left vertex is an image of a left edge: a right edge contains only right vertices. Therefore every five-witness at that center is supported entirely on mapped left edges. Apply the preceding pullback to obtain the exact equivalence FullRankAt(E disjoint-union F,inl v) iff FullRankAt(E,v). The right-hand statement is identical. In particular, the deficient set in the union is exactly D(E) disjoint-union D(F), and its cardinality is d(E)+d(F). The union is full rank if and only if both summands are full rank.

## 3. Mixed triples and the numerical criterion

Assume first that each summand is saturated. The union is three-uniform and free of a Berge six-star, since all edges and all leaves of a star lie in the summand of its center. Inserting a missing triple entirely within one summand creates a star in that summand.

A mixed triple is necessarily missing. If one of its vertices v has a five-witness, another vertex of the triple lies outside the summand containing v. It is unused as a leaf in every old witness at v. Appending the mixed triple and that leaf gives a six-star. Conversely, if insertion creates a six-star, the new star must use the newly inserted edge because the union was free. Deleting the representative pair belonging to this edge leaves a five-witness at the center of the new star, which belongs to the mixed triple. Thus a mixed triple is saturated exactly when some vertex in it is full. This proves the earlier exact mixed-triple criterion using actual witnesses, and the pullback in Section 2 identifies fullness componentwise.

Now a mixed triple of three deficient vertices cannot exist when either deficient set is empty or their total size is at most two. Conversely, if both are nonempty and their total size is at least three, one of the two sets has at least two elements. Choose two distinct vertices there and one in the other. This forms a mixed deficient triple. The exact numerical criterion follows.

For any finite family of saturated summands the same conventional proof yields: the union is saturated if and only if at most one summand contains a deficient vertex, or the total number of deficient vertices is at most two. The binary Lean result is the literal sum-type theorem and can be used repeatedly with its additive count theorem. The general finite-family statement is conventional here, not an additional indexed-family Lean declaration.

## 4. Necessity of the saturation hypotheses on the summands

The stronger binary theorem does not assume the summands saturated at the start. Suppose their union is saturated. Each original edge maps injectively to an edge of the union, so its cardinality is three. Any six-star in a summand would map to one in the union. Thus both summands are three-uniform and free.

Let e be a missing triple in E. Its left image is missing in the union: equality to an old left edge would contradict injectivity and e being missing, whereas equality to a right edge is impossible because e has three vertices and hence a nonempty left image. Adding that left image commutes with forming the disjoint union, giving (E+e) disjoint-union F. The union saturation supplies a six-star there. By the ordinary six-witness pullback to the center's summand, it belongs to E+e or F; the latter was already free. Therefore adding e to E creates a star. The symmetric argument proves saturation of F. Applying Section 3 now proves the necessary deficiency-count condition, and the converse is Section 3 itself.

## 5. Exact verified Lean signatures

All names below are in namespace `CampaignII.Berge.Padding`. The generic witness/transport/union saturation statements have parameters `{V W : Type*} [DecidableEq V] [DecidableEq W]`; the deficiency cardinality statements use in addition `[Fintype V] [Fintype W]` as appropriate.

```lean
theorem FiveWitness.valid_pull (f : V ↪ W) (E : Hypergraph V)
    (v : V) (w : FiveWitness W) (hw : w.Valid (mapGraph f E) (f v)) :
    FullRankAt E v

theorem fullRankAt_mapGraph_iff (f : V ↪ W) (E : Hypergraph V) (v : V) :
    FullRankAt (mapGraph f E) (f v) ↔ FullRankAt E v

theorem fullRankAt_disjointUnion_inl_iff (E : Hypergraph V) (F : Hypergraph W)
    (v : V) : FullRankAt (disjointUnion E F) (Sum.inl v) ↔ FullRankAt E v

theorem fullRankAt_disjointUnion_inr_iff (E : Hypergraph V) (F : Hypergraph W)
    (u : W) : FullRankAt (disjointUnion E F) (Sum.inr u) ↔ FullRankAt F u

theorem disjointUnion_fullRank_iff (E : Hypergraph V) (F : Hypergraph W) :
    FullRank (disjointUnion E F) ↔ FullRank E ∧ FullRank F

theorem disjointUnion_saturated_components (E : Hypergraph V) (F : Hypergraph W)
    (hs : BergeSixStarSaturated (disjointUnion E F)) :
    BergeSixStarSaturated E ∧ BergeSixStarSaturated F

noncomputable def deficientVertices (E : Hypergraph V) : Finset V
noncomputable def deficientCount (E : Hypergraph V) : ℕ

@[simp] theorem mem_deficientVertices (E : Hypergraph V) (v : V) :
    v ∈ deficientVertices E ↔ ¬ FullRankAt E v

theorem fullRank_iff_deficientCount_zero (E : Hypergraph V) :
    FullRank E ↔ deficientCount E = 0

theorem deficientVertices_disjointUnion (E : Hypergraph V) (F : Hypergraph W) :
    deficientVertices (disjointUnion E F) =
      (deficientVertices E).disjSum (deficientVertices F)

theorem deficientCount_disjointUnion (E : Hypergraph V) (F : Hypergraph W) :
    deficientCount (disjointUnion E F) = deficientCount E + deficientCount F

theorem no_mixed_deficient_triple_iff_counts (D : Finset V) (C : Finset W) :
    (¬ ∃ e : Finset (V ⊕ W), e.card = 3 ∧ e ⊆ D.disjSum C ∧
      (∃ v : V, Sum.inl v ∈ e) ∧ (∃ u : W, Sum.inr u ∈ e)) ↔
      D.card = 0 ∨ C.card = 0 ∨ D.card+C.card ≤ 2

theorem disjointUnion_saturated_iff_counts (E : Hypergraph V) (F : Hypergraph W)
    (hE : BergeSixStarSaturated E) (hF : BergeSixStarSaturated F) :
    BergeSixStarSaturated (disjointUnion E F) ↔
      deficientCount E = 0 ∨ deficientCount F = 0 ∨
        deficientCount E + deficientCount F ≤ 2

theorem disjointUnion_saturated_iff_count_cases (E : Hypergraph V) (F : Hypergraph W)
    (hE : BergeSixStarSaturated E) (hF : BergeSixStarSaturated F) :
    BergeSixStarSaturated (disjointUnion E F) ↔
      deficientCount E = 0 ∨ deficientCount F = 0 ∨
        (deficientCount E = 1 ∧ deficientCount F = 1)

theorem disjointUnion_saturated_iff_components_counts (E : Hypergraph V) (F : Hypergraph W) :
    BergeSixStarSaturated (disjointUnion E F) ↔
      BergeSixStarSaturated E ∧ BergeSixStarSaturated F ∧
        (deficientCount E = 0 ∨ deficientCount F = 0 ∨
          deficientCount E + deficientCount F ≤ 2)
```

The final source also contains `disjointUnion_insert_left` and `disjointUnion_insert_right`, the exact commuting-insertion identities used to prove the component saturation necessity.

## 6. Validation

Only the new module `CampaignII/BergeUnionCounts.lean` was compiled, using existing oleans and the pinned Lean 4.19.0 environment:

    LEAN_NUM_THREADS=1 timeout 60s taskset -c 1 lake env lean -o .lake/build/lib/lean/CampaignII/BergeUnionCounts.olean CampaignII/BergeUnionCounts.lean

The first check failed because the sum Fintype instance was not imported and one classical contradiction tactic elaborated incorrectly. The missing instance was supplied by the cached Mathlib.Data.Fintype.Sum module; the tactic was replaced by a direct classical case split. The second check succeeded. After adding the unconditional component-saturation equivalence, the third check also exited zero. The final axiom audit of the pullback, exact counts, and both saturation characterizations reports only propext, Classical.choice and Quot.sound. The linter emits only two unused section-variable warnings. No old seed or witness table was rebuilt, and no root import or earlier module was modified. All logs, including the failed attempt, are retained in `formalizacion/verificacion/union-counts-worker2/`.

## 7. Targeted audit of the current deficit-eight manuscript

Read the actual `articulos/berge-six/main.md` (188 lines at inspection), particularly the new inlined exclusion proof at lines 95--187 and its preliminary link facts. I found no substantive mathematical gap in this reconstruction. The following points were checked explicitly.

* At D=24, the local crossing-neighborhood defect bound 5k+(5-k)(6-binomial(4-k,2)) follows because all non-spoke triples through a crossing neighbor are absent inside its closed six-set. For k=2,3,4,5 the respective bounds 25,27,26,25 exceed 24. For k=1 the unique crossing triple has two distinct exterior endpoints. The closed six-neighborhoods of two residual degree-ten vertices cannot intersect: an exterior degree-ten vertex cannot have codegree one with a crossing neighbor. Thus two nonisolated maximal-degree vertices would cost at least 34. If only one remains, the residual has at least twelve vertices, at least six outside the closed six-set, and the two exterior endpoints have defect at least three. Hence D>=17+6+4=27. This establishes the direct isolation argument before using the residual-size bound.
* The residual order reduction uses y<=4z, D>=r+x+2z and divisibility by six. For r>=18 it gives z<=3, y>=12+z, a contradiction. At r=12,D=24 the equation y=sum_{v in Z}(8-deg(v)) is exact; every subsequent weak-port count uses this equation in the correct direction.
* A wide codegree-four neighbor has precisely the four spokes plus one crossing edge. The exceptional leaf with codegree two is indeed low: in the codegree-three branch the claimed three distinct missing pairs contradict an eight-or-higher degree link. The locked four-core argument and both weak-port subcases are valid; the k=1 branch crucially counts a degree-eight core leaf separately from five low vertices and the nine-degree count.
* Regular blocks are disjoint because a core vertex fixes its entire closed neighborhood, and a port fixes its four-vertex cyclic core. Two blocks violate the defect equation. In the one-block case, a narrow port forces at least five units on the right-hand side of the equation. With two wide ports, z=3 requires an exterior degree-six wide vertex to see five degree-eight neighbors, whereas its link allows only four. At z=4, the first exterior wide port is established by its two low neighbors; the second is wide by the low-only additional-edge argument, with no circular use of its own link classification. Both complete four-core links then force degree at least nine at an exterior degree-eight vertex.
* The all-eight shadow-cut proof is correct: both six-parts induce K6 minus two edges. The disjoint-missing-pair case cannot supply crossing triangles for all four cut edges; the shared-endpoint case forces neighborhood size eight in edges to fail (only four edges are possible). The already verified `BergeEightFinish.no_isolated_all_eight` gives a shorter order-independent local alternative. This audit did not recheck either Lean proof.

**Manuscript corrections recommended, not applied:** the abstract and draft metadata (lines 3, 7, 41, 45) still describe the negative structural proof as not inlined, although lines 57--187 now contain it. Update that stale language while retaining the finite-certificate dependency and novelty limits. In the preliminary wide-neighbor proof (line 66), explicitly state that the triple of the degree-nine center and its two codegree-three neighbors is missing by the missing edge in its link, *regardless* of whether the ports are shadow-adjacent. The existing subsequent argument already proves the closed neighborhood isolated under the narrowness assumption, so this clarification repairs the unnecessary conditional wording without changing the mathematics. Also define the residual F at its first use in the deficit-eight section, and normalize heading numbering/cross-references inherited from the concatenated notes. None of these requires a change to the existing exact Lean theorem.

No old audits, numerical checks, or seed validations were rerun. No manuscript file was edited.
