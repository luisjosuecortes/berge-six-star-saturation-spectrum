import CampaignII.BergeUnionLocal

/-! Quantitative obstruction theorem for finite tagged disjoint unions.
Count actual missing triples whose insertion fails, not merely indices. -/

namespace CampaignII.Berge.Padding

open Finset
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*}
  [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]

omit [∀ i, Fintype (V i)] in
/-- Individual mixed insertion test; component saturation is unnecessary. -/
theorem indexedUnion_insert_mixed_iff_full (E : ∀ i, Hypergraph (V i))
    (e : Finset (Sigma V)) (hmix : IndexedMixed e)
    (hfree : ¬ HasBergeSixStar (indexedUnion E)) :
    HasBergeSixStar (insert e (indexedUnion E)) ↔
      ∃ v ∈ e, FullRankAt (indexedUnion E) v := by
  classical
  constructor
  · exact insertion_has_full_center _ e hfree
  · rintro ⟨v, hv, w, hw⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hmix
    have hm : e ∉ indexedUnion E :=
      fun he => hxy (indexed_edge_same_index E e he x y hx hy)
    have hex : ∃ u ∈ e, v.1 ≠ u.1 := by
      by_cases hvi : v.1 = x.1
      · exact ⟨y, hy, fun hh => hxy (hvi.symm.trans hh)⟩
      · exact ⟨x, hx, hvi⟩
    obtain ⟨u, hu, hvu⟩ := hex
    apply extend_five _ v u e w hw
    · intro heq
      exact hvu (congrArg Sigma.fst heq.symm)
    · intro j hj
      exact hvu (indexed_edge_same_index E (w.edge j) (hw.2.2 j).2.1
        v u (hw.2.2 j).2.2.1 (hj ▸ (hw.2.2 j).2.2.2))
    · exact hm
    · exact hv
    · exact hu

/-- Literal family of missing triples which fail to create a six-star. -/
noncomputable def failedInsertions (E : Hypergraph (Sigma V)) : Finset (Finset (Sigma V)) := by
  classical
  exact (univ.powersetCard 3).filter fun e => e ∉ E ∧ ¬ HasBergeSixStar (insert e E)

/-- Deficient triples entirely within one fiber. -/
noncomputable def insideDeficientTriples (E : ∀ i, Hypergraph (V i)) (i : I) :
    Finset (Finset (Sigma V)) :=
  ((deficientVertices (E i)).map (Function.Embedding.sigmaMk i)).powersetCard 3

/-- Every vertex of a monochromatic deficient triple lies in its tagged fiber. -/
theorem insideDeficientTriples_subset (E : ∀ i, Hypergraph (V i)) (i : I) :
    insideDeficientTriples E i ⊆ (deficientVertices (indexedUnion E)).powersetCard 3 := by
  intro e he
  obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp he
  apply Finset.mem_powersetCard.mpr
  refine ⟨?_, hc⟩
  intro x hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (hsub hx)
  exact (mem_deficientVertices _ _).mpr (fun hf =>
    (mem_deficientVertices _ _).mp hv ((fullRankAt_indexedUnion_iff E i v).mp hf))

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (V i)] in
theorem insideDeficientTriples_card (E : ∀ i, Hypergraph (V i)) (i : I) :
    (insideDeficientTriples E i).card = (deficientCount (E i)).choose 3 := by
  rw [insideDeficientTriples, Finset.card_powersetCard, Finset.card_map, deficientCount]

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (V i)] in
theorem insideDeficientTriples_disjoint (E : ∀ i, Hypergraph (V i))
    {i j : I} (hij : i ≠ j) : Disjoint (insideDeficientTriples E i) (insideDeficientTriples E j) := by
  apply Finset.disjoint_left.mpr
  intro e hi hj
  obtain ⟨hsi, hc⟩ := Finset.mem_powersetCard.mp hi
  obtain ⟨hsj, _⟩ := Finset.mem_powersetCard.mp hj
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (hsi hx)
  obtain ⟨b, _, hb⟩ := Finset.mem_map.mp (hsj hx)
  exact hij (congrArg Sigma.fst (ha.trans hb.symm))

/-- A deficient triple is monochromatic exactly when it occurs in one fiber's family. -/
theorem mem_insideDeficientTriples_union_iff (E : ∀ i, Hypergraph (V i))
    (e : Finset (Sigma V)) (hc : e.card = 3)
    (hd : e ⊆ deficientVertices (indexedUnion E)) :
    e ∈ univ.biUnion (insideDeficientTriples E) ↔ ¬ IndexedMixed e := by
  classical
  constructor
  · intro he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    have hsub := (Finset.mem_powersetCard.mp hi).1
    rintro ⟨x, hx, y, hy, hxy⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (hsub hx)
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp (hsub hy)
    have hix : i = x.1 := congrArg Sigma.fst ha
    have hiy : i = y.1 := congrArg Sigma.fst hb
    exact hxy (hix.symm.trans hiy)
  · intro hm
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    apply Finset.mem_biUnion.mpr
    refine ⟨x.1, Finset.mem_univ _, ?_⟩
    change e ∈ ((deficientVertices (E x.1)).map (Function.Embedding.sigmaMk x.1)).powersetCard 3
    refine Finset.mem_powersetCard.mpr ⟨?_, hc⟩
    intro y hy
    have hij : y.1 = x.1 := by
      by_cases hn : y.1 = x.1
      · exact hn
      · exact False.elim (hm ⟨y, hy, x, hx, hn⟩)
    obtain ⟨j, u⟩ := y
    change j = x.1 at hij
    subst j
    apply Finset.mem_map_of_mem
    exact (mem_deficientVertices _ _).mpr (fun hf =>
      (mem_deficientVertices _ _).mp (hd hy) ((fullRankAt_indexedUnion_iff E x.1 u).mpr hf))

/-- With saturated components, no missing monochromatic triple fails insertion. -/
theorem indexedUnion_insert_mono (E : ∀ i, Hypergraph (V i))
    (hE : ∀ i, BergeSixStarSaturated (E i)) (e : Finset (Sigma V))
    (hc : e.card = 3) (hm : e ∉ indexedUnion E) (hmix : ¬ IndexedMixed e) :
    HasBergeSixStar (insert e (indexedUnion E)) := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
  let d : Finset (V x.1) := univ.filter fun v => Sigma.mk x.1 v ∈ e
  have heq : d.map (Function.Embedding.sigmaMk x.1) = e := by
    ext y
    constructor
    · intro hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
      exact (Finset.mem_filter.mp hv).2
    · intro hy
      have hij : y.1 = x.1 := by
        by_contra hn
        exact hmix ⟨y, hy, x, hx, hn⟩
      obtain ⟨j, u⟩ := y
      change j = x.1 at hij
      subst j
      exact Finset.mem_map_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
  have hcard : d.card = 3 := by rw [← Finset.card_map (Function.Embedding.sigmaMk x.1), heq, hc]
  have hmissing : d ∉ E x.1 := by
    intro hd
    exact hm (heq ▸ indexed_edge_mem E x.1 d hd)
  have hs := (hE x.1).2.2 d hcard hmissing
  have hu := (hasStar_indexedUnion_iff (Function.update E x.1 (insert d (E x.1)))).mpr
    ⟨x.1, by simpa only [Function.update_self] using hs⟩
  rwa [indexedUnion_insert, heq] at hu

/-- Literal decomposition: failures are all deficient triples minus those
contained entirely within a single summand. -/
theorem failedInsertions_indexedUnion (E : ∀ i, Hypergraph (V i))
    (hE : ∀ i, BergeSixStarSaturated (E i)) :
    failedInsertions (indexedUnion E) =
      (deficientVertices (indexedUnion E)).powersetCard 3 \
        univ.biUnion (insideDeficientTriples E) := by
  classical
  have hfree : ¬ HasBergeSixStar (indexedUnion E) := by
    rintro hs
    obtain ⟨i, hi⟩ := (hasStar_indexedUnion_iff E).mp hs
    exact (hE i).2.1 hi
  ext e
  constructor
  · intro he
    obtain ⟨ht, hm, hn⟩ := Finset.mem_filter.mp he
    have hc := (Finset.mem_powersetCard.mp ht).2
    have hmix : IndexedMixed e := by
      by_contra h
      exact hn (indexedUnion_insert_mono E hE e hc hm h)
    have hd : e ⊆ deficientVertices (indexedUnion E) := by
      intro v hv
      exact (mem_deficientVertices _ _).mpr (fun hf =>
        hn ((indexedUnion_insert_mixed_iff_full E e hmix hfree).mpr ⟨v, hv, hf⟩))
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨hd, hc⟩,
      fun hi => (mem_insideDeficientTriples_union_iff E e hc hd).mp hi hmix⟩
  · intro he
    obtain ⟨ht, hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hd, hc⟩ := Finset.mem_powersetCard.mp ht
    have hmix : IndexedMixed e := by
      by_contra h
      exact hn ((mem_insideDeficientTriples_union_iff E e hc hd).mpr h)
    have hm : e ∉ indexedUnion E :=
      fun h => by
        obtain ⟨x, hx, y, hy, hxy⟩ := hmix
        exact hxy (indexed_edge_same_index E e h x y hx hy)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩, hm, ?_⟩
    intro hs
    obtain ⟨v, hv, hf⟩ := (indexedUnion_insert_mixed_iff_full E e hmix hfree).mp hs
    exact (mem_deficientVertices _ _).mp (hd hv) hf

/-- Exact count of all literal missing triples that obstruct saturation. -/
theorem failedInsertions_indexedUnion_card (E : ∀ i, Hypergraph (V i))
    (hE : ∀ i, BergeSixStarSaturated (E i)) :
    (failedInsertions (indexedUnion E)).card =
      (∑ i, deficientCount (E i)).choose 3 - ∑ i, (deficientCount (E i)).choose 3 := by
  classical
  have hsub : univ.biUnion (insideDeficientTriples E) ⊆
      (deficientVertices (indexedUnion E)).powersetCard 3 := by
    intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact insideDeficientTriples_subset E i hi
  rw [failedInsertions_indexedUnion E hE, Finset.card_sdiff hsub,
    Finset.card_powersetCard, show (deficientVertices (indexedUnion E)).card =
      ∑ i, deficientCount (E i) from deficientCount_indexedUnion E]
  rw [Finset.card_biUnion (fun i _ j _ hij => insideDeficientTriples_disjoint E hij)]
  simp only [insideDeficientTriples_card]

/-- Deleting any collection of full-rank components preserves the number of
failed insertions, even when the union is not saturated. -/
theorem failedInsertions_subunion_card_eq (E : ∀ i, Hypergraph (V i))
    (hE : ∀ i, BergeSixStarSaturated (E i)) (s : Finset I)
    (hz : ∀ i ∉ s, deficientCount (E i) = 0) :
    (failedInsertions (indexedSubunion E s)).card =
      (failedInsertions (indexedUnion E)).card := by
  classical
  have hs : (∑ i ∈ s, deficientCount (E i)) = ∑ i, deficientCount (E i) :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hz i hi)
  have hsc : (∑ i ∈ s, (deficientCount (E i)).choose 3) =
      ∑ i, (deficientCount (E i)).choose 3 := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    rw [hz i hi]
    decide
  unfold indexedSubunion
  rw [failedInsertions_indexedUnion_card _ (fun i : ↥s => hE i.val),
    failedInsertions_indexedUnion_card E hE,
    Finset.sum_coe_sort s (fun i => deficientCount (E i)),
    Finset.sum_coe_sort s (fun i => (deficientCount (E i)).choose 3), hs, hsc]

#print axioms indexedUnion_insert_mixed_iff_full
#print axioms insideDeficientTriples_subset
#print axioms insideDeficientTriples_card
#print axioms insideDeficientTriples_disjoint
#print axioms mem_insideDeficientTriples_union_iff
#print axioms indexedUnion_insert_mono
#print axioms failedInsertions_indexedUnion
#print axioms failedInsertions_indexedUnion_card
#print axioms failedInsertions_subunion_card_eq

end CampaignII.Berge.Padding
