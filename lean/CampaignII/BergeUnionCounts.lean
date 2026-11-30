import CampaignII.BergeUnionExact
import Mathlib.Data.Fintype.Sum

/-! The exact componentwise deficiency-count criterion for saturated unions.
The pullback uses only five distinct representatives and their literal edges. -/
namespace CampaignII.Berge.Padding

open Finset

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- A five-witness supported on mapped edges reflects along an embedding. -/
theorem FiveWitness.valid_pull (f : V ↪ W) (E : Hypergraph V)
    (v : V) (w : FiveWitness W) (hw : w.Valid (mapGraph f E) (f v)) :
    FullRankAt E v := by
  classical
  have hed (i : Fin 5) : ∃ e ∈ E, e.map f = w.edge i :=
    (mem_mapGraph f E _).mp (hw.2.2 i).2.1
  let edge : Fin 5 → Finset V := fun i => Classical.choose (hed i)
  have hedge (i : Fin 5) : edge i ∈ E ∧ (edge i).map f = w.edge i :=
    Classical.choose_spec (hed i)
  have hlf (i : Fin 5) : ∃ u ∈ edge i, f u = w.leaf i := by
    apply Finset.mem_map.mp
    rw [(hedge i).2]
    exact (hw.2.2 i).2.2.2
  let leaf : Fin 5 → V := fun i => Classical.choose (hlf i)
  have hleaf (i : Fin 5) : leaf i ∈ edge i ∧ f (leaf i) = w.leaf i :=
    Classical.choose_spec (hlf i)
  refine ⟨⟨leaf,edge⟩,?_,?_,?_⟩
  · intro i j h
    apply hw.1
    rw [← (hleaf i).2,← (hleaf j).2]
    exact congrArg f h
  · intro i j h
    apply hw.2.1
    rw [← (hedge i).2,← (hedge j).2]
    exact congrArg (Finset.map f) h
  · intro i
    refine ⟨?_,(hedge i).1,?_,(hleaf i).1⟩
    · intro h
      change leaf i = v at h
      apply (hw.2.2 i).1
      rw [← (hleaf i).2,h]
    · apply (Finset.mem_map' f).mp
      rw [(hedge i).2]
      exact (hw.2.2 i).2.2.1

theorem fullRankAt_mapGraph_iff (f : V ↪ W) (E : Hypergraph V) (v : V) :
    FullRankAt (mapGraph f E) (f v) ↔ FullRankAt E v := by
  constructor
  · rintro ⟨w,hw⟩
    exact FiveWitness.valid_pull f E v w hw
  · rintro ⟨w,hw⟩
    exact ⟨w.map f,w.valid_map f E _ (mapGraph_mem_of_mem f E) v hw⟩

/-- Full rank at an embedded left vertex is entirely a left-component property. -/
theorem fullRankAt_disjointUnion_inl_iff (E : Hypergraph V) (F : Hypergraph W)
    (v : V) : FullRankAt (disjointUnion E F) (Sum.inl v) ↔ FullRankAt E v := by
  constructor
  · rintro ⟨w,hw⟩
    apply FiveWitness.valid_pull (Function.Embedding.inl : V ↪ V ⊕ W) E v w
    refine ⟨hw.1,hw.2.1,?_⟩
    intro i
    obtain ⟨hne,hm,hc,hl⟩ := hw.2.2 i
    refine ⟨hne,?_,hc,hl⟩
    rcases Finset.mem_union.mp hm with h | h
    · exact h
    · obtain ⟨d,_,heq⟩ := (mem_mapGraph _ F _).mp h
      rw [← heq] at hc
      obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hc
      cases hx
  · rintro ⟨w,hw⟩
    exact ⟨w.map Function.Embedding.inl,
      w.valid_map Function.Embedding.inl E _ (left_edge_mem E F) v hw⟩

/-- Full rank at an embedded right vertex is entirely a right-component property. -/
theorem fullRankAt_disjointUnion_inr_iff (E : Hypergraph V) (F : Hypergraph W)
    (u : W) : FullRankAt (disjointUnion E F) (Sum.inr u) ↔ FullRankAt F u := by
  constructor
  · rintro ⟨w,hw⟩
    apply FiveWitness.valid_pull (Function.Embedding.inr : W ↪ V ⊕ W) F u w
    refine ⟨hw.1,hw.2.1,?_⟩
    intro i
    obtain ⟨hne,hm,hc,hl⟩ := hw.2.2 i
    refine ⟨hne,?_,hc,hl⟩
    rcases Finset.mem_union.mp hm with h | h
    · obtain ⟨d,_,heq⟩ := (mem_mapGraph _ E _).mp h
      rw [← heq] at hc
      obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hc
      cases hx
    · exact h
  · rintro ⟨w,hw⟩
    exact ⟨w.map Function.Embedding.inr,
      w.valid_map Function.Embedding.inr F _ (right_edge_mem E F) u hw⟩

theorem disjointUnion_fullRank_iff (E : Hypergraph V) (F : Hypergraph W) :
    FullRank (disjointUnion E F) ↔ FullRank E ∧ FullRank F := by
  constructor
  · intro h
    exact ⟨fun v => (fullRankAt_disjointUnion_inl_iff E F v).mp (h _),
      fun u => (fullRankAt_disjointUnion_inr_iff E F u).mp (h _)⟩
  · rintro ⟨he,hf⟩
    exact disjointUnion_fullRank E F he hf

/-- Inserting an embedded edge commutes with forming the union. -/
theorem disjointUnion_insert_left (E : Hypergraph V) (F : Hypergraph W)
    (e : Finset V) :
    disjointUnion (insert e E) F =
      insert (e.map Function.Embedding.inl) (disjointUnion E F) := by
  unfold disjointUnion mapGraph
  rw [Finset.map_insert,Finset.insert_union]
  rfl

theorem disjointUnion_insert_right (E : Hypergraph V) (F : Hypergraph W)
    (e : Finset W) :
    disjointUnion E (insert e F) =
      insert (e.map Function.Embedding.inr) (disjointUnion E F) := by
  unfold disjointUnion mapGraph
  rw [Finset.map_insert,Finset.union_insert]
  rfl

/-- Saturation of a disjoint union implies saturation of each summand.
The assumption that missing edges have size three ensures they are nonempty. -/
theorem disjointUnion_saturated_components (E : Hypergraph V) (F : Hypergraph W)
    (hs : BergeSixStarSaturated (disjointUnion E F)) :
    BergeSixStarSaturated E ∧ BergeSixStarSaturated F := by
  have hfreeE : ¬ HasBergeSixStar E := fun h =>
    hs.2.1 ((hasStar_disjointUnion_iff E F).mpr (Or.inl h))
  have hfreeF : ¬ HasBergeSixStar F := fun h =>
    hs.2.1 ((hasStar_disjointUnion_iff E F).mpr (Or.inr h))
  constructor
  · refine ⟨?_,hfreeE,?_⟩
    · intro e he
      have h := hs.1 _ (left_edge_mem E F e he)
      rwa [Finset.card_map] at h
    · intro e hc hm
      have hmissing : e.map Function.Embedding.inl ∉ disjointUnion E F := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · obtain ⟨d,hd,heq⟩ := (mem_mapGraph _ E _).mp h
          exact hm ((Finset.map_injective _ heq) ▸ hd)
        · obtain ⟨d,_,heq⟩ := (mem_mapGraph _ F _).mp h
          obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
          have h' : Sum.inl v ∈ d.map (Function.Embedding.inr : W ↪ V ⊕ W) := by
            rw [heq]
            exact Finset.mem_map_of_mem _ hv
          obtain ⟨x,_,hx⟩ := Finset.mem_map.mp h'
          cases hx
      have hstar := hs.2.2 _ (by rwa [Finset.card_map]) hmissing
      rw [← disjointUnion_insert_left] at hstar
      exact ((hasStar_disjointUnion_iff (insert e E) F).mp hstar).resolve_right hfreeF
  · refine ⟨?_,hfreeF,?_⟩
    · intro e he
      have h := hs.1 _ (right_edge_mem E F e he)
      rwa [Finset.card_map] at h
    · intro e hc hm
      have hmissing : e.map Function.Embedding.inr ∉ disjointUnion E F := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · obtain ⟨d,_,heq⟩ := (mem_mapGraph _ E _).mp h
          obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
          have h' : Sum.inr v ∈ d.map (Function.Embedding.inl : V ↪ V ⊕ W) := by
            rw [heq]
            exact Finset.mem_map_of_mem _ hv
          obtain ⟨x,_,hx⟩ := Finset.mem_map.mp h'
          cases hx
        · obtain ⟨d,hd,heq⟩ := (mem_mapGraph _ F _).mp h
          exact hm ((Finset.map_injective _ heq) ▸ hd)
      have hstar := hs.2.2 _ (by rwa [Finset.card_map]) hmissing
      rw [← disjointUnion_insert_right] at hstar
      exact ((hasStar_disjointUnion_iff E (insert e F)).mp hstar).resolve_left hfreeE

section Finite

variable [Fintype V] [Fintype W]

/-- Actual deficiency, not a chosen superset of uncertified vertices. -/
noncomputable def deficientVertices (E : Hypergraph V) : Finset V := by
  classical
  exact Finset.univ.filter fun v => ¬ FullRankAt E v

noncomputable def deficientCount (E : Hypergraph V) : ℕ :=
  (deficientVertices E).card

@[simp] theorem mem_deficientVertices (E : Hypergraph V) (v : V) :
    v ∈ deficientVertices E ↔ ¬ FullRankAt E v := by
  classical
  simp [deficientVertices]

theorem fullRank_iff_deficientCount_zero (E : Hypergraph V) :
    FullRank E ↔ deficientCount E = 0 := by
  classical
  constructor
  · intro h
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro v hv
    exact (mem_deficientVertices E v).mp hv (h v)
  · intro h v
    by_contra hn
    have hv := (mem_deficientVertices E v).mpr hn
    have he : deficientVertices E = ∅ := Finset.card_eq_zero.mp h
    rw [he] at hv
    exact Finset.not_mem_empty _ hv

/-- The actual deficient sets are disjointly summed. -/
theorem deficientVertices_disjointUnion (E : Hypergraph V) (F : Hypergraph W) :
    deficientVertices (disjointUnion E F) =
      (deficientVertices E).disjSum (deficientVertices F) := by
  ext x
  cases x with
  | inl v =>
    rw [Finset.inl_mem_disjSum,mem_deficientVertices,mem_deficientVertices,
      fullRankAt_disjointUnion_inl_iff]
  | inr u =>
    rw [Finset.inr_mem_disjSum,mem_deficientVertices,mem_deficientVertices,
      fullRankAt_disjointUnion_inr_iff]

theorem deficientCount_disjointUnion (E : Hypergraph V) (F : Hypergraph W) :
    deficientCount (disjointUnion E F) = deficientCount E + deficientCount F := by
  unfold deficientCount
  rw [deficientVertices_disjointUnion,Finset.card_disjSum]

/-- The elementary finite-set equivalence underlying the binary criterion. -/
theorem no_mixed_deficient_triple_iff_counts (D : Finset V) (C : Finset W) :
    (¬ ∃ e : Finset (V ⊕ W), e.card = 3 ∧ e ⊆ D.disjSum C ∧
      (∃ v : V, Sum.inl v ∈ e) ∧ (∃ u : W, Sum.inr u ∈ e)) ↔
      D.card = 0 ∨ C.card = 0 ∨ D.card+C.card ≤ 2 := by
  classical
  constructor
  · intro hn
    by_contra hc
    have hD : 0 < D.card := by omega
    have hC : 0 < C.card := by omega
    have ht : 3 ≤ D.card+C.card := by omega
    apply hn
    by_cases h : 1 < D.card
    · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp h
      obtain ⟨c,hc⟩ := Finset.card_pos.mp hC
      let e : Finset (V ⊕ W) := {Sum.inl a,Sum.inl b,Sum.inr c}
      refine ⟨e,Finset.card_eq_three.mpr ⟨Sum.inl a,Sum.inl b,Sum.inr c,
        by simpa using hab,by simp,by simp,rfl⟩,?_,⟨a,by simp [e]⟩,⟨c,by simp [e]⟩⟩
      exact Finset.insert_subset (Finset.inl_mem_disjSum.mpr ha)
        (Finset.insert_subset (Finset.inl_mem_disjSum.mpr hb)
          (Finset.singleton_subset_iff.mpr (Finset.inr_mem_disjSum.mpr hc)))
    · obtain ⟨a,ha⟩ := Finset.card_pos.mp hD
      obtain ⟨b,hb,c,hc,hbc⟩ := Finset.one_lt_card.mp (show 1 < C.card by omega)
      let e : Finset (V ⊕ W) := {Sum.inl a,Sum.inr b,Sum.inr c}
      refine ⟨e,Finset.card_eq_three.mpr ⟨Sum.inl a,Sum.inr b,Sum.inr c,
        by simp,by simp,by simpa using hbc,rfl⟩,?_,⟨a,by simp [e]⟩,⟨b,by simp [e]⟩⟩
      exact Finset.insert_subset (Finset.inl_mem_disjSum.mpr ha)
        (Finset.insert_subset (Finset.inr_mem_disjSum.mpr hb)
          (Finset.singleton_subset_iff.mpr (Finset.inr_mem_disjSum.mpr hc)))
  · rintro (h | h | h) ⟨e,he,hsub,⟨v,hv⟩,⟨u,hu⟩⟩
    · have hm := Finset.inl_mem_disjSum.mp (hsub hv)
      rw [Finset.card_eq_zero.mp h] at hm
      exact Finset.not_mem_empty _ hm
    · have hm := Finset.inr_mem_disjSum.mp (hsub hu)
      rw [Finset.card_eq_zero.mp h] at hm
      exact Finset.not_mem_empty _ hm
    · have hh := Finset.card_le_card hsub
      rw [he,Finset.card_disjSum] at hh
      omega

/-- Exact numerical criterion: one side has no deficient vertices, or
the two sides together have at most two. No condition of rank completeness
is imposed on either side separately. -/
theorem disjointUnion_saturated_iff_counts (E : Hypergraph V) (F : Hypergraph W)
    (hE : BergeSixStarSaturated E) (hF : BergeSixStarSaturated F) :
    BergeSixStarSaturated (disjointUnion E F) ↔
      deficientCount E = 0 ∨ deficientCount F = 0 ∨
        deficientCount E + deficientCount F ≤ 2 := by
  classical
  rw [disjointUnion_saturated_iff_mixed E F hE hF]
  unfold deficientCount
  rw [← no_mixed_deficient_triple_iff_counts]
  constructor
  · rintro h ⟨e,hc,hsub,hl,hr⟩
    obtain ⟨x,hx,hfull⟩ := h e hc hl hr
    have hmem : x ∈ deficientVertices (disjointUnion E F) := by
      rw [deficientVertices_disjointUnion]
      exact hsub hx
    exact (mem_deficientVertices _ x).mp hmem hfull
  · intro h e hc hl hr
    by_cases hn : ∃ x ∈ e, FullRankAt (disjointUnion E F) x
    · exact hn
    exfalso
    apply h
    refine ⟨e,hc,?_,hl,hr⟩
    rw [← deficientVertices_disjointUnion]
    intro x hx
    exact (mem_deficientVertices _ x).mpr (fun hfull => hn ⟨x,hx,hfull⟩)

/-- Equivalently, both components may have deficiencies only when each
has precisely one deficient vertex. -/
theorem disjointUnion_saturated_iff_count_cases (E : Hypergraph V) (F : Hypergraph W)
    (hE : BergeSixStarSaturated E) (hF : BergeSixStarSaturated F) :
    BergeSixStarSaturated (disjointUnion E F) ↔
      deficientCount E = 0 ∨ deficientCount F = 0 ∨
        (deficientCount E = 1 ∧ deficientCount F = 1) := by
  rw [disjointUnion_saturated_iff_counts E F hE hF]
  omega

/-- Complete characterization without initially assuming the summands saturated. -/
theorem disjointUnion_saturated_iff_components_counts (E : Hypergraph V) (F : Hypergraph W) :
    BergeSixStarSaturated (disjointUnion E F) ↔
      BergeSixStarSaturated E ∧ BergeSixStarSaturated F ∧
        (deficientCount E = 0 ∨ deficientCount F = 0 ∨
          deficientCount E + deficientCount F ≤ 2) := by
  constructor
  · intro hs
    obtain ⟨hE,hF⟩ := disjointUnion_saturated_components E F hs
    exact ⟨hE,hF,(disjointUnion_saturated_iff_counts E F hE hF).mp hs⟩
  · rintro ⟨hE,hF,hc⟩
    exact (disjointUnion_saturated_iff_counts E F hE hF).mpr hc

end Finite

#print axioms FiveWitness.valid_pull
#print axioms fullRankAt_mapGraph_iff
#print axioms fullRankAt_disjointUnion_inl_iff
#print axioms fullRankAt_disjointUnion_inr_iff
#print axioms disjointUnion_fullRank_iff
#print axioms deficientVertices_disjointUnion
#print axioms deficientCount_disjointUnion
#print axioms no_mixed_deficient_triple_iff_counts
#print axioms disjointUnion_saturated_iff_counts
#print axioms disjointUnion_saturated_iff_count_cases
#print axioms disjointUnion_saturated_components
#print axioms disjointUnion_saturated_iff_components_counts

end CampaignII.Berge.Padding
