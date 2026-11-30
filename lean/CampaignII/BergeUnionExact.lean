import CampaignII.BergeDeficientPadding

/-! Necessity of a full center for a successful insertion, and exact
saturation criterion for a union, expressed on its actual mixed triples. -/
namespace CampaignII.Berge.Padding
open Finset
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem insertion_has_full_center (E : Hypergraph V) (e : Finset V)
    (hf : ¬ HasBergeSixStar E)
    (hs : HasBergeSixStar (insert e E)) :
    ∃ v ∈ e, FullRankAt E v := by
  classical
  obtain ⟨w, hl, he, hw⟩ := hs
  have hex : ∃ i, w.edge i = e := by
    by_contra hn
    apply hf
    refine ⟨w, hl, he, ?_⟩
    intro i
    obtain ⟨hni, hmi, hci, hui⟩ := hw i
    exact ⟨hni, (Finset.mem_insert.mp hmi).resolve_left
      (fun hi => hn ⟨i, hi⟩), hci, hui⟩
  obtain ⟨i, hi⟩ := hex
  refine ⟨w.center, hi ▸ (hw i).2.2.1, ?_⟩
  let f : Fin 5 → Fin 6 := i.succAbove
  refine ⟨⟨fun j => w.leaf (f j), fun j => w.edge (f j)⟩, ?_⟩
  have hfi : Function.Injective f := Fin.succAbove_right_injective
  refine ⟨fun j k h => hfi (hl _ _ h), fun j k h => hfi (he _ _ h), ?_⟩
  intro j
  obtain ⟨hn, hm, hc, hu⟩ := hw (f j)
  refine ⟨hn, (Finset.mem_insert.mp hm).resolve_left ?_, hc, hu⟩
  intro h
  exact (Fin.succAbove_ne i j) (he _ _ (h.trans hi.symm))

/-- Two vertices of opposite summands cannot lie in an old union edge. -/
theorem union_no_cross_pair (E : Hypergraph V) (F : Hypergraph W)
    (v : V) (u : W) (e : Finset (V ⊕ W))
    (he : e ∈ disjointUnion E F) (hv : Sum.inl v ∈ e)
    (hu : Sum.inr u ∈ e) : False := by
  rcases Finset.mem_union.mp he with h | h
  · obtain ⟨d, _, rfl⟩ := (mem_mapGraph _ _ _).mp h
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hu
    cases hx
  · obtain ⟨d, _, rfl⟩ := (mem_mapGraph _ _ _).mp h
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hv
    cases hx

/-- Exact criterion on mixed triples, using literal five-matchings in the union.
There is no bound on the total number of deficient vertices in one summand. -/
theorem disjointUnion_saturated_iff_mixed (E : Hypergraph V) (F : Hypergraph W)
    (hE : BergeSixStarSaturated E) (hF : BergeSixStarSaturated F) :
    BergeSixStarSaturated (disjointUnion E F) ↔
      ∀ e : Finset (V ⊕ W), e.card = 3 →
        (∃ v : V, Sum.inl v ∈ e) → (∃ u : W, Sum.inr u ∈ e) →
        ∃ x ∈ e, FullRankAt (disjointUnion E F) x := by
  classical
  constructor
  · intro hs e hc ⟨v,hv⟩ ⟨u,hu⟩
    have hm : e ∉ disjointUnion E F :=
      fun he => union_no_cross_pair E F v u e he hv hu
    exact insertion_has_full_center _ e hs.2.1 (hs.2.2 e hc hm)
  · intro h
    refine ⟨disjointUnion_uniform E F hE.1 hF.1,
      disjointUnion_free E F hE.2.1 hF.2.1, ?_⟩
    intro e hc hm
    by_cases hl : ∃ v : V, Sum.inl v ∈ e
    · by_cases hr : ∃ u : W, Sum.inr u ∈ e
      · obtain ⟨v,hv⟩ := hl
        obtain ⟨u,hu⟩ := hr
        obtain ⟨x,hx,w,hw⟩ := h e hc ⟨v,hv⟩ ⟨u,hu⟩
        cases x with
        | inl x =>
          apply extend_five _ (Sum.inl x) (Sum.inr u) e w hw
          · intro h; cases h
          · intro i hi
            exact union_no_cross_pair E F x u (w.edge i)
              (hw.2.2 i).2.1 (hw.2.2 i).2.2.1 (hi ▸ (hw.2.2 i).2.2.2)
          · exact hm
          · exact hx
          · exact hu
        | inr x =>
          apply extend_five _ (Sum.inr x) (Sum.inl v) e w hw
          · intro h; cases h
          · intro i hi
            exact union_no_cross_pair E F v x (w.edge i)
              (hw.2.2 i).2.1 (hi ▸ (hw.2.2 i).2.2.2) (hw.2.2 i).2.2.1
          · exact hm
          · exact hx
          · exact hv
      · have heq : e.toLeft.map (Function.Embedding.inl : V ↪ V ⊕ W) = e := by
          ext x
          cases x with
          | inl v => exact (Finset.mem_map' _).trans Finset.mem_toLeft
          | inr u =>
            constructor
            · intro hu
              obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hu
              cases ha
            · intro hu
              exact False.elim (hr ⟨u,hu⟩)
        have hcard : e.toLeft.card = 3 := by
          rw [← Finset.card_map (Function.Embedding.inl : V ↪ V ⊕ W),heq,hc]
        have hmissing : e.toLeft ∉ E := by
          intro hh
          exact hm (heq ▸ left_edge_mem E F _ hh)
        apply hasStar_map Function.Embedding.inl (insert e.toLeft E) _
          ?_ (hE.2.2 _ hcard hmissing)
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd
        · rw [heq]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (left_edge_mem E F _ hd)
    · have heq : e.toRight.map (Function.Embedding.inr : W ↪ V ⊕ W) = e := by
        ext x
        cases x with
        | inr u => exact (Finset.mem_map' _).trans Finset.mem_toRight
        | inl v =>
          constructor
          · intro hv
            obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hv
            cases ha
          · intro hv
            exact False.elim (hl ⟨v,hv⟩)
      have hcard : e.toRight.card = 3 := by
        rw [← Finset.card_map (Function.Embedding.inr : W ↪ V ⊕ W),heq,hc]
      have hmissing : e.toRight ∉ F := by
        intro hh
        exact hm (heq ▸ right_edge_mem E F _ hh)
      apply hasStar_map Function.Embedding.inr (insert e.toRight F) _
        ?_ (hF.2.2 _ hcard hmissing)
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · rw [heq]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (right_edge_mem E F _ hd)

end CampaignII.Berge.Padding
#print axioms CampaignII.Berge.Padding.insertion_has_full_center

#print axioms CampaignII.Berge.Padding.disjointUnion_saturated_iff_mixed
