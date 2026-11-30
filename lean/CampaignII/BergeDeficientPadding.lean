import CampaignII.BergeBlockCertificate
import CampaignII.BergePositiveBridge

/-! Saturation and disjoint unions with at most two exceptional vertices.
This handles the upper gadgets whose ports are not all full rank. -/

namespace CampaignII.Berge.BlockCertificate

open Padding Finset

variable {V B W : Type*} [DecidableEq V] [DecidableEq W]

def FullExcept (E : Hypergraph V) (D : Finset V) : Prop :=
  ∀ v, v ∉ D → FullRankAt E v

theorem exists_outside_small_set (e D : Finset V) (hc : e.card = 3)
    (hD : D.card ≤ 2) : ∃ v ∈ e, v ∉ D := by
  classical
  by_contra h
  have hsub : e ⊆ D := by
    intro v hv
    by_contra hn
    exact h ⟨v,hv,hn⟩
  have hh := Finset.card_le_card hsub
  omega

/-- The same local checker remains sound when at most two vertices lack
a full five-witness. Every mixed triple has a full center. -/
theorem saturated_of_local_except (E : Hypergraph V) (block : V → B)
    (D : Finset V) (hD : D.card ≤ 2)
    (huniform : ThreeUniform E) (hfree : ¬ HasBergeSixStar E)
    (hfull : FullExcept E D) (hU : CrossUnique E block)
    (hT : CrossThird E block)
    (hinside : ∀ e : Finset V, e.card = 3 → e ∉ E →
      (∀ v ∈ e, ∀ u ∈ e, block v = block u) →
      HasBergeSixStar (insert e E)) :
    BergeSixStarSaturated E := by
  classical
  refine ⟨huniform,hfree,?_⟩
  intro e hc hm
  by_cases hsame : ∀ v ∈ e, ∀ u ∈ e, block v = block u
  · exact hinside e hc hm hsame
  · obtain ⟨v,hv,hvn⟩ := exists_outside_small_set e D hc hD
    have hu : ∃ u ∈ e, block v ≠ block u := by
      by_contra h
      apply hsame
      intro x hx y hy
      have heq (z : V) (hz : z ∈ e) : block v = block z := by
        by_contra hn
        exact h ⟨z,hz,hn⟩
      exact (heq x hx).symm.trans (heq y hy)
    obtain ⟨u,hu,hbu⟩ := hu
    obtain ⟨w,hw,ha⟩ := avoid_cross_leaf E block hU hT v u hbu (hfull v hvn)
    exact extend_five E v u e w hw (fun h => hbu (congrArg block h.symm))
      ha hm hv hu

theorem fullExcept_disjointUnion (E : Hypergraph V) (F : Hypergraph W)
    (D : Finset V) (C : Finset W)
    (hE : FullExcept E D) (hF : FullExcept F C) :
    FullExcept (disjointUnion E F) (D.disjSum C) := by
  intro v hv
  cases v with
  | inl v =>
    obtain ⟨w,hw⟩ := hE v (fun h => hv (Finset.inl_mem_disjSum.mpr h))
    exact ⟨w.map Function.Embedding.inl,
      w.valid_map Function.Embedding.inl E _ (left_edge_mem E F) v hw⟩
  | inr v =>
    obtain ⟨w,hw⟩ := hF v (fun h => hv (Finset.inr_mem_disjSum.mpr h))
    exact ⟨w.map Function.Embedding.inr,
      w.valid_map Function.Embedding.inr F _ (right_edge_mem E F) v hw⟩

private theorem inl_not_inr (v : V) (e : Finset W) :
    Sum.inl v ∉ e.map (Function.Embedding.inr : W ↪ V ⊕ W) := by
  intro h
  obtain ⟨u,_,hu⟩ := Finset.mem_map.mp h
  cases hu

private theorem inr_not_inl (v : W) (e : Finset V) :
    Sum.inr v ∉ e.map (Function.Embedding.inl : V ↪ V ⊕ W) := by
  intro h
  obtain ⟨u,_,hu⟩ := Finset.mem_map.mp h
  cases hu

/-- A union of two saturated graphs with at most two designated exceptional
vertices in total is saturated. This uses their existing saturation theorems,
not a recheck of their internal missing-triple certificates. -/
theorem disjointUnion_saturated_except (E : Hypergraph V) (F : Hypergraph W)
    (D : Finset V) (C : Finset W)
    (hE : BergeSixStarSaturated E) (hF : BergeSixStarSaturated F)
    (hER : FullExcept E D) (hFR : FullExcept F C) (hDC : D.card+C.card ≤ 2) :
    BergeSixStarSaturated (disjointUnion E F) := by
  classical
  refine ⟨disjointUnion_uniform E F hE.1 hF.1,
    disjointUnion_free E F hE.2.1 hF.2.1,?_⟩
  intro e hc hm
  by_cases hl : ∃ v : V, Sum.inl v ∈ e
  · by_cases hr : ∃ u : W, Sum.inr u ∈ e
    · obtain ⟨v,hv⟩ := hl
      obtain ⟨u,hu⟩ := hr
      obtain ⟨x,hx,hxD⟩ := exists_outside_small_set e (D.disjSum C) hc
        (by rw [Finset.card_disjSum]; exact hDC)
      cases x with
      | inl x =>
        obtain ⟨w,hw⟩ := hER x (fun h => hxD (Finset.inl_mem_disjSum.mpr h))
        have hw' := w.valid_map Function.Embedding.inl E (disjointUnion E F)
          (left_edge_mem E F) x hw
        apply extend_five (disjointUnion E F) (Sum.inl x) (Sum.inr u) e
          (w.map Function.Embedding.inl) hw'
        · intro h; cases h
        · intro i h
          change Sum.inr u = Sum.inl (w.leaf i) at h
          cases h
        · exact hm
        · exact hx
        · exact hu
      | inr x =>
        exact insert_cross_star E F v x e
          (hFR x (fun h => hxD (Finset.inr_mem_disjSum.mpr h))) hv hx hm
    · have heq : e.toLeft.map (Function.Embedding.inl : V ↪ V ⊕ W) = e := by
        ext x
        cases x with
        | inl v => exact (Finset.mem_map' _).trans Finset.mem_toLeft
        | inr u =>
          exact iff_of_false (inr_not_inl u e.toLeft) (fun hu => hr ⟨u,hu⟩)
      have hcard : e.toLeft.card = 3 := by
        rw [← Finset.card_map (Function.Embedding.inl : V ↪ V ⊕ W),heq,hc]
      have hmissing : e.toLeft ∉ E := by
        intro h
        apply hm
        rw [← heq]
        exact left_edge_mem E F _ h
      apply hasStar_map Function.Embedding.inl (insert e.toLeft E) _
        ?_ (hE.2.2 _ hcard hmissing)
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · rw [heq]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (left_edge_mem E F _ hd)
  · have heq : e.toRight.map (Function.Embedding.inr : W ↪ V ⊕ W) = e := by
      ext x
      cases x with
      | inl v =>
        exact iff_of_false (inl_not_inr v e.toRight) (fun hv => hl ⟨v,hv⟩)
      | inr u => exact (Finset.mem_map' _).trans Finset.mem_toRight
    have hcard : e.toRight.card = 3 := by
      rw [← Finset.card_map (Function.Embedding.inr : W ↪ V ⊕ W),heq,hc]
    have hmissing : e.toRight ∉ F := by
      intro h
      apply hm
      rw [← heq]
      exact right_edge_mem E F _ h
    apply hasStar_map Function.Embedding.inr (insert e.toRight F) _
      ?_ (hF.2.2 _ hcard hmissing)
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · rw [heq]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (right_edge_mem E F _ hd)

theorem mapGraph_equiv_fullExcept (f : V ≃ W) (E : Hypergraph V)
    (D : Finset V) (h : FullExcept E D) :
    FullExcept (mapGraph f.toEmbedding E) (D.map f.toEmbedding) := by
  intro v hv
  have hn : f.symm v ∉ D := by
    intro hm
    apply hv
    have hh := Finset.mem_map_of_mem f.toEmbedding hm
    simpa using hh
  obtain ⟨w,hw⟩ := h (f.symm v) hn
  refine ⟨w.map f.toEmbedding,?_⟩
  have hh := w.valid_map f.toEmbedding E _ (mapGraph_mem_of_mem _ E)
    (f.symm v) hw
  simpa using hh

#print axioms saturated_of_local_except
#print axioms disjointUnion_saturated_except

end CampaignII.Berge.BlockCertificate

namespace CampaignII.Berge.Positive

open Padding BlockCertificate

/-- A saturated realization with at most k vertices not certified full. -/
def ExceptRealized (q m k : ℕ) : Prop :=
  ∃ (E : Hypergraph (Fin (6*q))) (D : Finset (Fin (6*q))),
    BergeSixStarSaturated E ∧ E.card = m ∧ D.card ≤ k ∧ FullExcept E D

theorem except_realized_to_realized {q m k : ℕ} (h : ExceptRealized q m k) :
    Realized q m := by
  obtain ⟨E,_,hs,hc,_,_⟩ := h
  exact ⟨E,hs,hc⟩

theorem full_to_except_realized {q m : ℕ} (h : FullRealized q m) :
    ExceptRealized q m 0 := by
  obtain ⟨E,hs,hr,hc⟩ := h
  exact ⟨E,∅,hs,hc,by simp,fun v _ => hr v⟩

theorem except_realized_add {q r m k a b : ℕ}
    (hE : ExceptRealized q m a) (hF : ExceptRealized r k b)
    (hab : a+b ≤ 2) : ExceptRealized (q+r) (m+k) (a+b) := by
  obtain ⟨E,D,hE,hEc,hD,hER⟩ := hE
  obtain ⟨F,C,hF,hFc,hC,hFR⟩ := hF
  let f := sumEquiv q r
  refine ⟨mapGraph f.toEmbedding (disjointUnion E F),
    (D.disjSum C).map f.toEmbedding,?_,?_,?_,?_⟩
  · exact mapGraph_equiv_saturated f _
      (disjointUnion_saturated_except E F D C hE hF hER hFR (by omega))
  · rw [mapGraph_card,disjointUnion_card E F hE.1,hEc,hFc]
  · rw [Finset.card_map,Finset.card_disjSum]
    omega
  · exact mapGraph_equiv_fullExcept f _ _ (fullExcept_disjointUnion E F D C hER hFR)

#print axioms except_realized_add
end CampaignII.Berge.Positive
