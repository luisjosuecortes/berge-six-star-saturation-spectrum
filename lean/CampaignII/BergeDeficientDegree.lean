import CampaignII.BergeIncidenceCover
import CampaignII.BergeUnionCounts

/-! A deficient vertex has no literal five-witness. Finite Hall gives a
center-local incidence cover of size at most four and hence at most six
incident triples. No saturation or six-star-freeness is needed. -/

namespace CampaignII.Berge.Padding
open Finset
variable {V : Type*} [DecidableEq V]

/-- The precise four-element incidence cover for a deficient center. -/
theorem deficient_incidence_cover_exists (E : Hypergraph V) (v : V)
    (hd : ¬ FullRankAt E v) :
    ∃ S : Finset V, ∃ T : Hypergraph V,
      v ∉ S ∧ T ⊆ incident E v ∧ S.card + T.card ≤ 4 ∧
      ∀ e ∈ incident E v, e ∉ T → e.erase v ⊆ S := by
  classical
  let L := incident E v
  let d := L.card
  by_cases hsmall : d ≤ 4
  · refine ⟨∅, L, by simp, subset_rfl, ?_, ?_⟩
    · simpa [d] using hsmall
    · intro e he hne
      exact False.elim (hne he)
  have hd5 : 5 ≤ d := by omega
  let t : L → Finset (V ⊕ Fin (d-5)) :=
    fun i => (i.val.erase v).disjSum Finset.univ
  have hno : ¬ ∃ f : L → V ⊕ Fin (d-5),
      Function.Injective f ∧ ∀ i, f i ∈ t i := by
    rintro ⟨f, hf, hft⟩
    let R : Finset L := Finset.univ.filter (fun i => ∃ u : V, f i = Sum.inl u)
    let Q : Finset L := Finset.univ \ R
    have hQ : Q.card ≤ d-5 := by
      let U : Finset (V ⊕ Fin (d-5)) :=
        (Finset.univ : Finset (Fin (d-5))).map Function.Embedding.inr
      have hmem : ∀ i ∈ Q, f i ∈ U := by
        intro i hi
        have hiR := (Finset.mem_sdiff.mp hi).2
        cases heq : f i with
        | inl u => exact False.elim (hiR (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨u, heq⟩⟩))
        | inr z =>
          exact Finset.mem_map.mpr ⟨z,Finset.mem_univ _,rfl⟩
      have hc := Finset.card_le_card_of_injOn f hmem
        (fun i _ j _ h => hf h)
      simpa [U] using hc
    have hsum : Q.card + R.card = d := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
      simpa [Q, d, Fintype.card_coe] using h
    have hR : 5 ≤ R.card := by omega
    let g : Fin 5 → L := fun i =>
      (R.equivFin.symm ⟨i.val, lt_of_lt_of_le i.isLt hR⟩).val
    have hgR : ∀ i, g i ∈ R := fun i =>
      (R.equivFin.symm ⟨i.val, lt_of_lt_of_le i.isLt hR⟩).property
    have hg : Function.Injective g := by
      intro i j hij
      have heq := R.equivFin.symm.injective (Subtype.ext hij)
      exact Fin.ext (congrArg (fun z : Fin R.card => z.val) heq)
    have hl (i : Fin 5) : ∃ u : V, f (g i) = Sum.inl u :=
      (Finset.mem_filter.mp (hgR i)).2
    let leaf : Fin 5 → V := fun i => Classical.choose (hl i)
    have hleaf (i : Fin 5) : f (g i) = Sum.inl (leaf i) :=
      Classical.choose_spec (hl i)
    have hleafmem (i : Fin 5) : leaf i ∈ (g i).val.erase v := by
      have h := hft (g i)
      rw [hleaf i] at h
      exact Finset.inl_mem_disjSum.mp h
    apply hd
    refine ⟨⟨leaf,fun i => (g i).val⟩, ?_, ?_, ?_⟩
    · intro i j hij
      change leaf i = leaf j at hij
      apply hg (hf _)
      rw [hleaf i, hleaf j, hij]
    · intro i j hij
      exact hg (Subtype.ext hij)
    · intro i
      have hi := Finset.mem_filter.mp (g i).property
      have hj := Finset.mem_erase.mp (hleafmem i)
      exact ⟨hj.1,hi.1,hi.2,hj.2⟩
  have hHall : ¬ ∀ s : Finset L, s.card ≤ (s.biUnion t).card := by
    intro h
    exact hno ((CampaignII.FiniteHall.all_card_le_biUnion_card_iff_existsInjective' t).mp h)
  push_neg at hHall
  obtain ⟨s,hs⟩ := hHall
  have hsn : s.Nonempty := by
    apply Finset.card_pos.mp
    omega
  let S : Finset V := s.biUnion (fun i => i.val.erase v)
  let T : Hypergraph V := L \ s.image Subtype.val
  have hUnion : s.biUnion t = S.disjSum (Finset.univ : Finset (Fin (d-5))) := by
    ext z
    cases z with
    | inl u => simp [t,S]
    | inr x =>
      constructor
      · intro _
        exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)
      · intro _
        obtain ⟨i,hi⟩ := hsn
        exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.inr_mem_disjSum.mpr
          (Finset.mem_univ _)⟩
  rw [hUnion, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin] at hs
  have himage : s.image Subtype.val ⊆ L := by
    intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact i.property
  have hsum : T.card+s.card=d := by
    have h := Finset.card_sdiff_add_card_eq_card himage
    rw [Finset.card_image_of_injective _ Subtype.coe_injective] at h
    exact h
  refine ⟨S,T,?_,Finset.sdiff_subset,by omega,?_⟩
  · intro hv
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_erase.mp hi).1 rfl
  · intro e he hne u hu
    have hm : e ∈ s.image Subtype.val := by
      by_cases hn : e ∈ s.image Subtype.val
      · exact hn
      · exact False.elim (hne (Finset.mem_sdiff.mpr ⟨he,hn⟩))
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_biUnion.mpr ⟨i,hi,hu⟩

/-- Any deficient center in a simple three-uniform hypergraph has degree at most six. -/
theorem deficient_degree_le_six (E : Hypergraph V) (hu : ThreeUniform E)
    (v : V) (hd : ¬ FullRankAt E v) : degree E v ≤ 6 := by
  obtain ⟨S,T,hv,hsub,hcost,hcover⟩ := deficient_incidence_cover_exists E v hd
  have hc : IncidenceCover E v S T := ⟨hv,hsub,by omega,hcover⟩
  have hdeg := degree_le_cover_bound E v hu S T hc
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases hcases with h | h | h | h | h <;>
    rw [h] at hdeg hcost <;> norm_num [Nat.choose] at hdeg <;> omega

/-- Degree at least seven already forces a literal five-witness. -/
theorem fullRankAt_of_degree_ge_seven (E : Hypergraph V) (hu : ThreeUniform E)
    (v : V) (h7 : 7 ≤ degree E v) : FullRankAt E v := by
  classical
  by_contra hn
  have h := deficient_degree_le_six E hu v hn
  omega

/-- The actual deficient set inherits the degree bound. -/
theorem mem_deficientVertices_degree_le_six [Fintype V]
    (E : Hypergraph V) (hu : ThreeUniform E) (v : V)
    (hv : v ∈ deficientVertices E) : degree E v ≤ 6 :=
  deficient_degree_le_six E hu v ((mem_deficientVertices E v).mp hv)

/-- A deficient center of degree at least five has exactly four shadow-neighbors. -/
theorem deficient_high_degree_shadow_four (E : Hypergraph V) (hu : ThreeUniform E)
    (v : V) (hd : ¬ FullRankAt E v) (h5 : 5 ≤ degree E v) :
    (shadowNeighbors E v).card = 4 := by
  obtain ⟨S,T,hv,hsub,hcost,hcover⟩ := deficient_incidence_cover_exists E v hd
  have hc : IncidenceCover E v S T := ⟨hv,hsub,by omega,hcover⟩
  have hdeg := degree_le_cover_bound E v hu S T hc
  have hS : S.card = 4 := by
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
    rcases hcases with h | h | h | h | h <;>
      rw [h] at hdeg hcost ⊢ <;> norm_num [Nat.choose] at hdeg <;> omega
  have hT : T = ∅ := Finset.card_eq_zero.mp (by omega)
  have hs : shadowNeighbors E v ⊆ S := by
    intro u hu'
    obtain ⟨e,he,hm⟩ := Finset.mem_biUnion.mp hu'
    exact hcover e he (by simp [hT]) hm
  have hle := Finset.card_le_card hs
  have hp := shadow_pair_bound E hu v
  by_contra hn
  have h3 : (shadowNeighbors E v).card ≤ 3 := by omega
  have hchoose := Nat.choose_le_choose 2 h3
  have h32 : Nat.choose 3 2 = 3 := by decide
  rw [h32] at hchoose
  omega

/-- A deficient degree-six center has the complete pair link on four neighbors. -/
theorem deficient_degree_six_complete_link (E : Hypergraph V) (hu : ThreeUniform E)
    (v : V) (hd : ¬ FullRankAt E v) (h6 : degree E v = 6) :
    (incident E v).image (fun e => e.erase v) =
      (shadowNeighbors E v).powersetCard 2 := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    apply Finset.mem_powersetCard.mpr
    refine ⟨fun u h => Finset.mem_biUnion.mpr ⟨e,he,h⟩, ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2,
      hu e (Finset.mem_filter.mp he).1]
  · have hinj : Set.InjOn (fun e : Finset V => e.erase v) ↑(incident E v) := by
      intro e he f hf' h
      have heq := congrArg (insert v) h
      rw [Finset.insert_erase (Finset.mem_filter.mp he).2,
        Finset.insert_erase (Finset.mem_filter.mp hf').2] at heq
      exact heq
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard,
      deficient_high_degree_shadow_four E hu v hd (by omega)]
    change Nat.choose 4 2 ≤ degree E v
    rw [h6]
    decide

#print axioms deficient_high_degree_shadow_four
#print axioms deficient_degree_six_complete_link
#print axioms deficient_incidence_cover_exists
#print axioms deficient_degree_le_six
#print axioms fullRankAt_of_degree_ge_seven
#print axioms mem_deficientVertices_degree_le_six
end CampaignII.Berge.Padding
