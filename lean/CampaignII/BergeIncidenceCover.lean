import CampaignII.BergeLowerBound
import CampaignII.FiniteHall
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A general incidence cover of size at most five for a six-star-free
hypergraph, derived from the finite Hall theorem by adding dummy leaves.
This gives the local structural bounds without assuming graph matching
or a cover as a hypothesis. -/

namespace CampaignII.Berge
open Finset
variable {V : Type*} [DecidableEq V]

/-- The center-local incidence cover used for the degree bound. -/
def IncidenceCover (E : Hypergraph V) (v : V)
    (S : Finset V) (T : Hypergraph V) : Prop :=
  v ∉ S ∧ T ⊆ incident E v ∧ S.card + T.card ≤ 5 ∧
    ∀ e ∈ incident E v, e ∉ T → e.erase v ⊆ S

theorem incidence_cover_exists (E : Hypergraph V) (v : V)
    (hfree : ¬ HasBergeSixStar E) :
    ∃ S : Finset V, ∃ T : Hypergraph V, IncidenceCover E v S T := by
  classical
  let L := incident E v
  let d := L.card
  by_cases hd : d ≤ 5
  · exact ⟨∅, L, by
      refine ⟨by simp, subset_rfl, ?_, ?_⟩
      · simpa [d] using hd
      · intro e he hne
        exact False.elim (hne he)⟩
  have hd6 : 6 ≤ d := by omega
  let t : L → Finset (V ⊕ Fin (d-6)) :=
    fun i => (i.val.erase v).disjSum Finset.univ
  have hno : ¬ ∃ f : L → V ⊕ Fin (d-6),
      Function.Injective f ∧ ∀ i, f i ∈ t i := by
    rintro ⟨f, hf, hft⟩
    let R : Finset L := Finset.univ.filter (fun i => ∃ u : V, f i = Sum.inl u)
    let Q : Finset L := Finset.univ \ R
    have hQ : Q.card ≤ d-6 := by
      let U : Finset (V ⊕ Fin (d-6)) :=
        (Finset.univ : Finset (Fin (d-6))).map Function.Embedding.inr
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
    have hR : 6 ≤ R.card := by omega
    let g : Fin 6 → L := fun i =>
      (R.equivFin.symm ⟨i.val, lt_of_lt_of_le i.isLt hR⟩).val
    have hgR : ∀ i, g i ∈ R := fun i =>
      (R.equivFin.symm ⟨i.val, lt_of_lt_of_le i.isLt hR⟩).property
    have hg : Function.Injective g := by
      intro i j hij
      have heq := R.equivFin.symm.injective (Subtype.ext hij)
      exact Fin.ext (congrArg (fun z : Fin R.card => z.val) heq)
    have hl (i : Fin 6) : ∃ u : V, f (g i) = Sum.inl u :=
      (Finset.mem_filter.mp (hgR i)).2
    let leaf : Fin 6 → V := fun i => Classical.choose (hl i)
    have hleaf (i : Fin 6) : f (g i) = Sum.inl (leaf i) :=
      Classical.choose_spec (hl i)
    have hleafmem (i : Fin 6) : leaf i ∈ (g i).val.erase v := by
      have h := hft (g i)
      rw [hleaf i] at h
      exact Finset.inl_mem_disjSum.mp h
    apply hfree
    refine ⟨⟨v,leaf,fun i => (g i).val⟩, ?_, ?_, ?_⟩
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
  have hUnion : s.biUnion t = S.disjSum (Finset.univ : Finset (Fin (d-6))) := by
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

/-- If all edges of a center-local family are three-uniform and their other
two vertices belong to S, their number is bounded by choose |S| 2. -/
theorem incident_pair_bound (L : Hypergraph V) (v : V) (S : Finset V)
    (hunif : ThreeUniform L)
    (hv : ∀ e ∈ L, v ∈ e) (hs : ∀ e ∈ L, e.erase v ⊆ S) :
    L.card ≤ S.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun e => e.erase v)
  · intro e he
    apply Finset.mem_powersetCard.mpr
    refine ⟨hs e he, ?_⟩
    rw [Finset.card_erase_of_mem (hv e he), hunif e he]
  · intro e he f hf h
    have heq := congrArg (insert v) h
    rw [Finset.insert_erase (hv e he), Finset.insert_erase (hv f hf)] at heq
    exact heq

theorem degree_le_cover_bound (E : Hypergraph V) (v : V)
    (hu : ThreeUniform E) (S : Finset V) (T : Hypergraph V)
    (hc : IncidenceCover E v S T) :
    degree E v ≤ S.card.choose 2 + T.card := by
  let L := incident E v \ T
  have hm (e : Finset V) (he : e ∈ L) : e ∈ incident E v :=
    (Finset.mem_sdiff.mp he).1
  have hl := incident_pair_bound L v S
    (fun e he => hu e (Finset.mem_filter.mp (hm e he)).1)
    (fun e he => (Finset.mem_filter.mp (hm e he)).2)
    (fun e he => hc.2.2.2 e (hm e he) (Finset.mem_sdiff.mp he).2)
  have hsum : L.card + T.card = degree E v :=
    Finset.card_sdiff_add_card_eq_card hc.2.1
  omega

/-- In a six-star-free three-graph, every ordinary degree is at most ten. -/
theorem degree_le_ten (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬ HasBergeSixStar E) (v : V) : degree E v ≤ 10 := by
  obtain ⟨S,T,hc⟩ := incidence_cover_exists E v hf
  have hdeg := degree_le_cover_bound E v hu S T hc
  have hcost := hc.2.2.1
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨
      S.card = 4 ∨ S.card = 5 := by omega
  rcases hcases with h | h | h | h | h | h <;>
    rw [h] at hdeg hcost <;> norm_num [Nat.choose] at hdeg <;> omega

def shadowNeighbors (E : Hypergraph V) (v : V) : Finset V :=
  (incident E v).biUnion (fun e => e.erase v)

theorem mem_shadowNeighbors (E : Hypergraph V) (v u : V) :
    u ∈ shadowNeighbors E v ↔
      ∃ e ∈ E, v ∈ e ∧ u ∈ e ∧ u ≠ v := by
  unfold shadowNeighbors
  simp only [Finset.mem_biUnion, incident, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨e, ⟨he,hv⟩, hne,hu⟩
    exact ⟨e,he,hv,hu,hne⟩
  · rintro ⟨e,he,hv,hu,hne⟩
    exact ⟨e,⟨he,hv⟩,hne,hu⟩

theorem shadow_pair_bound (E : Hypergraph V) (hu : ThreeUniform E) (v : V) :
    degree E v ≤ (shadowNeighbors E v).card.choose 2 :=
  incident_pair_bound (incident E v) v (shadowNeighbors E v)
    (fun e he => hu e (Finset.mem_filter.mp he).1)
    (fun e he => (Finset.mem_filter.mp he).2)
    (fun e he u hu => Finset.mem_biUnion.mpr ⟨e,he,hu⟩)

/-- Degrees eight, nine, and ten force exactly five shadow-neighbors. -/
theorem high_degree_shadow_five (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬ HasBergeSixStar E) (v : V) (h8 : 8 ≤ degree E v) :
    (shadowNeighbors E v).card = 5 := by
  obtain ⟨S,T,hc⟩ := incidence_cover_exists E v hf
  have hdeg := degree_le_cover_bound E v hu S T hc
  have hcost := hc.2.2.1
  have hS : S.card = 5 := by
    have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 ∨
        S.card = 4 ∨ S.card = 5 := by omega
    rcases hcases with h | h | h | h | h | h <;>
      rw [h] at hdeg hcost ⊢ <;> norm_num [Nat.choose] at hdeg <;> omega
  have hT : T = ∅ := Finset.card_eq_zero.mp (by omega)
  have hsub : shadowNeighbors E v ⊆ S := by
    intro u hu'
    obtain ⟨e,he,hm⟩ := Finset.mem_biUnion.mp hu'
    exact hc.2.2.2 e he (by simp [hT]) hm
  have hle := Finset.card_le_card hsub
  have hp := shadow_pair_bound E hu v
  by_contra hn
  have h4 : (shadowNeighbors E v).card ≤ 4 := by omega
  have hchoose := Nat.choose_le_choose 2 h4
  have h42 : Nat.choose 4 2 = 6 := by decide
  rw [h42] at hchoose
  omega

/-- The links of degree-ten vertices are complete on their five neighbors.
Here a link is represented by its actual pairs, not an abstract graph. -/
theorem degree_ten_complete_link (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬ HasBergeSixStar E) (v : V) (h10 : degree E v = 10) :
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
      high_degree_shadow_five E hu hf v (by omega)]
    change Nat.choose 5 2 ≤ degree E v
    rw [h10]
    decide

section Finite
variable [Fintype V]
open scoped BigOperators

theorem degree_sum_eq_three_mul (E : Hypergraph V) (hu : ThreeUniform E) :
    (∑ v : V, degree E v) = 3*E.card := by
  classical
  calc
    _ = ∑ v : V, ∑ e ∈ E, if v ∈ e then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      rw [degree, incident, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ e ∈ E, ∑ v : V, if v ∈ e then 1 else 0 := Finset.sum_comm
    _ = ∑ _e ∈ E, (3:ℕ) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [← Finset.sum_filter]
      have h : Finset.univ.filter (fun v => v ∈ e) = e := by ext v; simp
      rw [h, ← Finset.card_eq_sum_ones, hu e he]
    _ = _ := by simp [Nat.mul_comm]

theorem six_divisible_upper (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬ HasBergeSixStar E) (q : ℕ) (hn : Fintype.card V = 6*q) :
    E.card ≤ 20*q := by
  have h := degree_sum_eq_three_mul E hu
  have hb : (∑ v : V, degree E v) ≤ ∑ _v : V, (10:ℕ) :=
    Finset.sum_le_sum fun v _ => degree_le_ten E hu hf v
  rw [h] at hb
  simp only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, hn] at hb
  omega

end Finite

#print axioms incidence_cover_exists
#print axioms degree_le_ten
#print axioms high_degree_shadow_five
#print axioms degree_ten_complete_link
#print axioms six_divisible_upper
end CampaignII.Berge
