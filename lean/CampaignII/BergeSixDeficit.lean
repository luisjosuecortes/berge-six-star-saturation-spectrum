import CampaignII.BergeSixDeficitAssembly
import CampaignII.BergeIsolation18
import CampaignII.BergeNineCodegree

/-! Unconditional exclusion of the first six positive edge deficits.
The abstract counting/parity assembly is discharged by literal incidence
lemmas. No numerical witness tables are needed. -/

namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- A low-degree vertex has at most four degree-nine shadow neighbors:
every such neighbor contributes at least three to its codegree sum. -/
theorem low_degree_nine_neighbor_bound (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E)
    (u : V) (h7 : degree E u ≤ 7) :
    ((shadowNeighbors E u).filter (fun v => degree E v = 9)).card ≤ 4 := by
  classical
  let Y := (shadowNeighbors E u).filter (fun v => degree E v = 9)
  have h3 : ∀ v ∈ Y, 3 ≤ codegree E u v := by
    intro v hv
    obtain ⟨hvN,h9⟩ := Finset.mem_filter.mp hv
    have h := degree_nine_codegree_ge_three E hu hf v u h9
      ((shadow_symmetric E u v).mp hvN)
    rw [codegree_symm E v u] at h
    exact h
  have hsum : 3*Y.card ≤ 2*degree E u := by
    calc
      _ = ∑ _v ∈ Y, (3:ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ Y, codegree E u v := Finset.sum_le_sum h3
      _ ≤ ∑ v ∈ shadowNeighbors E u, codegree E u v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
      _ = _ := codegree_sum_shadow E hu u
  change Y.card ≤ 4
  omega

/-- A codegree-one shadow neighbor cannot have degree eight or higher. -/
theorem codegree_one_neighbor_low (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E)
    (u v : V) (hv : v ∈ shadowNeighbors E u)
    (h1 : codegree E u v = 1) : degree E v ≤ 7 := by
  by_contra hn
  have h8 : 8 ≤ degree E v := by omega
  have h2 := codegree_ge_two_of_degree_ge_eight E hu hf v u h8
    ((shadow_symmetric E u v).mp hv)
  rw [codegree_symm E v u,h1] at h2
  omega

/-- At a wide degree-seven vertex, the two endpoints of the isolated
link pair are distinct low-degree shadow neighbors. -/
theorem degree_seven_wide_low_neighbors (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E)
    (u : V) (h7 : degree E u = 7)
    (hw : 6 ≤ (shadowNeighbors E u).card) :
    2 ≤ ((shadowNeighbors E u).filter (fun v => degree E v ≤ 7)).card := by
  obtain ⟨v,w,hne,hv,hw',hv1,hw1⟩ :=
    degree_seven_wide_two_codegree_one E hu hf u h7 hw
  let A := (shadowNeighbors E u).filter (fun v => degree E v ≤ 7)
  have hvA : v ∈ A :=
    Finset.mem_filter.mpr ⟨hv,codegree_one_neighbor_low E hu hf u v hv hv1⟩
  have hwA : w ∈ A :=
    Finset.mem_filter.mpr ⟨hw',codegree_one_neighbor_low E hu hf u w hw' hw1⟩
  have hsub : ({v,w}:Finset V) ⊆ A :=
    Finset.insert_subset hvA (Finset.singleton_subset_iff.mpr hwA)
  have hcard : ({v,w}:Finset V).card = 2 :=
    Finset.card_eq_two.mpr ⟨v,w,hne,rfl⟩
  have hc := Finset.card_le_card hsub
  rw [hcard] at hc
  exact hc

/-- The simple symmetric relation formed by codegree-four shadow pairs. -/
def CodegreeFourRel (E : Hypergraph V) (a b : V) : Prop :=
  b ∈ shadowNeighbors E a ∧ codegree E a b = 4

instance (E : Hypergraph V) : DecidableRel (CodegreeFourRel E) := by
  intro a b
  unfold CodegreeFourRel
  infer_instance

theorem codegreeFourRel_symm (E : Hypergraph V) (a b : V) :
    CodegreeFourRel E a b ↔ CodegreeFourRel E b a := by
  unfold CodegreeFourRel
  rw [shadow_symmetric E a b, codegree_symm E a b]

theorem codegreeFourRel_irrefl (E : Hypergraph V) (a : V) :
    ¬ CodegreeFourRel E a a := fun h => not_mem_own_shadow E a h.1

theorem codegreeFourRel_filter (E : Hypergraph V) (a : V) :
    (shadowNeighbors E a).filter (CodegreeFourRel E a) =
      (shadowNeighbors E a).filter (fun b => codegree E a b = 4) := by
  ext b
  simp [CodegreeFourRel, and_assoc]

theorem degree_nine_rel_three (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E)
    (a : V) (h9 : degree E a = 9) :
    ((shadowNeighbors E a).filter (CodegreeFourRel E a)).card = 3 := by
  rw [codegreeFourRel_filter]
  exact degree_nine_codegree_four_card E hu hf a h9

theorem wide_seven_rel_none (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E)
    (a : V) (h7 : degree E a = 7)
    (hw : 6 ≤ (shadowNeighbors E a).card) (b : V) :
    ¬ CodegreeFourRel E a b := by
  intro h
  exact degree_seven_wide_no_codegree_four E hu hf a b h7 hw h.1 h.2

section Finite
variable [Fintype V]

/-- At order divisible by six, the first six positive edge deficits are
impossible, with no unproved local structural hypothesis. -/
theorem first_six_deficits_zero (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (q : ℕ)
    (hn : Fintype.card V = 6*q) (hd : 20*q-6 ≤ E.card) :
    E.card = 20*q := by
  exact first_six_deficits_zero_of_local E hs q hn hd
    (high_card_multiple_six_18 E hs)
    (residual_isolated_18 E hs)
    (degree_nine_has_wide_neighbor E hs)
    (low_degree_nine_neighbor_bound E hs.1 hs.2.1)
    (degree_seven_wide_low_neighbors E hs.1 hs.2.1)
    (CodegreeFourRel E)
    (codegreeFourRel_symm E)
    (codegreeFourRel_irrefl E)
    (fun _ _ h => h.1)
    (degree_nine_rel_three E hs.1 hs.2.1)
    (wide_seven_rel_none E hs.1 hs.2.1)

end Finite

#print axioms low_degree_nine_neighbor_bound
#print axioms codegree_one_neighbor_low
#print axioms degree_seven_wide_low_neighbors
#print axioms codegreeFourRel_symm
#print axioms first_six_deficits_zero

end CampaignII.Berge
