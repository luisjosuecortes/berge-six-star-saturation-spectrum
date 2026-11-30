import CampaignII.BergeExactSpectrum
import CampaignII.BergeBottomCoverage

/-! Small orders using only already compiled realization and padding theorems.
No earlier witness table is evaluated in this module. -/
namespace CampaignII.Berge.Positive
open Padding BlockCertificate Finset

theorem zero_realized : Realized 0 0 := by
  refine ⟨∅, ⟨?_, ?_, ?_⟩, rfl⟩
  · intro e he
    simp at he
  · rintro ⟨w, _⟩
    exact Fin.elim0 w.center
  · intro e he _
    have h := Finset.card_le_univ e
    rw [he, Fintype.card_fin] at h
    omega

theorem exact_zero_order (m : ℕ) : Realized 0 m ↔ m = 0 := by
  constructor
  · rintro ⟨E,hs,rfl⟩
    have h := six_divisible_upper E hs.1 hs.2.1 0 (by simp)
    omega
  · rintro rfl
    exact zero_realized

theorem exact_six_order (m : ℕ) : Realized 1 m ↔ m = 20 := by
  constructor
  · rintro ⟨E,hs,rfl⟩
    have hsub := isolated_six_complete E hs (Finset.univ : Finset (Fin 6))
      (by simp) (fun _ _ _ _ => Finset.subset_univ _)
    have heq : E = completeSix := by
      apply Finset.Subset.antisymm
      · intro e he
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs.1 e he⟩
      · exact hsub
    rw [heq,completeSix_card]
  · rintro rfl
    exact ⟨completeSix,completeSix_saturated,completeSix_card⟩

theorem small_sparse12 : Realized 2 20 := by
  obtain ⟨E,hs,_,hc⟩ := sparsePadSeed
  exact ⟨E,hs,hc⟩

theorem small_old7 : Realized 2 33 :=
  Coded.Deficit7.exists_saturated_deficit

theorem small_old9 : Realized 2 31 :=
  Coded.Deficit9.exists_saturated_deficit

theorem small_old11 : Realized 2 29 :=
  Coded.Deficit11.exists_saturated_deficit

theorem small_old12 : Realized 2 28 :=
  Coded.Deficit12.exists_saturated_deficit

theorem small_two_existing {m : ℕ}
    (h : m = 20 ∨ m = 28 ∨ m = 29 ∨ m = 31 ∨ m = 33 ∨ m = 40) :
    Realized 2 m := by
  rcases h with h | h | h | h | h | h <;> subst m
  · exact small_sparse12
  · exact small_old12
  · exact small_old11
  · exact small_old9
  · exact small_old7
  · exact extremal_realized 2 (by decide)

theorem small_three_existing {m : ℕ}
    (h : (26 ≤ m ∧ m ≤ 29) ∨ m = 40 ∨ m = 43 ∨ m = 45 ∨
      (47 ≤ m ∧ m ≤ 51) ∨ m = 53 ∨ m = 60) :
    Realized 3 m := by
  rcases h with h | h | h | h | h | h | h
  · have hh := bottom_coverage_four (q:=3) (b:=m-26) (by decide) (by omega)
    rw [show 10*3-4+(m-26)=m by omega] at hh
    exact hh
  · subst m
    exact realized_pad (q0:=2) (q:=3) (by decide) small_sparse12
  · subst m
    exact except_realized_to_realized upper_seed_17
  · subst m
    exact except_realized_to_realized upper_seed_15
  · have hh : m = 47 ∨ m = 48 ∨ m = 49 ∨ m = 50 ∨ m = 51 := by omega
    rcases hh with hh | hh | hh | hh | hh <;> subst m
    · exact except_realized_to_realized upper_seed_13
    · exact realized_pad (q0:=2) (q:=3) (by decide) small_old12
    · exact realized_pad (q0:=2) (q:=3) (by decide) small_old11
    · exact except_realized_to_realized upper_seed_10
    · exact realized_pad (q0:=2) (q:=3) (by decide) small_old9
  · subst m
    exact realized_pad (q0:=2) (q:=3) (by decide) small_old7
  · subst m
    exact extremal_realized 3 (by decide)

theorem small_four_existing {m : ℕ}
    (h : (36 ≤ m ∧ m ≤ 49) ∨ m = 51 ∨ m = 53 ∨
      (56 ≤ m ∧ m ≤ 60) ∨ (62 ≤ m ∧ m ≤ 71) ∨ m = 73 ∨ m = 80) :
    Realized 4 m := by
  rcases h with h | h | h | h | h | h | h
  · by_cases hm : m ≤ 45
    · have hh := bottom_coverage_all (q:=4) (b:=m-36) (by omega)
        (by unfold BottomStart; split <;> omega)
      rw [show 10*4-4+(m-36)=m by omega] at hh
      exact hh
    · have hh := realized_pad (q0:=3) (q:=4) (by decide)
          (small_three_existing (m:=m-20) (Or.inl (by omega)))
      rw [show (m-20)+20*(4-3)=m by omega] at hh
      exact hh
  · subst m
    exact realized_add_full small_old9 sparsePadSeed
  · subst m
    exact realized_add_full small_old7 sparsePadSeed
  · have hh : m = 56 ∨ m = 57 ∨ m = 58 ∨ m = 59 ∨ m = 60 := by omega
    rcases hh with hh | hh | hh | hh | hh <;> subst m
    · exact except_realized_to_realized
        (except_realized_add old_except_12 old_except_12 (by decide))
    · exact except_realized_to_realized
        (except_realized_add old_except_12 old_except_11 (by decide))
    · exact except_realized_to_realized
        (except_realized_add old_except_11 old_except_11 (by decide))
    · exact except_realized_to_realized
        (except_realized_add old_except_9 old_except_12 (by decide))
    · exact realized_pad (q0:=3) (q:=4) (by decide)
        (small_three_existing (m:=40) (by omega))
  · have hh : m = 62 ∨ m = 63 ∨ m = 64 ∨ m = 65 ∨ m = 66 ∨
        m = 67 ∨ m = 68 ∨ m = 69 ∨ m = 70 ∨ m = 71 := by omega
    rcases hh with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh <;> subst m
    · exact except_realized_to_realized upper_seed_18
    · exact realized_pad (q0:=3) (q:=4) (by decide)
        (except_realized_to_realized upper_seed_17)
    · exact except_realized_to_realized upper_seed_16
    · exact realized_pad (q0:=3) (q:=4) (by decide)
        (except_realized_to_realized upper_seed_15)
    · exact except_realized_to_realized upper_seed_14
    · exact realized_pad (q0:=3) (q:=4) (by decide)
        (except_realized_to_realized upper_seed_13)
    · exact realized_pad (q0:=3) (q:=4) (by decide)
        (small_three_existing (m:=48) (by omega))
    · exact realized_pad (q0:=3) (q:=4) (by decide)
        (small_three_existing (m:=49) (by omega))
    · exact realized_pad (q0:=3) (q:=4) (by decide)
        (except_realized_to_realized upper_seed_10)
    · exact realized_pad (q0:=3) (q:=4) (by decide)
        (small_three_existing (m:=51) (by omega))
  · subst m
    exact realized_pad (q0:=3) (q:=4) (by decide)
        (small_three_existing (m:=53) (by omega))
  · subst m
    exact extremal_realized 4 (by decide)

#print axioms exact_zero_order
#print axioms exact_six_order
#print axioms small_two_existing
#print axioms small_three_existing
#print axioms small_four_existing
end CampaignII.Berge.Positive
