import CampaignII.BergeSmallOrderSpectrum
import CampaignII.BergeSmallSeed12_16
import CampaignII.BergeSmallSeed12_17
import CampaignII.BergeSmallSeed12_18
import CampaignII.BergeSmallSeed12_19
import CampaignII.BergeSmallSeed12_21
import CampaignII.BergeSmallSeed12_22
import CampaignII.BergeSmallSeed12_23
import CampaignII.BergeSmallSeed12_24
import CampaignII.BergeSmallSeed12_25
import CampaignII.BergeSmallSeed12_26
import CampaignII.BergeSmallSeed12_27
import CampaignII.BergeSmallSeed12_30
import CampaignII.BergeSmallSeed18_30
import CampaignII.BergeSmallSeed18_31
import CampaignII.BergeSmallSeed18_32
import CampaignII.BergeSmallSeed18_33
import CampaignII.BergeSmallSeed18_34
import CampaignII.BergeSmallSeed18_35

/-! Exact small six-divisible spectra and uniform completion for all orders. -/
namespace CampaignII.Berge.Positive

theorem small_two_positive {m : ℕ}
    (h : (16 ≤ m ∧ m ≤ 31) ∨ m = 33 ∨ m = 40) : Realized 2 m := by
  have hm : m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 33 ∨ m = 40 := by omega
  rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm <;> subst m
  · exact small_seed_12_16
  · exact small_seed_12_17
  · exact small_seed_12_18
  · exact small_seed_12_19
  · exact small_two_existing (m:=20) (by omega)
  · exact small_seed_12_21
  · exact small_seed_12_22
  · exact small_seed_12_23
  · exact small_seed_12_24
  · exact small_seed_12_25
  · exact small_seed_12_26
  · exact small_seed_12_27
  · exact small_two_existing (m:=28) (by omega)
  · exact small_two_existing (m:=29) (by omega)
  · exact small_seed_12_30
  · exact small_two_existing (m:=31) (by omega)
  · exact small_two_existing (m:=33) (by omega)
  · exact small_two_existing (m:=40) (by omega)

theorem small_three_positive {m : ℕ}
    (h : (26 ≤ m ∧ m ≤ 51) ∨ m = 53 ∨ m = 60) : Realized 3 m := by
  by_cases hlo : m ≤ 29
  · exact small_three_existing (Or.inl (by omega))
  by_cases hmid : m ≤ 35
  · have hm : m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨ m = 35 := by omega
    rcases hm with hm | hm | hm | hm | hm | hm <;> subst m
    · exact small_seed_18_30
    · exact small_seed_18_31
    · exact small_seed_18_32
    · exact small_seed_18_33
    · exact small_seed_18_34
    · exact small_seed_18_35
  have hp := realized_pad (q0:=2) (q:=3) (by decide)
    (small_two_positive (m:=m-20) (by omega))
  rw [show (m-20)+20*(3-2)=m by omega] at hp
  exact hp

theorem small_four_positive {m : ℕ}
    (h : (36 ≤ m ∧ m ≤ 71) ∨ m = 73 ∨ m = 80) : Realized 4 m := by
  by_cases hlo : m ≤ 45
  · exact small_four_existing (Or.inl (by omega))
  have hp := realized_pad (q0:=3) (q:=4) (by decide)
    (small_three_positive (m:=m-20) (by omega))
  rw [show (m-20)+20*(4-3)=m by omega] at hp
  exact hp

theorem exact_twelve_order {m : ℕ} :
    Realized 2 m ↔ (16 ≤ m ∧ m ≤ 31) ∨ m = 33 ∨ m = 40 := by
  constructor
  · rintro ⟨E,hs,rfl⟩
    exact spectrum_necessary E hs 2 (Fintype.card_fin _)
  · exact small_two_positive

theorem exact_eighteen_order {m : ℕ} :
    Realized 3 m ↔ (26 ≤ m ∧ m ≤ 51) ∨ m = 53 ∨ m = 60 := by
  constructor
  · rintro ⟨E,hs,rfl⟩
    exact spectrum_necessary E hs 3 (Fintype.card_fin _)
  · exact small_three_positive

theorem exact_twentyfour_order {m : ℕ} :
    Realized 4 m ↔ (36 ≤ m ∧ m ≤ 71) ∨ m = 73 ∨ m = 80 := by
  constructor
  · rintro ⟨E,hs,rfl⟩
    exact spectrum_necessary E hs 4 (Fintype.card_fin _)
  · exact small_four_positive

/-- The uniform spectrum formula already holds for n >= 12, 6 | n. -/
theorem exact_spectrum_from_two {q m : ℕ} (hq : 2 ≤ q) :
    Realized q m ↔ (10*q-4 ≤ m ∧ m ≤ 20*q-9) ∨
      m = 20*q-7 ∨ m = 20*q := by
  constructor
  · rintro ⟨E,hs,rfl⟩
    exact spectrum_necessary E hs q (Fintype.card_fin _)
  · intro hm
    by_cases h : 5 ≤ q
    · exact positive_spectrum h hm
    have hq' : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hq' with hq' | hq' | hq' <;> subst q
    · exact small_two_positive hm
    · exact small_three_positive hm
    · exact small_four_positive hm

/-- All nonnegative orders divisible by six, including zero and six. -/
theorem exact_spectrum_all_orders {q m : ℕ} :
    Realized q m ↔ m = 20*q ∨
      (2 ≤ q ∧ ((10*q-4 ≤ m ∧ m ≤ 20*q-9) ∨ m = 20*q-7)) := by
  by_cases hq : 2 ≤ q
  · rw [exact_spectrum_from_two hq]
    tauto
  have hq' : q = 0 ∨ q = 1 := by omega
  rcases hq' with h | h <;> subst q
  · rw [exact_zero_order]
    omega
  · rw [exact_six_order]
    omega

#print axioms exact_twelve_order
#print axioms exact_eighteen_order
#print axioms exact_twentyfour_order
#print axioms exact_spectrum_from_two
#print axioms exact_spectrum_all_orders
end CampaignII.Berge.Positive
