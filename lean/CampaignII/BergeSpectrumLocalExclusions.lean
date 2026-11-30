import CampaignII.BergeSpectrumFormula
import CampaignII.BergeSmallLowerObstructions
import CampaignII.BergeNextDefectExclusions

namespace CampaignII.Berge
open Finset
set_option maxHeartbeats 400000

/-- The four low-end exceptions are literal non-realizability statements. -/
theorem spectrum_low_exception_impossible (n m : ℕ) (h : SpectrumLowException n m) :
    ¬ ArbitraryRealized n m := by
  rintro ⟨E,hs,he⟩
  unfold SpectrumLowException at h
  rcases h with h|h|h
  · obtain ⟨hn,hm⟩ := h
    subst n
    rcases hm with rfl|rfl
    · exact small_exclude_seven_eight E hs (by simp) he
    · exact small_exclude_seven_nine E hs (by simp) he
  · obtain ⟨hn,hm⟩ := h
    subst n; subst m
    exact small_exclude_eight_ten E hs (by simp) he
  · obtain ⟨hn,hm⟩ := h
    subst n; subst m
    exact small_exclude_nine_eleven E hs (by simp) he

/-- Three high-end residual obstructions, including both possibilities
for a degree-ten vertex. -/
theorem spectrum_small_next_impossible (n m : ℕ)
    (hp : (n=9 ∧ m=23) ∨ (n=10 ∧ m=26) ∨ (n=11 ∧ m=29)) :
    ¬ ArbitraryRealized n m := by
  rintro ⟨E,hs,he⟩
  have hd := totalDefect_add_edges E hs.1 hs.2.1
  rw [Fintype.card_fin,he] at hd
  have hn11 : Fintype.card (Fin n)≤11 := by rw [Fintype.card_fin]; omega
  by_cases hten : ∃ v, degree E v=10
  · obtain ⟨v,hv⟩ := hten
    by_cases hi : IsolatedSet E (closedNeighbors E v)
    · have hc := small_isolated_ten_edges E hs hn11 v hv hi
      rw [Fintype.card_fin,he] at hc
      rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [Nat.choose] at hc
    · have hc := small_crossing_ten_defect E hs hn11 v hv hi
      rw [Fintype.card_fin] at hc
      omega
  · have hmax (v : Fin n) : degree E v≤9 := by
      have hb := degree_le_ten E hs.1 hs.2.1 v
      have hn : degree E v≠10 := fun hv => hten ⟨v,hv⟩
      omega
    rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have hc := nine_extra12_excluded E hs (by simp) hmax
      omega
    · have hc := ten_eleven_extra12_excluded E hs (by simp) (by simp) hmax
      norm_num at hc
      omega
    · have hc := ten_eleven_extra12_excluded E hs (by simp) (by simp) hmax
      norm_num at hc
      omega

end CampaignII.Berge
#print axioms CampaignII.Berge.spectrum_low_exception_impossible
#print axioms CampaignII.Berge.spectrum_small_next_impossible
