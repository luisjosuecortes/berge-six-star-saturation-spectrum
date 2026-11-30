import CampaignII.BergeSpectrumFormula
import CampaignII.BergeComposedGlobal22
import CampaignII.BergeSmallPositiveResidue1
import CampaignII.BergeSmallPositiveResidue2
import CampaignII.BergeSmallPositiveResidue3
import CampaignII.BergeSmallPositiveResidue4
import CampaignII.BergeSmallPositiveResidue5

namespace CampaignII.Berge
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

private theorem formula_check_7 :
    ∀ x : Fin 24, SpectrumFormula 7 x.val (70-3*x.val) → smallKnown7 x.val := by
  letI (m : ℕ) : Decidable (smallKnown7 m) := by unfold smallKnown7; infer_instance
  decide

private theorem formula_check_8 :
    ∀ x : Fin 27, SpectrumFormula 8 x.val (80-3*x.val) → smallKnown8 x.val := by
  letI (m : ℕ) : Decidable (smallKnown8 m) := by unfold smallKnown8; infer_instance
  decide

private theorem formula_check_9 :
    ∀ x : Fin 31, SpectrumFormula 9 x.val (90-3*x.val) → smallKnown9 x.val := by
  letI (m : ℕ) : Decidable (smallKnown9 m) := by unfold smallKnown9; infer_instance
  decide

private theorem formula_check_10 :
    ∀ x : Fin 34, SpectrumFormula 10 x.val (100-3*x.val) → smallKnown10 x.val := by
  letI (m : ℕ) : Decidable (smallKnown10 m) := by unfold smallKnown10; infer_instance
  decide

private theorem formula_check_11 :
    ∀ x : Fin 37, SpectrumFormula 11 x.val (110-3*x.val) → smallKnown11 x.val := by
  letI (m : ℕ) : Decidable (smallKnown11 m) := by unfold smallKnown11; infer_instance
  decide

private theorem formula_check_13 :
    ∀ x : Fin 44, SpectrumFormula 13 x.val (130-3*x.val) → smallKnown13 x.val := by
  letI (m : ℕ) : Decidable (smallKnown13 m) := by unfold smallKnown13; infer_instance
  decide

private theorem formula_check_14 :
    ∀ x : Fin 47, SpectrumFormula 14 x.val (140-3*x.val) → smallKnown14 x.val := by
  letI (m : ℕ) : Decidable (smallKnown14 m) := by unfold smallKnown14; infer_instance
  decide

private theorem formula_check_15 :
    ∀ x : Fin 51, SpectrumFormula 15 x.val (150-3*x.val) → smallKnown15 x.val := by
  letI (m : ℕ) : Decidable (smallKnown15 m) := by unfold smallKnown15; infer_instance
  decide

private theorem formula_check_16 :
    ∀ x : Fin 54, SpectrumFormula 16 x.val (160-3*x.val) → smallKnown16 x.val := by
  letI (m : ℕ) : Decidable (smallKnown16 m) := by unfold smallKnown16; infer_instance
  decide

private theorem formula_check_17 :
    ∀ x : Fin 57, SpectrumFormula 17 x.val (170-3*x.val) → smallKnown17 x.val := by
  letI (m : ℕ) : Decidable (smallKnown17 m) := by unfold smallKnown17; infer_instance
  decide

private theorem formula_check_19 :
    ∀ x : Fin 64, SpectrumFormula 19 x.val (190-3*x.val) → smallKnown19 x.val := by
  letI (m : ℕ) : Decidable (smallKnown19 m) := by unfold smallKnown19; infer_instance
  decide

private theorem formula_check_20 :
    ∀ x : Fin 67, SpectrumFormula 20 x.val (200-3*x.val) → smallKnown20 x.val := by
  letI (m : ℕ) : Decidable (smallKnown20 m) := by unfold smallKnown20; infer_instance
  decide

private theorem formula_check_21 :
    ∀ x : Fin 71, SpectrumFormula 21 x.val (210-3*x.val) → smallKnown21 x.val := by
  letI (m : ℕ) : Decidable (smallKnown21 m) := by unfold smallKnown21; infer_instance
  decide

private theorem formula_check_22 :
    ∀ x : Fin 74, SpectrumFormula 22 x.val (220-3*x.val) → smallKnown22 x.val := by
  letI (m : ℕ) : Decidable (smallKnown22 m) := by unfold smallKnown22; infer_instance
  decide

private theorem upper_not_remaining (n m D : ℕ) (hD : D+3*m=10*n)
    (h : SpectrumUpper (n%6) D) : ¬ RemainingDefect (n%6) D := by
  rcases h with h|h|h|h|h|h
  all_goals
    rw [h.1]
    have hb := h.2
    unfold RemainingDefect
    norm_num
    try omega

/-- The entire positive direction, with no hypotheses other than
the arithmetic spectrum formula. -/
theorem arbitrary_spectrum_formula_positive (n m D : ℕ)
    (hD : D+3*m=10*n) (hf : SpectrumFormula n m D) :
    ArbitraryRealized n m := by
  rcases hf with ⟨hn,hm⟩ | ⟨hn,hlo,hu,he⟩
  · rw [hm]
    exact (complete_small_arbitrary_rank n hn).realized
  · by_cases hz : n%6=0
    · have hnq : 2≤n/6 := by omega
      have hn' : n=6*(n/6) := by omega
      have hu' : D=0 ∨ D=21 ∨ 27≤D := by
        unfold SpectrumUpper at hu
        rw [hz] at hu
        omega
      rw [hn']
      apply (Positive.exact_spectrum_from_two hnq).mpr
      omega
    · by_cases hb : 23≤n
      · exact composed_residue_positive n m D hb hz hD hlo
          (upper_not_remaining n m D hD hu)
      · have hh : n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=13 ∨
            n=14 ∨ n=15 ∨ n=16 ∨ n=17 ∨ n=19 ∨ n=20 ∨ n=21 ∨ n=22 := by omega

        rcases hh with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n
        · apply small_known_7_positive
          have hd : D=70-3*m := by omega
          let x : Fin 24 := ⟨m,by omega⟩
          apply formula_check_7 x
          change SpectrumFormula 7 m (70-3*m)
          rw [← hd]
          exact Or.inr ⟨hn,hlo,hu,he⟩
        · apply small_known_8_positive
          have hd : D=80-3*m := by omega
          let x : Fin 27 := ⟨m,by omega⟩
          apply formula_check_8 x
          change SpectrumFormula 8 m (80-3*m)
          rw [← hd]
          exact Or.inr ⟨hn,hlo,hu,he⟩
        · apply small_known_9_positive
          have hd : D=90-3*m := by omega
          let x : Fin 31 := ⟨m,by omega⟩
          apply formula_check_9 x
          change SpectrumFormula 9 m (90-3*m)
          rw [← hd]
          exact Or.inr ⟨hn,hlo,hu,he⟩
        · apply small_known_10_positive
          have hd : D=100-3*m := by omega
          let x : Fin 34 := ⟨m,by omega⟩
          apply formula_check_10 x
          change SpectrumFormula 10 m (100-3*m)
          rw [← hd]
          exact Or.inr ⟨hn,hlo,hu,he⟩
        · apply small_known_11_positive
          have hd : D=110-3*m := by omega
          let x : Fin 37 := ⟨m,by omega⟩
          apply formula_check_11 x
          change SpectrumFormula 11 m (110-3*m)
          rw [← hd]
          exact Or.inr ⟨hn,hlo,hu,he⟩
        · apply small_known_13_positive
          have hd : D=130-3*m := by omega
          let x : Fin 44 := ⟨m,by omega⟩
          apply formula_check_13 x
          change SpectrumFormula 13 m (130-3*m)
          rw [← hd]
          exact Or.inr ⟨hn,hlo,hu,he⟩
        · apply small_known_14_positive
          have hd : D=140-3*m := by omega
          let x : Fin 47 := ⟨m,by omega⟩
          apply formula_check_14 x
          change SpectrumFormula 14 m (140-3*m)
          rw [← hd]
          exact Or.inr ⟨hn,hlo,hu,he⟩
        · apply small_known_15_positive
          have hd : D=150-3*m := by omega
          let x : Fin 51 := ⟨m,by omega⟩
          apply formula_check_15 x
          change SpectrumFormula 15 m (150-3*m)
          rw [← hd]
          exact Or.inr ⟨hn,hlo,hu,he⟩
        · apply small_known_16_positive
          have hd : D=160-3*m := by omega
          let x : Fin 54 := ⟨m,by omega⟩
          apply formula_check_16 x
          change SpectrumFormula 16 m (160-3*m)
          rw [← hd]
          exact Or.inr ⟨hn,hlo,hu,he⟩
        · apply small_known_17_positive
          have hd : D=170-3*m := by omega
          let x : Fin 57 := ⟨m,by omega⟩
          apply formula_check_17 x
          change SpectrumFormula 17 m (170-3*m)
          rw [← hd]
          exact Or.inr ⟨hn,hlo,hu,he⟩
        · apply small_known_19_positive
          have hd : D=190-3*m := by omega
          let x : Fin 64 := ⟨m,by omega⟩
          apply formula_check_19 x
          change SpectrumFormula 19 m (190-3*m)
          rw [← hd]
          exact Or.inr ⟨hn,hlo,hu,he⟩
        · apply small_known_20_positive
          have hd : D=200-3*m := by omega
          let x : Fin 67 := ⟨m,by omega⟩
          apply formula_check_20 x
          change SpectrumFormula 20 m (200-3*m)
          rw [← hd]
          exact Or.inr ⟨hn,hlo,hu,he⟩
        · apply small_known_21_positive
          have hd : D=210-3*m := by omega
          let x : Fin 71 := ⟨m,by omega⟩
          apply formula_check_21 x
          change SpectrumFormula 21 m (210-3*m)
          rw [← hd]
          exact Or.inr ⟨hn,hlo,hu,he⟩
        · apply small_known_22_positive
          have hd : D=220-3*m := by omega
          let x : Fin 74 := ⟨m,by omega⟩
          apply formula_check_22 x
          change SpectrumFormula 22 m (220-3*m)
          rw [← hd]
          exact Or.inr ⟨hn,hlo,hu,he⟩

end CampaignII.Berge
#print axioms CampaignII.Berge.arbitrary_spectrum_formula_positive
