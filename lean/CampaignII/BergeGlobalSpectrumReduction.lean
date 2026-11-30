import CampaignII.BergeSpectrumFormulaPositive
import CampaignII.BergeLowDefectBand

namespace CampaignII.Berge
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

/-- A realization in an unresolved high-end class descends to one of
thirteen explicitly listed small pairs, preserving defect and residue. -/
theorem spectrum_open_high_reduction (n m D : ℕ)
    (hD : D+3*m=10*n) (hopen : SpectrumOpenHigh (n%6) D)
    (h : ArbitraryRealized n m) :
    ∃ n0 m0 c : ℕ, SpectrumHighObligation n0 m0 ∧ ArbitraryRealized n0 m0 ∧
      n=n0+6*c ∧ m=m0+20*c := by
  obtain ⟨n0,m0,c,h0,hsharp,hn,hm,hD0⟩ :=
    (arbitrary_defect_reduction_sharp n m D hD).mp h
  have hres : n0%6=n%6 := by omega
  rw [← hres] at hopen
  have hbig : 7≤n0 := by
    by_contra hh
    obtain ⟨E,hs,hE⟩ := h0
    have hcount := tiny_saturated_edge_count E hs (by simpa using (show n0≤6 by omega))
    rw [Fintype.card_fin,hE] at hcount
    have hcases : n0=0 ∨ n0=1 ∨ n0=2 ∨ n0=3 ∨ n0=4 ∨ n0=5 ∨ n0=6 := by omega
    unfold SpectrumOpenHigh at hopen
    rcases hcases with r|r|r|r|r|r|r <;> subst n0 <;>
      norm_num [Nat.choose] at hcount hopen hD0 <;> omega
  refine ⟨n0,m0,c,?_,h0,hn,hm⟩
  unfold SpectrumOpenHigh at hopen
  rcases hopen with h|h|h|h
  · have hr := h.1
    have hd23 := h.2
    have hn0 : n0=8 ∨ n0=14 := by omega
    rcases hn0 with hn8|hn14
    <;> subst n0 <;> simp [SpectrumHighObligation] <;> omega
  · have hr := h.1
    rcases h.2 with hd21|hd24|hd30
    · have hn0 : n0=9 ∨ n0=15 := by omega
      rcases hn0 with hn9|hn15
      <;> subst n0 <;> simp [SpectrumHighObligation] <;> omega
    · have hn0 : n0=9 ∨ n0=15 := by omega
      rcases hn0 with hn9|hn15
      <;> subst n0 <;> simp [SpectrumHighObligation] <;> omega
    · have hn0 : n0=9 ∨ n0=15 ∨ n0=21 := by omega
      rcases hn0 with hn9|hn15|hn21
      <;> subst n0 <;> simp [SpectrumHighObligation] <;> omega
  · have hr := h.1
    rcases h.2 with hd22|hd25
    · have hn0 : n0=10 := by omega
      subst n0
      simp [SpectrumHighObligation]
      omega
    · have hn0 : n0=10 ∨ n0=16 := by omega
      rcases hn0 with hn10|hn16
      <;> subst n0 <;> simp [SpectrumHighObligation] <;> omega
  · have hr := h.1
    have hd23 := h.2
    have hn0 : n0=11 := by omega
    subst n0
    simp [SpectrumHighObligation]
    omega

/-- The kernel-verified negative direction reduces to the four low-end
exceptions and the seven high-defect classes, without assuming them false. -/
theorem arbitrary_spectrum_formula_or_obligation (n m D : ℕ)
    (hD : D+3*m=10*n) (h : ArbitraryRealized n m) :
    SpectrumFormula n m D ∨
      ∃ n0 m0 c : ℕ, SpectrumObligation n0 m0 ∧ ArbitraryRealized n0 m0 ∧
        n=n0+6*c ∧ m=m0+20*c := by
  by_cases hsix : n≤6
  · left
    obtain ⟨E,hs,hE⟩ := h
    have he := tiny_saturated_edge_count E hs (by simpa using hsix)
    rw [Fintype.card_fin,hE] at he
    exact Or.inl ⟨hsix,he⟩
  have hn : 7≤n := by omega
  have hlo : 5*n≤3*m+12 := by
    obtain ⟨E,hs,hE⟩ := h
    have he := arbitrary_order_lower E hs (by simpa using (show 3≤n by omega))
    rw [Fintype.card_fin,hE] at he
    omega
  by_cases hlow : SpectrumLowException n m
  · exact Or.inr ⟨n,m,0,Or.inl hlow,h,by simp,by simp⟩
  by_cases hu : SpectrumUpper (n%6) D
  · exact Or.inl (Or.inr ⟨hn,hlo,hu,hlow⟩)
  have hnonzero : n%6≠0 := by
    intro hz
    have hnq : 2≤n/6 := by omega
    have hn' : n=6*(n/6) := by omega
    rw [hn'] at h
    have hq := (Positive.exact_spectrum_from_two hnq).mp h
    rw [hz] at hu
    simp [SpectrumUpper] at hu
    omega
  have h20 : 20<D := by
    by_contra hh
    have hf := (arbitrary_first_twenty_defect n m D hD (by omega)).mp h
    unfold FirstTwentyDefect at hf
    unfold SpectrumUpper at hu
    omega
  have hopen : SpectrumOpenHigh (n%6) D := by
    have hcases : n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 := by omega
    rcases hcases with hr|hr|hr|hr|hr
    all_goals
      rw [hr] at hu ⊢
      norm_num [SpectrumUpper] at hu
      norm_num [SpectrumOpenHigh]
      omega
  obtain ⟨n0,m0,c,ho,hE,hn',hm'⟩ := spectrum_open_high_reduction n m D hD hopen h
  exact Or.inr ⟨n0,m0,c,Or.inr ho,hE,hn',hm'⟩

/-- Sufficiency and necessity, conditional only on the finite, explicitly
enumerated negative pairs. This is not an unconditional classification. -/
theorem arbitrary_spectrum_from_obstructions
    (hex : ∀ n m, SpectrumObligation n m → ¬ ArbitraryRealized n m)
    (n m D : ℕ) (hD : D+3*m=10*n) :
    ArbitraryRealized n m ↔ SpectrumFormula n m D := by
  constructor
  · intro h
    rcases arbitrary_spectrum_formula_or_obligation n m D hD h with hf|hrem
    · exact hf
    · obtain ⟨n0,m0,c,ho,hE,_,_⟩ := hrem
      exact False.elim (hex n0 m0 ho hE)
  · exact arbitrary_spectrum_formula_positive n m D hD

end CampaignII.Berge
#print axioms CampaignII.Berge.spectrum_open_high_reduction
#print axioms CampaignII.Berge.arbitrary_spectrum_formula_or_obligation
#print axioms CampaignII.Berge.arbitrary_spectrum_from_obstructions
