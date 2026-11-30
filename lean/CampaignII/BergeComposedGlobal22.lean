import Mathlib.Tactic.IntervalCases
import CampaignII.BergeComposedResidue1
import CampaignII.BergeComposedResidue2
import CampaignII.BergeComposedResidue3
import CampaignII.BergeComposedResidue4
import CampaignII.BergeComposedResidue5
import CampaignII.BergeComposedResidueLate16
import CampaignII.BergeDenseResidueSeeds17
import CampaignII.BergeSmallArbitraryDefect

/-! Exact positive coverage and finite reduction using checked compositions.
The residual disjunct is still a literal finite realizability question;
this is not an assertion that all arithmetic candidates are realizable. -/
namespace CampaignII.Berge
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

theorem residue5_defect35_positive (n m : ℕ) (hn : 23≤n)
    (hr : n%6=5) (hD : 35+3*m=10*n) : ArbitraryRealized n m :=
  realize_from_defect_seed dense_residue_seed_17_45.realized (by decide) hD
    (by omega) (by omega)

theorem residue5_defect38_positive (n m : ℕ) (hn : 23≤n)
    (hr : n%6=5) (hD : 38+3*m=10*n) : ArbitraryRealized n m :=
  realize_from_defect_seed dense_residue_seed_17_44.realized (by decide) hD
    (by omega) (by omega)

/-- These are the only nonzero-residue defect classes not established
positive by the composed seed table (before further negative tests). -/
def RemainingDefect (r D : ℕ) : Prop :=
  (r=1 ∧ (D=1 ∨ D=4 ∨ D=7 ∨ D=13 ∨ D=16)) ∨
  (r=2 ∧ (D=2 ∨ D=5 ∨ D=8 ∨ D=11 ∨ D=14 ∨ D=17 ∨ D=23)) ∨
  (r=3 ∧ (D=0 ∨ D=3 ∨ D=6 ∨ D=9 ∨ D=12 ∨ D=15 ∨ D=18 ∨ D=21 ∨ D=24 ∨ D=30)) ∨
  (r=4 ∧ (D=1 ∨ D=4 ∨ D=7 ∨ D=10 ∨ D=13 ∨ D=16 ∨ D=19 ∨ D=22 ∨ D=25)) ∨
  (r=5 ∧ (D=2 ∨ D=5 ∨ D=8 ∨ D=11 ∨ D=14 ∨ D=17 ∨ D=23))

private theorem finite_table_cover1 (d : ℕ) (hd : d≤77) :
    d%3=1 → ¬ RemainingDefect 1 d → residue1KnownDefect d := by
  unfold RemainingDefect residue1KnownDefect
  interval_cases d <;> norm_num

private theorem finite_table_cover2 (d : ℕ) (hd : d≤77) :
    d%3=2 → ¬ RemainingDefect 2 d → residue2KnownDefect d := by
  unfold RemainingDefect residue2KnownDefect
  interval_cases d <;> norm_num

private theorem finite_table_cover3 (d : ℕ) (hd : d≤77) :
    d%3=0 → ¬ RemainingDefect 3 d → residue3KnownDefect d := by
  unfold RemainingDefect residue3KnownDefect
  interval_cases d <;> norm_num

private theorem finite_table_cover4 (d : ℕ) (hd : d≤77) :
    d%3=1 → ¬ RemainingDefect 4 d → residue4KnownDefect d ∨ d=43 := by
  unfold RemainingDefect residue4KnownDefect
  interval_cases d <;> norm_num

private theorem finite_table_cover5 (d : ℕ) (hd : d≤77) :
    d%3=2 → ¬ RemainingDefect 5 d → residue5KnownDefect d ∨ d=35 ∨ d=38 := by
  unfold RemainingDefect residue5KnownDefect
  interval_cases d <;> norm_num

/-- All permitted lower-band sizes with nonzero residue outside the explicit
remaining defect classes are realized. -/
theorem composed_residue_positive (n m D : ℕ) (hn : 23≤n)
    (hr : n%6≠0) (hD : D+3*m=10*n) (hlo : 5*n≤3*m+12)
    (hrem : ¬ RemainingDefect (n%6) D) : ArbitraryRealized n m := by
  by_cases hd : 77<D
  · exact arbitrary_bulk_above77 n m D hn hD hlo hd
  have hmod : D%3=(n%6)%3 := by omega
  have hrs : n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 := by omega
  rcases hrs with h|h|h|h|h
  · have hh := finite_table_cover1 D (by omega) (by change D%3=1; omega) (by change ¬ RemainingDefect 1 D; rwa [h] at hrem)
    exact residue1_known_positive n m D hn h hD hh
  · have hh := finite_table_cover2 D (by omega) (by change D%3=2; omega) (by change ¬ RemainingDefect 2 D; rwa [h] at hrem)
    exact residue2_known_positive n m D hn h hD hh
  · have hh := finite_table_cover3 D (by omega) (by change D%3=0; omega) (by change ¬ RemainingDefect 3 D; rwa [h] at hrem)
    exact residue3_known_positive n m D hn h hD hh
  · have hh := finite_table_cover4 D (by omega) (by change D%3=1; omega) (by change ¬ RemainingDefect 4 D; rwa [h] at hrem)
    change residue4KnownDefect D ∨ D=43 at hh
    rcases hh with hpos|h43
    · exact residue4_known_positive n m D hn h hD hpos
    · subst D; exact residue4_defect43_positive n m hn h hD
  · have hh := finite_table_cover5 D (by omega) (by change D%3=2; omega) (by change ¬ RemainingDefect 5 D; rwa [h] at hrem)
    change residue5KnownDefect D ∨ D=35 ∨ D=38 at hh
    rcases hh with hpos|h35|h38
    · exact residue5_known_positive n m D hn h hD hpos
    · subst D; exact residue5_defect35_positive n m hn h hD
    · subst D; exact residue5_defect38_positive n m hn h hD

/-- The first disjunct is the complete six-divisible spectrum, or the
certified large-order positive band in a nonzero residue. -/
def ComposedKnownLarge (n m D : ℕ) : Prop := 23≤n ∧ 5*n≤3*m+12 ∧
  ((n%6=0 ∧ (D=0 ∨ D=21 ∨ 27≤D)) ∨
    (n%6≠0 ∧ ¬ RemainingDefect (n%6) D))

theorem composed_known_large_positive (n m D : ℕ) (hD : D+3*m=10*n)
    (h : ComposedKnownLarge n m D) : ArbitraryRealized n m := by
  obtain ⟨hn,hlo,hr|hr⟩ := h
  · obtain ⟨hz,hdef⟩ := hr
    have he : n=6*(n/6) := by omega
    rw [he] at hD hlo ⊢
    apply (Positive.exact_spectrum_from_two (by omega : 2≤n/6)).mpr
    omega
  · exact composed_residue_positive n m D hn hr.1 hD hlo hr.2

/-- Exact global reduction: every pair outside the explicitly known large
band descends to a literal seed on at most 22 vertices.  In particular
all unresolved large-order, nonzero-residue cases have D<=30. -/
theorem arbitrary_order_global_reduction22 (n m D : ℕ)
    (hD : D+3*m=10*n) : ArbitraryRealized n m ↔
      ComposedKnownLarge n m D ∨
      ∃ n0 m0 c : ℕ, ArbitraryRealized n0 m0 ∧ n0≤22 ∧
        n=n0+6*c ∧ m=m0+20*c ∧ D+3*m0=10*n0 := by
  constructor
  · intro h
    by_cases hn : 23≤n
    · have hlo : 5*n≤3*m+12 := by
        obtain ⟨E,hs,hm⟩ := h
        have hh := arbitrary_order_lower E hs (by simpa using (show 3≤n by omega))
        rw [Fintype.card_fin,hm] at hh
        omega
      by_cases hz : n%6=0
      · left
        refine ⟨hn,hlo,Or.inl ⟨hz,?_⟩⟩
        have he : n=6*(n/6) := by omega
        rw [he] at h hD
        have hh := (Positive.exact_spectrum_from_two (by omega : 2≤n/6)).mp h
        omega
      · by_cases hr : RemainingDefect (n%6) D
        · right
          obtain ⟨n0,m0,c,hs,hb,hn0,hm0,hd0⟩ := (arbitrary_defect_reduction_sharp n m D hD).mp h
          have hd : D≤30 := by unfold RemainingDefect at hr; omega
          exact ⟨n0,m0,c,hs,by omega,hn0,hm0,hd0⟩
        · exact Or.inl ⟨hn,hlo,Or.inr ⟨hz,hr⟩⟩
    · exact Or.inr ⟨n,m,0,h,by omega,by simp,by simp,hD⟩
  · rintro (h|⟨n0,m0,c,h,_,hn,hm,_⟩)
    · exact composed_known_large_positive n m D hD h
    · rw [hn,hm]
      exact arbitrary_realized_pad_six h c

end CampaignII.Berge
#print axioms CampaignII.Berge.residue5_defect35_positive
#print axioms CampaignII.Berge.residue5_defect38_positive
#print axioms CampaignII.Berge.composed_residue_positive
#print axioms CampaignII.Berge.composed_known_large_positive
#print axioms CampaignII.Berge.arbitrary_order_global_reduction22
#check CampaignII.Berge.arbitrary_order_global_reduction22
