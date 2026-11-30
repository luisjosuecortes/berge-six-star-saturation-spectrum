import CampaignII.BergeResidueMinimalPads
import CampaignII.BergeSmallOrdersExact
import CampaignII.BergeResidualSharpBound

/-! Small literal full-rank residue pads, and a sharper finite reduction.
All bounds are on actual saturated finite triple systems. -/
namespace CampaignII.Berge
open Finset Padding

def residuePadSize (r : ℕ) : ℕ := (5*(6+r)+2)/3
def residuePadDefect (r : ℕ) : ℕ := 10*(6+r)-3*residuePadSize r

theorem residue_min_pad_full (r : ℕ) (hr : 1 ≤ r) (hr' : r < 6) :
    ∃ F : Hypergraph (Fin (6+r)), BergeSixStarSaturated F ∧ FullRank F ∧
      F.card=residuePadSize r := by
  have h : r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases h with h|h|h|h|h <;> subst r
  · exact residueMinPad7_full
  · exact residueMinPad8_full
  · exact residueMinPad9_full
  · exact residueMinPad10_full
  · exact residueMinPad11_full

theorem residue_pad_defect_identity (r : ℕ) (hr : r < 6) :
    residuePadDefect r+3*residuePadSize r=10*(6+r) := by
  have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
  rcases h with h|h|h|h|h|h <;> subst r <;> decide

/-- For each nonzero residue a minimal full-rank pad transports the
complete previously certified divisible-six interval, as well as the
two exceptional upper sizes. The lower endpoint is exactly optimal. -/
theorem arbitrary_residue_bulk (q r m D : ℕ) (hq : 3 ≤ q)
    (hr : 1 ≤ r) (hr' : r < 6) (hD : D+3*m=10*(6*q+r))
    (hlo : 5*(6*q+r) ≤ 3*m+12)
    (hdef : residuePadDefect r+27 ≤ D ∨
      D=residuePadDefect r+21 ∨ D=residuePadDefect r) :
    ArbitraryRealized (6*q+r) m := by
  let p := residuePadSize r
  have hid := residue_pad_defect_identity r hr'
  have hceil : 5*(6+r) ≤ 3*p ∧ 3*p ≤ 5*(6+r)+2 := by
    change 5*(6+r) ≤ 3*((5*(6+r)+2)/3) ∧ 3*((5*(6+r)+2)/3) ≤ 5*(6+r)+2
    omega
  have hp : p ≤ m := by omega
  have hmin : 10*(q-1)-4 ≤ m-p := by omega
  have hbase : Positive.Realized (q-1) (m-p) := by
    apply (Positive.exact_spectrum_from_two (by omega : 2 ≤ q-1)).mpr
    rcases hdef with hd|hd|hd
    · exact Or.inl ⟨hmin,by omega⟩
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have hh := arbitrary_realized_add_full
    (show ArbitraryRealized (6*(q-1)) (m-p) from hbase)
    (residue_min_pad_full r hr hr')
  change ArbitraryRealized (6*(q-1)+(6+r)) (m-p+p) at hh
  rw [show 6*(q-1)+(6+r)=6*q+r by omega, Nat.sub_add_cancel hp] at hh
  exact hh

/-- Orders >=23 have unconditional coverage whenever D exceeds 77,
subject only to the necessary lower edge bound. -/
theorem arbitrary_bulk_above77 (n m D : ℕ) (hn : 23 ≤ n)
    (hD : D+3*m=10*n) (hlo : 5*n ≤ 3*m+12) (hd : 77 < D) :
    ArbitraryRealized n m := by
  let q := n/6
  let r := n%6
  have hn' : n=6*q+r := by dsimp [q,r]; omega
  have hq : 3 ≤ q := by dsimp [q]; omega
  have hr : r < 6 := by dsimp [r]; omega
  rw [hn'] at hD hlo ⊢
  by_cases hz : r=0
  · rw [hz,add_zero] at hD hlo ⊢
    exact (Positive.exact_spectrum_from_two (by omega : 2 ≤ q)).mpr
      (Or.inl ⟨by omega,by omega⟩)
  · apply arbitrary_residue_bulk q r m D hq (by omega) hr hD hlo
    left
    have h : r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    rcases h with h|h|h|h|h <;> rw [h] at hD ⊢ <;>
      norm_num [residuePadDefect,residuePadSize] <;> omega

/-- All arbitrary-order questions not already positively settled by the
bulk theorem or negatively settled by elementary degree bounds reduce
to literal saturated seeds of order at most 53. -/
theorem arbitrary_order_finite_53 (n m D : ℕ) (hD : D+3*m=10*n)
    (hd : D≤77) : ArbitraryRealized n m ↔ ∃ n0 m0 c : ℕ,
      ArbitraryRealized n0 m0 ∧ n0≤53 ∧ n=n0+6*c ∧ m=m0+20*c ∧ D+3*m0=10*n0 := by
  constructor
  · intro h
    obtain ⟨n0,m0,c,hr,hb,hn,hm,hD'⟩ := (arbitrary_defect_reduction_sharp n m D hD).mp h
    have h53 : n0≤53 := by
      by_contra hh
      have hc : n0=54 ∨ n0=55 := by omega
      rcases hc with hc|hc <;> subst n0 <;> omega
    exact ⟨n0,m0,c,hr,h53,hn,hm,hD'⟩
  · rintro ⟨n0,m0,c,h,_,hn,hm,_⟩
    rw [hn,hm]
    exact arbitrary_realized_pad_six h c

/-- A finite reduction of the complete arbitrary-order spectrum, not
just a fixed-defect assertion. The high-defect bulk is unconditional. -/
theorem arbitrary_order_global_reduction53 (n m D : ℕ) (hD : D+3*m=10*n) :
    ArbitraryRealized n m ↔
      (23≤n ∧ 5*n≤3*m+12 ∧ 77<D) ∨
      ∃ n0 m0 c : ℕ, ArbitraryRealized n0 m0 ∧ n0≤53 ∧
        n=n0+6*c ∧ m=m0+20*c ∧ D+3*m0=10*n0 := by
  constructor
  · intro h
    by_cases hd : D≤77
    · exact Or.inr ((arbitrary_order_finite_53 n m D hD hd).mp h)
    · by_cases hn : 23≤n
      · apply Or.inl
        obtain ⟨E,hs,hcard⟩ := h
        have hlo := arbitrary_order_lower E hs (by simpa using (show 3≤n by omega))
        rw [Fintype.card_fin,hcard] at hlo
        exact ⟨hn,by omega,by omega⟩
      · exact Or.inr ⟨n,m,0,h,by omega,by simp,by simp,hD⟩
  · rintro (⟨hn,hlo,hd⟩ | ⟨n0,m0,c,h,_,hn,hm,_⟩)
    · exact arbitrary_bulk_above77 n m D hn hD hlo hd
    · rw [hn,hm]
      exact arbitrary_realized_pad_six h c

end CampaignII.Berge

#print axioms CampaignII.Berge.residue_min_pad_full
#print axioms CampaignII.Berge.residue_pad_defect_identity
#print axioms CampaignII.Berge.arbitrary_residue_bulk
#print axioms CampaignII.Berge.arbitrary_bulk_above77
#print axioms CampaignII.Berge.arbitrary_order_finite_53
#print axioms CampaignII.Berge.arbitrary_order_global_reduction53
#check CampaignII.Berge.arbitrary_bulk_above77
#check CampaignII.Berge.arbitrary_order_finite_53
#check CampaignII.Berge.arbitrary_order_global_reduction53
