import CampaignII.BergeSpectrumLargeResiduals
import CampaignII.BergeSpectrumLocalExclusions

namespace CampaignII.Berge
open Finset Padding
set_option maxHeartbeats 400000

/-- If the sharp crossing cost is unaffordable, a realization either has
maximum degree nine or yields a strictly smaller realization of the same
residue and defect after deletion of isolated complete six-blocks. -/
theorem spectrum_descent_or_maxnine (n m D : ℕ) (hD : D+3*m=10*n)
    (hcost : 5*D<7*n+43) (E : Hypergraph (Fin n))
    (hs : BergeSixStarSaturated E) (hm : E.card=m) :
    (∀ v, degree E v≤9) ∨
    ∃ n0 m0 c : ℕ, 0<c ∧ ArbitraryRealized n0 m0 ∧
      n=n0+6*c ∧ m=m0+20*c ∧ D+3*m0=10*n0 := by
  classical
  have hsum := totalDefect_add_edges E hs.1 hs.2.1
  rw [Fintype.card_fin,hm] at hsum
  have hd : totalDefect E=D := by omega
  by_cases hi : (isolatedHighVertices E).Nonempty
  · right
    let Z := boundedDefectResidual E
    let G := isolatedRestriction E Z
    have hg := isolatedRestriction_saturated E hs Z (arbitrary_residual_isolated E hs)
    obtain ⟨c,hc⟩ := arbitrary_isolated_high_multiple_six E hs
    have hpos := Finset.card_pos.mpr hi
    have hcpos : 0<c := by omega
    have hn := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (isolatedHighVertices E))
    change Z.card+(isolatedHighVertices E).card=Finset.univ.card at hn
    rw [hc,Finset.card_univ,Fintype.card_fin] at hn
    have hG := totalDefect_add_edges G hg.1 hg.2.1
    rw [Fintype.card_coe] at hG
    have hdG := arbitrary_residual_defect_eq E hs
    change totalDefect G=totalDefect E at hdG
    rw [hdG,hd] at hG
    let f : ↥Z ≃ Fin Z.card := Finset.equivFinOfCardEq rfl
    refine ⟨Z.card,G.card,c,hcpos,⟨mapGraph f.toEmbedding G,mapGraph_equiv_saturated f G hg,
      mapGraph_card f.toEmbedding G⟩,hn.symm,?_,hG⟩
    omega
  · left
    have hI : isolatedHighVertices E=∅ := Finset.not_nonempty_iff_eq_empty.mp hi
    have hsharp := arbitrary_residual_sharp_defect_bound E hs
    unfold boundedDefectResidual crossingHighVertices at hsharp
    rw [hI,Finset.sdiff_empty,Finset.sdiff_empty,Finset.card_univ,Fintype.card_fin,hd] at hsharp
    have hem : highVertices E=∅ := Finset.card_eq_zero.mp (by omega)
    intro v
    have hle := degree_le_ten E hs.1 hs.2.1 v
    by_contra hh
    have hv : v∈highVertices E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    rw [hem] at hv
    exact Finset.not_mem_empty _ hv

/-- The large fourteen- and fifteen-vertex residuals at the next defects
must descend to a smaller pair, or contradict the max-nine gap. -/
theorem spectrum_fourteen_fifteen_descent (n m : ℕ)
    (hp : (n=14 ∧ m=39) ∨ (n=15 ∧ (m=42 ∨ m=43)))
    (h : ArbitraryRealized n m) : ArbitraryRealized 8 19 ∨ ArbitraryRealized 9 22 := by
  classical
  obtain ⟨E,hs,hm⟩ := h
  let D := 10*n-3*m
  have hD : D+3*m=10*n := by dsimp [D]; omega
  have hc : 5*D<7*n+43 := by dsimp [D]; omega
  rcases spectrum_descent_or_maxnine n m D hD hc E hs hm with hmax|hsmall
  · have hh := fourteen_fifteen_no_ten_gap E hs (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; omega) hmax
    have hsum := totalDefect_add_edges E hs.1 hs.2.1
    rw [Fintype.card_fin,hm] at hsum
    rw [Fintype.card_fin] at hh
    omega
  · obtain ⟨n0,m0,c,hcpos,h0,hn,he,hD0⟩ := hsmall
    have hbig : 7≤n0 := by
      by_contra hh
      obtain ⟨E0,hs0,hm0⟩ := h0
      have hcount := tiny_saturated_edge_count E0 hs0 (by simpa using (show n0≤6 by omega))
      rw [Fintype.card_fin,hm0] at hcount
      have hc0 : n0=2 ∨ n0=3 := by omega
      rcases hc0 with rfl|rfl <;> norm_num [Nat.choose] at hcount <;> omega
    have hc1 : c=1 := by omega
    rcases hp with hp|hp
    · left
      have hn0 : n0=8 := by omega
      have hm0 : m0=19 := by omega
      rwa [hn0,hm0] at h0
    · have hn0 : n0=9 := by omega
      rcases hp.2 with hp'|hp'
      · right
        have hm0 : m0=22 := by omega
        rwa [hn0,hm0] at h0
      · have hm0 : m0=23 := by omega
        rw [hn0,hm0] at h0
        exact False.elim (spectrum_small_next_impossible 9 23 (by decide) h0)

/-- Both 16- and 21-vertex large cases descend. The 21-vertex case may
land on the 15-vertex case, which is deliberately left as an obligation. -/
theorem spectrum_sixteen_twentyone_descent (n m : ℕ)
    (hp : (n=16 ∧ m=45) ∨ (n=21 ∧ m=60)) (h : ArbitraryRealized n m) :
    ArbitraryRealized 10 25 ∨ ArbitraryRealized 9 20 ∨ ArbitraryRealized 15 40 := by
  classical
  obtain ⟨E,hs,hm⟩ := h
  let D := 10*n-3*m
  have hD : D+3*m=10*n := by dsimp [D]; omega
  have hc : 5*D<7*n+43 := by dsimp [D]; omega
  rcases spectrum_descent_or_maxnine n m D hD hc E hs hm with hmax|hsmall
  · have hn : Fintype.card (Fin n)=16 ∨ Fintype.card (Fin n)=21 := by
      rw [Fintype.card_fin]; omega
    have hsum := totalDefect_add_edges E hs.1 hs.2.1
    rw [Fintype.card_fin,hm] at hsum
    exact False.elim (sixteen_twentyone_near_dense_impossible E hs hmax hn (by rw [Fintype.card_fin]; omega))
  · obtain ⟨n0,m0,c,hcpos,h0,hn,he,hD0⟩ := hsmall
    have hbig : 7≤n0 := by
      by_contra hh
      obtain ⟨E0,hs0,hm0⟩ := h0
      have hcount := tiny_saturated_edge_count E0 hs0 (by simpa using (show n0≤6 by omega))
      rw [Fintype.card_fin,hm0] at hcount
      have hc0 : n0=3 ∨ n0=4 := by omega
      rcases hc0 with rfl|rfl <;> norm_num [Nat.choose] at hcount <;> omega
    have hn0 : n0=10 ∨ n0=9 ∨ n0=15 := by omega
    rcases hn0 with hn0|hn0|hn0
    · left
      have hm0 : m0=25 := by omega
      rwa [hn0,hm0] at h0
    · right; left
      have hm0 : m0=20 := by omega
      rwa [hn0,hm0] at h0
    · right; right
      have hm0 : m0=40 := by omega
      rwa [hn0,hm0] at h0

end CampaignII.Berge
#print axioms CampaignII.Berge.spectrum_descent_or_maxnine
#print axioms CampaignII.Berge.spectrum_fourteen_fifteen_descent
#print axioms CampaignII.Berge.spectrum_sixteen_twentyone_descent
