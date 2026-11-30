import CampaignII.BergeArbitraryOrderBulk
import CampaignII.BergeDeficitSevenCompletion
import CampaignII.BergeDeficientPadding
import CampaignII.BergeOldRanks

/-! Deficiency-aware composition of literal arbitrary-order seeds.
Only a full-rank component or a pair of components with at most two
deficient vertices together can be freely adjoined. -/
namespace CampaignII.Berge
open Finset Padding BlockCertificate

def ArbitraryRankRealized (n m k : ℕ) : Prop :=
  ∃ (E : Hypergraph (Fin n)) (C : Finset (Fin n)),
    BergeSixStarSaturated E ∧ E.card=m ∧ C.card≤k ∧ FullExcept E C

theorem ArbitraryRankRealized.realized {n m k : ℕ}
    (h : ArbitraryRankRealized n m k) : ArbitraryRealized n m := by
  obtain ⟨E,_,hs,hm,_,_⟩ := h
  exact ⟨E,hs,hm⟩

theorem arbitrary_rank_of_full {n m : ℕ}
    (h : ∃ E : Hypergraph (Fin n), BergeSixStarSaturated E ∧ FullRank E ∧ E.card=m) :
    ArbitraryRankRealized n m 0 := by
  obtain ⟨E,hs,hr,hm⟩ := h
  exact ⟨E,∅,hs,hm,by simp,fun v _ => hr v⟩

theorem arbitrary_rank_of_deficient_bound {n m k : ℕ}
    (E : Hypergraph (Fin n)) (hs : BergeSixStarSaturated E) (hm : E.card=m)
    (hk : deficientCount E≤k) : ArbitraryRankRealized n m k := by
  classical
  refine ⟨E,deficientVertices E,hs,hm,hk,?_⟩
  intro v hv
  by_contra h
  exact hv ((mem_deficientVertices E v).mpr h)

theorem arbitrary_rank_of_except {q m k : ℕ}
    (h : Positive.ExceptRealized q m k) : ArbitraryRankRealized (6*q) m k := h

theorem arbitrary_rank_of_realized {n m : ℕ}
    (h : ArbitraryRealized n m) : ArbitraryRankRealized n m n := by
  obtain ⟨E,hs,hm⟩ := h
  exact ⟨E,Finset.univ,hs,hm,by simp,by simp [FullExcept]⟩

/-- Compatibility permits zero deficiencies on either side, or at
most two exceptional vertices in total. The output retains the
sum of the certified upper bounds. -/
theorem arbitrary_rank_add {n r m s a b : ℕ}
    (hE : ArbitraryRankRealized n m a) (hF : ArbitraryRankRealized r s b)
    (hcompat : a=0 ∨ b=0 ∨ a+b≤2) :
    ArbitraryRankRealized (n+r) (m+s) (a+b) := by
  obtain ⟨E,D,hE,hEc,hD,hER⟩ := hE
  obtain ⟨F,C,hF,hFc,hC,hFR⟩ := hF
  let f : Fin n ⊕ Fin r ≃ Fin (n+r) := finSumFinEquiv
  refine ⟨mapGraph f.toEmbedding (disjointUnion E F),
    (D.disjSum C).map f.toEmbedding,?_,?_,?_,?_⟩
  · apply mapGraph_equiv_saturated f
    rcases hcompat with ha|hb|hab
    · have hd0 : D=∅ := Finset.card_eq_zero.mp (by omega)
      have hfull : FullRank E := by
        intro v
        exact hER v (by simp [hd0])
      have hcount : deficientCount E=0 := (fullRank_iff_deficientCount_zero E).mp hfull
      exact (disjointUnion_saturated_iff_counts E F hE hF).mpr (Or.inl hcount)
    · have hc0 : C=∅ := Finset.card_eq_zero.mp (by omega)
      have hfull : FullRank F := by
        intro v
        exact hFR v (by simp [hc0])
      exact disjointUnion_saturated E F hE hF hfull
    · exact disjointUnion_saturated_except E F D C hE hF hER hFR (by omega)
  · rw [mapGraph_card,disjointUnion_card E F hE.1,hEc,hFc]
  · rw [Finset.card_map,Finset.card_disjSum]
    omega
  · exact mapGraph_equiv_fullExcept f _ _
      (fullExcept_disjointUnion E F D C hER hFR)

theorem complete_small_arbitrary_rank (r : ℕ) (hr : r≤6) :
    ArbitraryRankRealized r (r.choose 3) r := by
  classical
  let E : Hypergraph (Fin r) := Finset.univ.powersetCard 3
  have hu : ThreeUniform E := fun e he => (Finset.mem_powersetCard.mp he).2
  have hf : ¬ HasBergeSixStar E := by
    apply free_of_covers E (fun v => Finset.univ.erase v) (fun _ => ∅)
    · intro v
      rw [Finset.card_empty,add_zero,Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ,Fintype.card_fin]
      omega
    · intro v e he hv u hue hne
      exact Or.inl (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩)
  have hs : BergeSixStarSaturated E := by
    refine ⟨hu,hf,?_⟩
    intro e hc he
    exact False.elim (he (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩))
  have hm : E.card=r.choose 3 := by simp [E,Finset.card_powersetCard]
  exact arbitrary_rank_of_realized ⟨E,hs,hm⟩

theorem arbitrary_rank_old_seven : ArbitraryRankRealized 12 33 1 := by
  obtain ⟨E,hs,hm⟩ := Coded.Deficit7.exists_saturated_deficit
  have hd := deficit_seven_deficient_degree_exact E hs 2 (by simp) (by omega)
  exact arbitrary_rank_of_deficient_bound E hs hm (by omega)

/-- Padding preserves both total degree defect and the order residue.
This transfer requires a literal seed, not just arithmetic feasibility. -/
theorem realize_from_defect_seed {n m D n0 m0 : ℕ}
    (hseed : ArbitraryRealized n0 m0)
    (hD0 : D+3*m0=10*n0) (hD : D+3*m=10*n)
    (hn : n0≤n) (hr : n0%6=n%6) :
    ArbitraryRealized n m := by
  let c := (n-n0)/6
  have he : n=n0+6*c := by dsimp [c]; omega
  have hm : m=m0+20*c := by omega
  rw [he,hm]
  exact arbitrary_realized_pad_six hseed c

end CampaignII.Berge

#print axioms CampaignII.Berge.ArbitraryRankRealized.realized
#print axioms CampaignII.Berge.arbitrary_rank_of_full
#print axioms CampaignII.Berge.arbitrary_rank_of_deficient_bound
#print axioms CampaignII.Berge.arbitrary_rank_of_except
#print axioms CampaignII.Berge.arbitrary_rank_of_realized
#print axioms CampaignII.Berge.arbitrary_rank_add
#print axioms CampaignII.Berge.complete_small_arbitrary_rank
#print axioms CampaignII.Berge.arbitrary_rank_old_seven
#print axioms CampaignII.Berge.realize_from_defect_seed
