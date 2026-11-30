import CampaignII.BergeSpectrumTwoObligations
import CampaignII.BergeNineEightComplete
import CampaignII.BergeNineSevenNarrow

/-! The order-nine, size-twenty obstruction is entirely analytic:
degree ten is impossible, and the degree-nine/eight/seven arguments
exhaust the remaining possibilities. -/
namespace CampaignII.Berge

theorem nine_twenty_degree_le_nine (E : Hypergraph (Fin 9))
    (hs : BergeSixStarSaturated E) (hm : E.card=20) :
    ∀ v,degree E v≤9 := by
  intro v
  have hle := degree_le_ten E hs.1 hs.2.1 v
  by_contra hh
  have h10 : degree E v=10 := by omega
  by_cases hi : IsolatedSet E (closedNeighbors E v)
  · have hc := small_isolated_ten_edges E hs (by simp) v h10 hi
    rw [Fintype.card_fin,hm] at hc
    norm_num [Nat.choose] at hc
  · have hc := crossing_ten_edge_bound E hs v h10 hi
    rw [Fintype.card_fin,hm] at hc
    norm_num [Nat.choose] at hc

theorem spectrum_nine_twenty_impossible : ¬ ArbitraryRealized 9 20 := by
  rintro ⟨E,hs,hm⟩
  have h9 := nine_twenty_degree_le_nine E hs hm
  have h8 := NineAnalytic.degree_nine_impossible E hs (by simp) (by omega) h9
  have h7 := NineEight.degree_eight_impossible E hs (by omega) h8
  exact NineSeven.maxseven_impossible E hs (by simp) hm h7

end CampaignII.Berge
#print axioms CampaignII.Berge.nine_twenty_degree_le_nine
#print axioms CampaignII.Berge.spectrum_nine_twenty_impossible
