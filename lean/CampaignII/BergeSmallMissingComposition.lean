import CampaignII.BergeArbitrarySeedComposition
import CampaignII.BergeSmallSeed12_23
import CampaignII.BergeSmallSeed12_25
import CampaignII.BergeSmallSeed12_27
import CampaignII.BergeSmallMissing7
import CampaignII.BergeSmallMissing8
import CampaignII.BergeSmallMissing9
import CampaignII.BergeSmallMissing10
import CampaignII.BergeSmallMissing11

/-! Small missing-size compositions: reuse old checked leaf certificates
without replaying the historical saturation checks. -/
namespace CampaignII.Berge
open Finset Padding LeafCertificate BlockCertificate
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- A checked leaf certificate supplies a rank upper-exception bound when
all vertices outside a designated set have a nonempty witness list. -/
theorem arbitrary_rank_of_leaf_checked {n m k : ℕ} (c : Data n)
    (hc : c.Checked) (D : Finset (Fin n))
    (hm : c.graph.card=m) (hD : D.card≤k)
    (hn : ∀ v, v∉D → 0<(c.witnesses v).length) :
    ArbitraryRankRealized n m k := by
  refine ⟨c.graph,D,c.sound hc,hm,hD,?_⟩
  intro v hv
  obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos (hn v hv)
  have hwc := List.all_eq_true.mp
    (List.all_eq_true.mp hc.witnesses v (List.mem_finRange v)) w hw
  exact w.five_sound c.edges v hwc

theorem small_old_rank12_23 : ArbitraryRankRealized 12 23 1 := by
  apply arbitrary_rank_of_leaf_checked Positive.smallCert12_23
    Positive.smallCert12_23_checked {8}
  · rw [Positive.smallCert12_23.card_eq Positive.smallCert12_23_checked.uniform]
    decide
  · decide
  · decide

theorem small_old_rank12_25 : ArbitraryRankRealized 12 25 0 := by
  apply arbitrary_rank_of_leaf_checked Positive.smallCert12_25
    Positive.smallCert12_25_checked ∅
  · rw [Positive.smallCert12_25.card_eq Positive.smallCert12_25_checked.uniform]
    decide
  · decide
  · decide

theorem small_old_rank12_27 : ArbitraryRankRealized 12 27 1 := by
  apply arbitrary_rank_of_leaf_checked Positive.smallCert12_27
    Positive.smallCert12_27_checked {3}
  · rw [Positive.smallCert12_27.card_eq Positive.smallCert12_27_checked.uniform]
    decide
  · decide
  · decide

private theorem small_rank_of_dense {n m d : ℕ} (h : DenseResidueSeed n m d) :
    ArbitraryRankRealized n m d := by
  obtain ⟨E,hs,hm,hd,_⟩ := h
  exact arbitrary_rank_of_deficient_bound E hs hm (by omega)

theorem small_missing_composed13_23 : ArbitraryRealized 13 23 :=
  (arbitrary_rank_add small_old_rank12_23
    (complete_small_arbitrary_rank 1 (by decide)) (by decide)).realized

theorem small_missing_composed13_25 : ArbitraryRealized 13 25 :=
  (arbitrary_rank_add small_old_rank12_25
    (complete_small_arbitrary_rank 1 (by decide)) (by decide)).realized

theorem small_missing_composed13_27 : ArbitraryRealized 13 27 :=
  (arbitrary_rank_add small_old_rank12_27
    (complete_small_arbitrary_rank 1 (by decide)) (by decide)).realized

theorem small_missing_composed13_30 : ArbitraryRealized 13 30 :=
  arbitrary_realized_pad_six small_missing_seed_7_10.realized 1

theorem small_missing_composed14_22 : ArbitraryRealized 14 22 :=
  (arbitrary_rank_add (small_rank_of_dense small_missing_seed_7_10)
    (arbitrary_rank_of_full residueMinPad7_full) (by decide)).realized

theorem small_missing_composed14_26 : ArbitraryRealized 14 26 :=
  (arbitrary_rank_add (small_rank_of_dense small_missing_seed_7_14)
    (arbitrary_rank_of_full residueMinPad7_full) (by decide)).realized

end CampaignII.Berge
#print axioms CampaignII.Berge.arbitrary_rank_of_leaf_checked
#print axioms CampaignII.Berge.small_old_rank12_23
#print axioms CampaignII.Berge.small_old_rank12_25
#print axioms CampaignII.Berge.small_old_rank12_27
#print axioms CampaignII.Berge.small_missing_composed13_23
#print axioms CampaignII.Berge.small_missing_composed13_25
#print axioms CampaignII.Berge.small_missing_composed13_27
#print axioms CampaignII.Berge.small_missing_composed13_30
#print axioms CampaignII.Berge.small_missing_composed14_22
#print axioms CampaignII.Berge.small_missing_composed14_26
