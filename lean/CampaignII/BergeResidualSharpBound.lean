import CampaignII.BergeArbitraryOrderReduction

/-! A stronger literal bounded-defect reduction at every order.
Crossing degree-ten neighborhoods can be charged separately from the
degree-nine vertices: no vertex of degree at least eight outside such
a neighborhood sees any of its vertices. -/
namespace CampaignII.Berge
open Finset Padding
open scoped BigOperators
noncomputable section
variable {V : Type*} [DecidableEq V] [Fintype V]

private theorem crossing_mem_iff (E : Hypergraph V) (v : V) :
    v ∈ crossingHighVertices E ↔
      degree E v = 10 ∧ ¬ IsolatedSet E (closedNeighbors E v) := by
  classical
  simp only [crossingHighVertices,isolatedHighVertices,Finset.mem_sdiff,
    Finset.mem_filter,highVertices,Finset.mem_univ,true_and]
  tauto

private theorem isolated_high_mem_iff (E : Hypergraph V) (v : V) :
    v ∈ isolatedHighVertices E ↔
      degree E v = 10 ∧ IsolatedSet E (closedNeighbors E v) := by
  classical
  simp [isolatedHighVertices,highVertices]

/-- A crossing from a closed degree-ten neighborhood reaches only
low-degree exterior vertices. In particular, a degree-nine vertex
cannot use a low neighbor in one of these neighborhoods. -/
theorem exterior_high_not_adjacent_degree_ten (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬ HasBergeSixStar E)
    (v w : V) (hv : degree E v = 10) (hw : 8 ≤ degree E w)
    (hout : w ∉ closedNeighbors E v)
    (b : V) (hb : b ∈ closedNeighbors E v) :
    b ∉ shadowNeighbors E w := by
  intro h
  obtain ⟨e,he,hwe,hbe,_⟩ := (mem_shadowNeighbors E w b).mp h
  rcases Finset.mem_insert.mp hb with heq | hbN
  · subst b
    exact hout (edge_subset_closed E v e he hbe hwe)
  · have h7 := crossing_exterior_degree_le_seven E hu hf v b hv hbN
      e he hbe w hwe hout
    omega

/-- The local degree budget needs only a region with all its
degree-nine vertices' wide witnesses retained, not an isolated region. -/
theorem local_nine_low_defect_budget (E : Hypergraph V) (S : Finset V)
    (hnine : ∀ v ∈ S, degree E v ≤ 9)
    (hcover : (S.filter (fun v => degree E v = 9)).card ≤
      4*(S.filter (fun v => degree E v ≤ 7)).card) :
    7*S.card ≤ 5*(∑ v ∈ S, (10-degree E v)) := by
  classical
  let Y := S.filter (fun v => degree E v = 9)
  let W := S.filter (fun v => degree E v ≤ 8)
  let L := S.filter (fun v => degree E v ≤ 7)
  have hYeq : Y = S \ W := by
    ext v
    by_cases hv : v ∈ S
    · have hh := hnine v hv
      simp only [Y,W,Finset.mem_filter,Finset.mem_sdiff,hv,true_and]
      omega
    · simp [Y,W,hv]
  have hysum : Y.card+W.card=S.card := by
    rw [hYeq]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hlw : L.card≤W.card := by
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hvS,hv7⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvS,by omega⟩
  have hbudget : S.card+W.card+L.card≤∑ v ∈ S,(10-degree E v) := by
    calc
      _ = ∑ v ∈ S, (1+(if degree E v≤8 then 1 else 0)+
          (if degree E v≤7 then 1 else 0) : ℕ) := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
          ← Finset.sum_filter,← Finset.sum_filter]
        simp [W,L]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v hv
        have hh := hnine v hv
        split <;> split <;> omega
  change Y.card≤4*L.card at hcover
  omega

/-- The improved residual estimate is valid in the full defect regime,
not just when the defect is small enough to exclude crossings. -/
theorem arbitrary_residual_sharp_defect_bound (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) :
    7*(boundedDefectResidual E).card+
      43*(crossingHighVertices E).card≤5*totalDefect E := by
  classical
  let H := crossingHighVertices E
  let Z := boundedDefectResidual E
  let R := H.biUnion (closedNeighbors E)
  let S := Z \ R
  let Y := S.filter (fun v => degree E v=9)
  let L := S.filter (fun v => degree E v≤7)
  have hdis := crossing_closed_pairwise_disjoint E hs
  have hRsub : R⊆Z := by
    intro x hx
    obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hv10,hvno⟩ := (crossing_mem_iff E v).mp hv
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hI
    rcases Finset.mem_insert.mp hxv with h | hn
    · subst x
      exact (Finset.mem_sdiff.mp hv).2 hI
    · obtain ⟨a,ha,hc⟩ := degree_ten_nonisolated_cross E v hvno
      have hl := crossing_all_neighbors_low E hs.1 hs.2.1 v a hv10 ha hc x hn
      have hh := ((isolated_high_mem_iff E x).mp hI).1
      omega
  have hRcard : R.card=6*H.card := by
    dsimp [R]
    rw [Finset.card_biUnion hdis]
    calc
      _ = ∑ _v ∈ H, (6:ℕ) := Finset.sum_congr rfl (fun v hv =>
        closed_card_six E hs.1 hs.2.1 v ((crossing_mem_iff E v).mp hv).1)
      _ = _ := by simp [Nat.mul_comm]
  have hRdef : 17*H.card≤∑ x ∈ R,(10-degree E x) := by
    dsimp [R]
    rw [Finset.sum_biUnion hdis]
    calc
      _ = ∑ _v ∈ H,(17:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨hv10,hvno⟩ := (crossing_mem_iff E v).mp hv
        obtain ⟨a,ha,hc⟩ := degree_ten_nonisolated_cross E v hvno
        exact crossing_local_defect_seventeen E hs.1 hs.2.1 v a hv10 ha hc
  have hnine : ∀ x∈S, degree E x≤9 := by
    intro x hx
    have hle := degree_le_ten E hs.1 hs.2.1 x
    by_contra hh
    have h10 : degree E x=10 := by omega
    have hxH : x∈H := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h10⟩,
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2⟩
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr
      ⟨x,hxH,Finset.mem_insert_self _ _⟩)
  have hcover : Y⊆L.biUnion (fun u =>
      (shadowNeighbors E u).filter (fun v => degree E v=9)) := by
    intro v hv
    obtain ⟨hvS,hv9⟩ := Finset.mem_filter.mp hv
    obtain ⟨u,hu,hwide⟩ := degree_nine_has_wide_neighbor E hs v hv9
    obtain ⟨e,he,hve,hue,_⟩ := (mem_shadowNeighbors E v u).mp hu
    have huZ := arbitrary_residual_isolated E hs v (Finset.mem_sdiff.mp hvS).1 e
      (Finset.mem_filter.mpr ⟨he,hve⟩) hue
    have hu7 : degree E u≤7 := by
      by_contra h
      have h5 := high_degree_shadow_five E hs.1 hs.2.1 u (by omega)
      omega
    have huR : u∉R := by
      intro huR
      obtain ⟨c,hc,huP⟩ := Finset.mem_biUnion.mp huR
      have hvP : v∉closedNeighbors E c := by
        intro h
        exact (Finset.mem_sdiff.mp hvS).2 (Finset.mem_biUnion.mpr ⟨c,hc,h⟩)
      exact exterior_high_not_adjacent_degree_ten E hs.1 hs.2.1 c v
        ((crossing_mem_iff E c).mp hc).1 (by omega) hvP u huP hu
    exact Finset.mem_biUnion.mpr ⟨u,
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huZ,huR⟩,hu7⟩,
      Finset.mem_filter.mpr ⟨(shadow_symmetric E v u).mp hu,hv9⟩⟩
  have hYL : Y.card≤4*L.card := by
    calc
      _ ≤ (L.biUnion (fun u => (shadowNeighbors E u).filter
            (fun v => degree E v=9))).card := Finset.card_le_card hcover
      _ ≤ ∑ u∈L, ((shadowNeighbors E u).filter (fun v => degree E v=9)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _u∈L,(4:ℕ) := by
        apply Finset.sum_le_sum
        intro u hu
        exact low_degree_nine_neighbor_bound E hs.1 hs.2.1 u (Finset.mem_filter.mp hu).2
      _ = _ := by simp [Nat.mul_comm]
  have hSdef := local_nine_low_defect_budget E S hnine hYL
  have hsum : (∑ x∈R,(10-degree E x))+(∑ x∈S,(10-degree E x))≤totalDefect E := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff : Disjoint R (Z\R))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hcard := Finset.card_sdiff_add_card_eq_card hRsub
  change S.card+R.card=Z.card at hcard
  change 7*Z.card+43*H.card≤5*totalDefect E
  omega

/-- Exact residual reduction with the improved size bound. The statement
uses actual saturated hypergraphs and the same total defect. -/
theorem arbitrary_residual_realized_sharp (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) :
    ∃ n0 m0 c : ℕ, ArbitraryRealized n0 m0 ∧
      7*n0≤5*totalDefect E ∧ Fintype.card V=n0+6*c ∧
      E.card=m0+20*c ∧ totalDefect E+3*m0=10*n0 := by
  classical
  let Z := boundedDefectResidual E
  let G := isolatedRestriction E Z
  have hg := isolatedRestriction_saturated E hs Z (arbitrary_residual_isolated E hs)
  obtain ⟨c,hc⟩ := arbitrary_isolated_high_multiple_six E hs
  have hn := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (isolatedHighVertices E))
  change Z.card+(isolatedHighVertices E).card=Finset.univ.card at hn
  rw [hc,Finset.card_univ] at hn
  have hd := arbitrary_residual_defect_eq E hs
  have hG := totalDefect_add_edges G hg.1 hg.2.1
  rw [Fintype.card_coe] at hG
  change totalDefect G=totalDefect E at hd
  rw [hd] at hG
  have hE := totalDefect_add_edges E hs.1 hs.2.1
  let f : ↥Z ≃ Fin Z.card := Finset.equivFinOfCardEq rfl
  refine ⟨Z.card,G.card,c,⟨mapGraph f.toEmbedding G,mapGraph_equiv_saturated f G hg,
    mapGraph_card f.toEmbedding G⟩,?_,hn.symm,?_,hG⟩
  · have h := arbitrary_residual_sharp_defect_bound E hs
    change 7*Z.card+43*(crossingHighVertices E).card≤5*totalDefect E at h
    omega
  · change E.card=G.card+20*c
    change totalDefect E+3*G.card=10*Z.card at hG
    omega

theorem arbitrary_defect_reduction_sharp (n m D : ℕ) (hD : D+3*m=10*n) :
    ArbitraryRealized n m ↔ ∃ n0 m0 c : ℕ, ArbitraryRealized n0 m0 ∧
      7*n0≤5*D ∧ n=n0+6*c ∧ m=m0+20*c ∧ D+3*m0=10*n0 := by
  constructor
  · rintro ⟨E,hs,rfl⟩
    have h := totalDefect_add_edges E hs.1 hs.2.1
    rw [Fintype.card_fin] at h
    have he : D=totalDefect E := by omega
    rw [he]
    simpa only [Fintype.card_fin] using arbitrary_residual_realized_sharp E hs
  · rintro ⟨n0,m0,c,hE,_,hn,hm,_⟩
    rw [hn,hm]
    exact arbitrary_realized_pad_six hE c

end
end CampaignII.Berge
#print axioms CampaignII.Berge.exterior_high_not_adjacent_degree_ten
#print axioms CampaignII.Berge.local_nine_low_defect_budget
#print axioms CampaignII.Berge.arbitrary_residual_sharp_defect_bound
#print axioms CampaignII.Berge.arbitrary_residual_realized_sharp
#print axioms CampaignII.Berge.arbitrary_defect_reduction_sharp
#check CampaignII.Berge.arbitrary_defect_reduction_sharp
