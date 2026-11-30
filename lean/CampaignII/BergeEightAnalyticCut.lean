import CampaignII.BergeNineAnalyticHigh

/-! Weighted cut and cost bounds at order eight. -/
namespace CampaignII.Berge.EightAnalytic
open Finset TenAnalytic
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem eight_cut (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V = 8) (v : V) (hv : degree E v = 8) :
    19 + (∑ x ∈ univ \ closedNeighbors E v, sdeg E x) ≤
      ∑ x ∈ shadowNeighbors E v, sdeg E x := by
  classical
  let N := shadowNeighbors E v
  let R := univ \ closedNeighbors E v
  have hN : N.card = 5 := high_degree_shadow_five E hs.1 hs.2.1 v (by omega)
  have hvN : v ∉ N := not_mem_own_shadow E v
  have hvR : v ∉ R := by simp [R,closedNeighbors]
  have hR : R.card=2 := by
    dsimp [R]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,
      closedNeighbors,Finset.card_insert_of_not_mem hvN,hN]
  have hterm (x : V) (hx : x ∈ N) :
      1+codegree E v x+(shadowNeighbors E x ∩ R).card ≤ sdeg E x := by
    let A := shadowNeighbors E x ∩ N
    let B := shadowNeighbors E x ∩ R
    have hd : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro y hyA hyB
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hyB).2).2
        (Finset.mem_insert_of_mem (Finset.mem_inter.mp hyA).2)
    have hnv : v ∉ A ∪ B := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hvN (Finset.mem_inter.mp h).2
      · exact hvR (Finset.mem_inter.mp h).2
    have hsub : insert v (A ∪ B) ⊆ shadowNeighbors E x := by
      exact Finset.insert_subset ((shadow_symmetric E v x).mp hx)
        (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_not_mem hnv,Finset.card_union_of_disjoint hd] at hc
    have hcode := codegree_le_shadow_inter E hs.1 v x hx
    change codegree E v x ≤ A.card at hcode
    change 1+codegree E v x+B.card ≤ (shadowNeighbors E x).card
    omega
  have hupper := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,codegree_sum_shadow E hs.1 v] at hupper
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one,hN] at hupper
  have hlow (y : V) (hy : y ∈ R) :
      sdeg E y ≤ 1+(shadowNeighbors E y ∩ N).card := by
    have hyP := (Finset.mem_sdiff.mp hy).2
    have hyN : y ∉ N := fun h => hyP (Finset.mem_insert_of_mem h)
    have hsub : shadowNeighbors E y ⊆ R.erase y ∪ (shadowNeighbors E y ∩ N) := by
      intro z hz
      by_cases hzN : z ∈ N
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz,hzN⟩)
      · apply Finset.mem_union_left
        apply Finset.mem_erase.mpr
        refine ⟨fun h => not_mem_own_shadow E y (h ▸ hz),
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩⟩
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · subst z
          exact hyN ((shadow_symmetric E y v).mp hz)
        · exact hzN h
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hy,hR] at hc
    exact hc
  have hlower := Finset.sum_le_sum hlow
  rw [Finset.sum_add_distrib] at hlower
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,hR] at hlower
  have hcut := shadow_cut_count E N R
  change 19+(∑ x∈R,sdeg E x)≤∑ x∈N,sdeg E x
  omega

theorem eight_cost_budget (E : Hypergraph V) (hu : ThreeUniform E)
    (hn : Fintype.card V=8) (hm : 19≤E.card)
    (hmax : ∀ x,degree E x≤8) :
    (∑ x : V,cost E x)≤7 := by
  have hsum : (∑ x : V, (degree E x+cost E x)) = ∑ _x : V, (8:ℕ) := by
    apply Finset.sum_congr rfl
    intro x _
    unfold cost
    have := hmax x
    omega
  rw [Finset.sum_add_distrib,degree_sum_eq_three_mul E hu] at hsum
  simp [hn] at hsum
  omega

theorem exists_eight (E : Hypergraph V) (hu : ThreeUniform E)
    (hn : Fintype.card V=8) (hm : 19≤E.card)
    (hmax : ∀ x,degree E x≤8) :
    ∃ v, degree E v=8 := by
  by_contra he
  have hb : (∑ x : V, degree E x)≤∑ _x : V,(7:ℕ) := by
    apply Finset.sum_le_sum
    intro x _
    have h := hmax x
    have h' : degree E x ≠ 8 := fun hx => he ⟨x,hx⟩
    omega
  rw [degree_sum_eq_three_mul E hu] at hb
  simp [hn] at hb
  omega

/-- Count a chosen set of low vertices with its actual cost and charge
one to every remaining low vertex. -/
theorem low_marked_budget (E : Hypergraph V) (T : Finset V)
    (hT : T ⊆ low E) :
    (low E).card - T.card + (∑ x ∈ T, cost E x) ≤
      ∑ x : V,cost E x := by
  classical
  have h : (low E \ T).card ≤ ∑ x ∈ low E \ T,cost E x := by
    calc
      _ = ∑ _x ∈ low E \ T,(1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun x hx => by
        have hx7 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
        unfold cost
        omega)
  rw [Finset.card_sdiff hT] at h
  have hd : Disjoint (low E \ T) T := Finset.sdiff_disjoint
  have hb := (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ((low E \ T) ∪ T)) (fun x _ _ => Nat.zero_le (cost E x)))
  rw [Finset.sum_union hd] at hb
  omega

theorem shadow_at_most_seven (E : Hypergraph V) (hn : Fintype.card V=8)
    (x : V) : sdeg E x≤7 := by
  have hsub : shadowNeighbors E x⊆univ.erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun h => not_mem_own_shadow E x (h ▸ hy),Finset.mem_univ _⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hn] at hc
  exact hc

theorem shadow_ge_four (E : Hypergraph V) (hu : ThreeUniform E)
    (x : V) (hx : 5≤degree E x) : 4≤sdeg E x := by
  have h := shadow_pair_bound E hu x
  change degree E x≤(sdeg E x).choose 2 at h
  by_contra hh
  have hc : sdeg E x=0 ∨ sdeg E x=1 ∨ sdeg E x=2 ∨ sdeg E x=3 := by omega
  rcases hc with he|he|he|he <;> rw [he] at h <;> norm_num [Nat.choose] at h <;> omega

theorem shadow_ge_five (E : Hypergraph V) (hu : ThreeUniform E)
    (x : V) (hx : 7≤degree E x) : 5≤sdeg E x := by
  have h := shadow_pair_bound E hu x
  change degree E x≤(sdeg E x).choose 2 at h
  by_contra hh
  have hc : sdeg E x=0 ∨ sdeg E x=1 ∨ sdeg E x=2 ∨ sdeg E x=3 ∨ sdeg E x=4 := by omega
  rcases hc with he|he|he|he|he <;> rw [he] at h <;> norm_num [Nat.choose] at h <;> omega

/-- A two-vertex exterior with small combined shadow cannot carry nine
degree incidences, even if one vertex has degree zero. -/
theorem two_small_shadows (E : Hypergraph V) (hu : ThreeUniform E)
    (a b : V) (ha : degree E a≤8) (hb : degree E b≤8)
    (h : sdeg E a+sdeg E b≤6) :
    degree E a+degree E b≤8 := by
  have hpa := shadow_pair_bound E hu a
  have hpb := shadow_pair_bound E hu b
  change degree E a≤(sdeg E a).choose 2 at hpa
  change degree E b≤(sdeg E b).choose 2 at hpb
  have hc : sdeg E a=0 ∨ sdeg E a=1 ∨ sdeg E a=2 ∨ sdeg E a=3 ∨
      sdeg E a=4 ∨ sdeg E a=5 ∨ sdeg E a=6 := by omega
  have hd : sdeg E b=0 ∨ sdeg E b=1 ∨ sdeg E b=2 ∨ sdeg E b=3 ∨
      sdeg E b=4 ∨ sdeg E b=5 ∨ sdeg E b=6 := by omega
  rcases hc with h0|h0|h0|h0|h0|h0|h0 <;>
    rcases hd with h1|h1|h1|h1|h1|h1|h1 <;>
    rw [h0,h1] at h <;> rw [h0] at hpa <;> rw [h1] at hpb <;>
    norm_num [Nat.choose] at hpa hpb <;> omega

theorem weak_wide_low_charge (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (w : V) (hw : 6≤sdeg E w) (hd : degree E w≤5) :
    2*sdeg E w+1 ≤ 2*degree E w+(low E).card := by
  have h1 := low_shadow_partition_bound E w (by omega)
  have h2 := FifteenNine.shadow_weighted_budget E hs w
  change sdeg E w + _ + _ ≤ 2*degree E w at h2
  omega

end CampaignII.Berge.EightAnalytic
#print axioms CampaignII.Berge.EightAnalytic.eight_cut
#print axioms CampaignII.Berge.EightAnalytic.eight_cost_budget
#print axioms CampaignII.Berge.EightAnalytic.low_marked_budget
#print axioms CampaignII.Berge.EightAnalytic.two_small_shadows
#print axioms CampaignII.Berge.EightAnalytic.weak_wide_low_charge
