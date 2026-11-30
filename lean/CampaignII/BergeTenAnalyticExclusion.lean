import CampaignII.BergeFifteenIrregularNine

/-! Enumeration-free exclusion of the ten-vertex, defect-twenty-five
case. Local cut capacity is compared with the total degree deficit. -/

namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

namespace TenAnalytic

def sdeg (E : Hypergraph V) (x : V) : ℕ := (shadowNeighbors E x).card
def cost (E : Hypergraph V) (x : V) : ℕ := 8-degree E x
def low (E : Hypergraph V) : Finset V := univ.filter (fun x => degree E x ≤ 7)
def weak (E : Hypergraph V) : Finset V := univ.filter (fun x => degree E x ≤ 5)
def nine (E : Hypergraph V) : Finset V := univ.filter (fun x => degree E x = 9)
def high (E : Hypergraph V) : Finset V := univ.filter (fun x => 8 ≤ degree E x)

/-- Weighted cut at a high vertex, retaining the actual shadow degrees
rather than bounding all of them by five. -/
theorem cut (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V = 10) (v : V) (hv : 8 ≤ degree E v) :
    2*degree E v + (∑ x ∈ univ \ closedNeighbors E v, sdeg E x) ≤
      7 + ∑ x ∈ shadowNeighbors E v, sdeg E x := by
  classical
  let N := shadowNeighbors E v
  let R := univ \ closedNeighbors E v
  have hN : N.card = 5 := high_degree_shadow_five E hs.1 hs.2.1 v hv
  have hvN : v ∉ N := not_mem_own_shadow E v
  have hvR : v ∉ R := by simp [R,closedNeighbors]
  have hR : R.card=4 := by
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
      sdeg E y ≤ 3+(shadowNeighbors E y ∩ N).card := by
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
  change 2*degree E v+ (∑ x ∈ R,sdeg E x) ≤ 7+∑ x ∈ N,sdeg E x
  omega

theorem cost_budget (E : Hypergraph V) (hn : Fintype.card V = 10)
    (hD : totalDefect E ≤ 25) (hmax : ∀ x, degree E x ≤ 9) :
    (∑ x : V, cost E x) ≤ 5+(nine E).card := by
  classical
  have he : ∀ x : V, 2+cost E x = (10-degree E x)+(if degree E x=9 then 1 else 0) := by
    intro x
    have h := hmax x
    unfold cost
    split <;> omega
  have hsum : (∑ x : V, (2+cost E x)) =
      ∑ x : V, ((10-degree E x)+(if degree E x=9 then 1 else 0)) :=
    Finset.sum_congr rfl (fun x _ => he x)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter] at hsum
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,hn,mul_one] at hsum
  change 10*2+(∑ x : V,cost E x)=totalDefect E+(nine E).card at hsum
  omega

theorem low_cost (E : Hypergraph V) :
    (low E).card+2*(weak E).card ≤ ∑ x : V,cost E x := by
  classical
  calc
    _ = ∑ x : V, ((if degree E x≤7 then 1 else 0)+
          (if degree E x≤5 then 2 else 0):ℕ) := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
      simp [low,weak,Nat.mul_comm]
    _ ≤ _ := Finset.sum_le_sum (fun x _ => by unfold cost; split <;> split <;> omega)

theorem low_cost_extra (E : Hypergraph V) (w : V) (hw : degree E w ≤ 3) :
    (low E).card+2*(weak E).card+2 ≤ ∑ x : V,cost E x := by
  classical
  have h : (low E).card+2*(weak E).card+2 =
      ∑ x : V, ((if degree E x≤7 then 1 else 0)+
          (if degree E x≤5 then 2 else 0)+(if x=w then 2 else 0):ℕ) := by
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
    have hf : (univ.filter (fun x : V => x=w)) = {w} := by ext x; simp
    rw [← Finset.sum_filter, hf]
    simp [low,weak,Nat.mul_comm]
  rw [h]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x=w
  · subst x
    simp only [if_pos (show degree E w≤7 by omega),if_pos (show degree E w≤5 by omega),if_true]
    unfold cost
    omega
  · rw [if_neg hx]
    unfold cost
    split <;> split <;> omega

theorem low_shadow_partition_bound (E : Hypergraph V) (w : V)
    (hw : degree E w ≤ 7) :
    sdeg E w+1 ≤ ((shadowNeighbors E w).filter (fun x => 8 ≤ degree E x)).card+(low E).card := by
  classical
  let N := shadowNeighbors E w
  let H := N.filter (fun x => 8≤degree E x)
  let L := low E
  have hwL : w ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩
  have hsub : N ⊆ H ∪ L.erase w := by
    intro x hx
    by_cases hh : 8≤degree E x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hh⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
        ⟨fun he => by subst x; exact not_mem_own_shadow E w hx,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem hwL] at hc
  have hp := Finset.card_pos.mpr ⟨w,hwL⟩
  change N.card+1≤H.card+L.card
  omega

theorem strong_wide_shadow (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (w : V) (hw6 : 6≤degree E w) (hw : 6≤sdeg E w) :
    sdeg E w=6 ∧ ((shadowNeighbors E w).filter (fun x => 8≤degree E x)).card≤4 := by
  classical
  obtain ⟨S,p,L,hS,hp,hd,hN,hLsub,_,hlink⟩ :=
    wide_link_six_seven E hs.1 hs.2.1 w hw6 hw
  have hc : sdeg E w=6 := by
    unfold sdeg
    rw [hN,Finset.card_union_of_disjoint hd,hS,hp]
  have hsub : (shadowNeighbors E w).filter (fun x => 8≤degree E x) ⊆ S := by
    intro x hx
    obtain ⟨hxN,hx8⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_union.mp (hN ▸ hxN) with h | h
    · exact h
    · have h1 := wide_link_pair_codegree_one E w S p L hd hN hLsub hlink x h
      have hl := codegree_one_neighbor_low E hs.1 hs.2.1 w x hxN h1
      omega
  exact ⟨hc,(Finset.card_le_card hsub).trans_eq hS⟩

theorem wide_avoids_some_high (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (w : V) (hw : 6≤sdeg E w) (hh : 5≤(high E).card) :
    ∃ v ∈ high E, w ∉ shadowNeighbors E v := by
  classical
  have hcard : ((shadowNeighbors E w).filter (fun x => 8≤degree E x)).card≤4 := by
    by_cases h6 : 6≤degree E w
    · exact (strong_wide_shadow E hs w h6 hw).2
    · have hb := FifteenNine.shadow_weighted_budget E hs w
      change 6≤(shadowNeighbors E w).card at hw
      omega
  have hn : ¬ high E ⊆ (shadowNeighbors E w).filter (fun x => 8≤degree E x) := by
    intro h
    have hc := Finset.card_le_card h
    omega
  obtain ⟨v,hv,hout⟩ := Finset.not_subset.mp hn
  exact ⟨v,hv,fun he => hout (Finset.mem_filter.mpr
    ⟨(shadow_symmetric E v w).mp he,(Finset.mem_filter.mp hv).2⟩)⟩

theorem shadow_cost_lower (E : Hypergraph V) (hu : ThreeUniform E)
    (x : V) (hd : 3≤degree E x) (hmax : degree E x≤8) :
    10≤2*sdeg E x+cost E x := by
  have h := shadow_pair_bound E hu x
  change degree E x≤(sdeg E x).choose 2 at h
  unfold cost
  by_cases hh : 5≤sdeg E x
  · omega
  · have hc : sdeg E x=0 ∨ sdeg E x=1 ∨ sdeg E x=2 ∨
        sdeg E x=3 ∨ sdeg E x=4 := by omega
    rcases hc with he|he|he|he|he <;> rw [he] at h ⊢ <;>
      norm_num [Nat.choose] at h <;> omega

theorem disjoint_region_sum_le (f : V → ℕ) (N R : Finset V)
    (hd : Disjoint N R) :
    (∑ x∈N,f x)+(∑ x∈R,f x) ≤ ∑ x : V,f x := by
  rw [← Finset.sum_union hd]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- The cap-eight case is impossible by the weighted cut and five-unit
cost budget, including wide and weak-wide vertices. -/
theorem maxeight_impossible (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=10) (hD : totalDefect E≤25)
    (hmax : ∀ x, degree E x≤8) : False := by
  classical
  have hY : nine E=∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    have h9 := (Finset.mem_filter.mp hx).2
    have := hmax x
    omega
  have hb := cost_budget E hn hD (fun x => by have := hmax x; omega)
  rw [hY,Finset.card_empty,Nat.add_zero] at hb
  have hL := low_cost E
  have hpart : (high E).card+(low E).card=10 := by
    have he : high E = univ \ low E := by
      ext x
      simp only [high,low,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and]
      omega
    rw [he,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,hn]
  have hh : 5≤(high E).card := by omega
  have hc (x : V) : cost E x≤5 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans hb
  have hd (x : V) : 3≤degree E x := by
    have hx := hc x
    unfold cost at hx
    omega
  by_cases hwide : ∃ w, 6≤sdeg E w
  · have hex : ∃ w, 6≤sdeg E w ∧ ∀ x, x≠w → degree E x≤5 → sdeg E x≤5 := by
      by_cases hw : ∃ w, 6≤sdeg E w ∧ degree E w≤5
      · obtain ⟨w,hw,hdw⟩ := hw
        refine ⟨w,hw,?_⟩
        intro x hne hx
        have hsub : ({w,x}:Finset V) ⊆ weak E := Finset.insert_subset
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hdw⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))
        have hc := Finset.card_le_card hsub
        rw [Finset.card_eq_two.mpr ⟨w,x,Ne.symm hne,rfl⟩] at hc
        have hsubL : weak E⊆low E := by
          intro a ha
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := (Finset.mem_filter.mp ha).2; omega⟩
        have hcard := Finset.card_le_card hsubL
        omega
      · obtain ⟨w,hw'⟩ := hwide
        exact ⟨w,hw',fun x _ hx => by by_contra hn; exact hw ⟨x,by omega,hx⟩⟩
    obtain ⟨w,hw,hother⟩ := hex
    obtain ⟨v,hv,hwN⟩ := wide_avoids_some_high E hs w hw hh
    have hv8 : degree E v=8 := by have := (Finset.mem_filter.mp hv).2; have := hmax v; omega
    let N := shadowNeighbors E v
    let R := univ \ closedNeighbors E v
    have hN : N.card=5 := high_degree_shadow_five E hs.1 hs.2.1 v (by omega)
    have hw7 : degree E w≤7 := by
      by_contra hn
      have := high_degree_shadow_five E hs.1 hs.2.1 w (by omega)
      change 6≤(shadowNeighbors E w).card at hw
      omega
    have hwv : w≠v := by intro he; rw [he] at hw7; omega
    have hwR : w∈R := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,fun h => (Finset.mem_insert.mp h).elim hwv hwN⟩
    have hR : R.card=4 := by
      dsimp [R]
      rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,
        closedNeighbors,Finset.card_insert_of_not_mem (not_mem_own_shadow E v),hN]
    have hdis : Disjoint N R := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem hx)
    have hNupper : (∑ x∈N,sdeg E x)≤25+∑ x∈N,cost E x := by
      calc
        _ ≤ ∑ x∈N,(5+cost E x) := by
          apply Finset.sum_le_sum
          intro x hx
          by_cases hsmall : sdeg E x≤5
          · omega
          · have hxw : x≠w := fun he => hwN (he ▸ hx)
            have hx6 : 6≤degree E x := by
              by_contra h
              have := hother x hxw (by omega)
              omega
            have hsix := (strong_wide_shadow E hs x hx6 (by omega)).1
            have hx7 : degree E x≤7 := by
              by_contra h
              have := high_degree_shadow_five E hs.1 hs.2.1 x (by omega)
              change (shadowNeighbors E x).card=6 at hsix
              omega
            unfold cost
            omega
        _ = _ := by rw [Finset.sum_add_distrib]; simp [hN]
    have hwc : 7≤sdeg E w+cost E w := by unfold cost; omega
    have hRlower : 22≤ (∑ x∈R,sdeg E x)+(∑ x∈R,cost E x) := by
      have hterm (x : V) (hx : x∈R) : 5+(if x=w then 2 else 0)≤sdeg E x+cost E x := by
        by_cases he : x=w
        · subst x; simpa using hwc
        · rw [if_neg he]
          have := shadow_cost_lower E hs.1 x (hd x) (hmax x)
          omega
      have hh := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter] at hh
      have he : R.filter (fun x => x=w)={w} := by
        ext x
        by_cases h : x=w
        · subst x; simp [hwR]
        · simp [h]
      rw [he] at hh
      simpa [hR] using hh
    have hcut := cut E hs hn v (by omega)
    change 2*degree E v+(∑ x∈R,sdeg E x)≤7+∑ x∈N,sdeg E x at hcut
    have hcost := (disjoint_region_sum_le (cost E) N R hdis).trans hb
    omega
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(high E).card by omega)
    have hv8 : degree E v=8 := by have := (Finset.mem_filter.mp hv).2; have := hmax v; omega
    let N := shadowNeighbors E v
    let R := univ \ closedNeighbors E v
    have hN : N.card=5 := high_degree_shadow_five E hs.1 hs.2.1 v (by omega)
    have hR : R.card=4 := by
      dsimp [R]
      rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,
        closedNeighbors,Finset.card_insert_of_not_mem (not_mem_own_shadow E v),hN]
    have hNu : (∑ x∈N,sdeg E x)≤25 := by
      calc
        _ ≤ ∑ _x∈N,(5:ℕ) := Finset.sum_le_sum (fun x _ => by
          by_contra hn; exact hwide ⟨x,by omega⟩)
        _ = _ := by simp [hN]
    have hRl : 40≤2*(∑ x∈R,sdeg E x)+(∑ x∈R,cost E x) := by
      have h := Finset.sum_le_sum (fun x (_ : x∈R) =>
        shadow_cost_lower E hs.1 x (hd x) (hmax x))
      rw [Finset.sum_add_distrib,← Finset.mul_sum] at h
      simpa [hR] using h
    have hRc := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
      (fun x _ _ => Nat.zero_le (cost E x))).trans hb
    have hcut := cut E hs hn v (by omega)
    change 2*degree E v+(∑ x∈R,sdeg E x)≤7+∑ x∈N,sdeg E x at hcut
    omega

theorem no_regular (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=10) (hD : totalDefect E≤25) (C P : Finset V)
    (h : RegularNineBlock E C P) : False := by
  classical
  let R := univ \ (C ∪ P)
  have hR : R.card=4 := by
    dsimp [R]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,h.block_card_six E C P]
  have hsum : 20≤∑ x∈R,(10-degree E x) := by
    calc
      _ = ∑ _x∈R,(5:ℕ) := by simp [hR]
      _ ≤ _ := Finset.sum_le_sum (fun x hx => by
        have hh := regular_block_exterior_degree_bound E hs C P h x (Finset.mem_sdiff.mp hx).2
        rw [hn] at hh
        norm_num [Nat.choose] at hh
        omega)
  have hblock := (h.defect_bounds E C P).1
  have ht := disjoint_region_sum_le (fun x => 10-degree E x) (C∪P) R
    (Finset.disjoint_sdiff : Disjoint (C∪P) (univ \ (C∪P)))
  change (∑ x∈C∪P, (10-degree E x))+(∑ x∈R, (10-degree E x))≤totalDefect E at ht
  omega

/-- Every degree-nine vertex forces an impossible weighted cut once
the weak-wide cover bounds the total number of low vertices. -/
theorem maxnine_no_nine (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=10) (hD : totalDefect E≤25)
    (hmax : ∀ x, degree E x≤9) : ∀ x, degree E x≤8 := by
  classical
  intro v
  by_contra hn8
  have hv9 : degree E v=9 := by have := hmax v; omega
  have hwitness (y : V) (hy9 : degree E y=9) :
      ∃ a∈shadowNeighbors E y, degree E a≤5 ∧ 6≤sdeg E a :=
    FifteenNine.irregular_nine_has_weak_wide E hs hmax y hy9
      (fun ⟨C,P,_,h⟩ => no_regular E hs hn hD C P h)
  have hcover : ∀ y∈FifteenNine.nine E univ,
      ∃ a∈FifteenNine.weakWide E univ,a∈shadowNeighbors E y := by
    intro y hy
    obtain ⟨a,ha,ha5,haW⟩ := hwitness y (Finset.mem_filter.mp hy).2
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,ha5⟩,haW⟩,ha⟩
  have hycap := FifteenNine.weak_wide_cover_two E hs univ hcover
  change (nine E).card≤2*(weak E).card at hycap
  have hbudget := cost_budget E hn hD hmax
  have hlow := low_cost E
  have hL5 : (low E).card≤5 := by omega
  have weak_neighbor_shadow (a : V) (ha5 : degree E a≤5)
      (ha : a∈shadowNeighbors E v) : 6≥sdeg E a ∧
        sdeg E a+1≤((shadowNeighbors E a).filter (fun x => 8≤degree E x)).card+(low E).card := by
    have hh := low_shadow_partition_bound E a (by omega)
    have hw := FifteenNine.shadow_weighted_budget E hs a
    have hy : 0<((shadowNeighbors E a).filter (fun x => degree E x=9)).card :=
      Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨(shadow_symmetric E v a).mp ha,hv9⟩⟩
    change sdeg E a + ((shadowNeighbors E a).filter (fun x => 8≤degree E x)).card+
      ((shadowNeighbors E a).filter (fun x => degree E x=9)).card ≤ 2*degree E a at hw
    exact ⟨by omega,hh⟩
  obtain ⟨a,ha,ha5,haW⟩ := hwitness v hv9
  have hL4 : 4≤(low E).card := by
    have hpart := (weak_neighbor_shadow a ha5 ha).2
    have hw := FifteenNine.shadow_weighted_budget E hs a
    have hy : 0<((shadowNeighbors E a).filter (fun x => degree E x=9)).card :=
      Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨(shadow_symmetric E v a).mp ha,hv9⟩⟩
    change sdeg E a + ((shadowNeighbors E a).filter (fun x => 8≤degree E x)).card+
      ((shadowNeighbors E a).filter (fun x => degree E x=9)).card ≤ 2*degree E a at hw
    omega
  have hmin (x : V) : 4≤degree E x := by
    by_contra hx
    have he := low_cost_extra E x (by omega)
    omega
  have hsmin (x : V) : 4≤sdeg E x := by
    have hh := shadow_pair_bound E hs.1 x
    change degree E x≤(sdeg E x).choose 2 at hh
    have hx := hmin x
    by_contra h
    have hcases : sdeg E x=0 ∨ sdeg E x=1 ∨ sdeg E x=2 ∨ sdeg E x=3 := by omega
    rcases hcases with h'|h'|h'|h' <;> rw [h'] at hh <;> norm_num [Nat.choose] at hh <;> omega
  let N := shadowNeighbors E v
  let R := univ \ closedNeighbors E v
  have hN : N.card=5 := high_degree_shadow_five E hs.1 hs.2.1 v (by omega)
  have hR : R.card=4 := by
    dsimp [R]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,
      closedNeighbors,Finset.card_insert_of_not_mem (not_mem_own_shadow E v),hN]
  have hdis : Disjoint N R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem hx)
  let flag := fun x : V => if degree E x≤7 then (1:ℕ) else 0
  have hNu : (∑ x∈N,sdeg E x)≤25+∑ x∈N,flag x := by
    calc
      _ ≤ ∑ x∈N,(5+flag x) := by
        apply Finset.sum_le_sum
        intro x hx
        by_cases hx8 : 8≤degree E x
        · have he := high_degree_shadow_five E hs.1 hs.2.1 x hx8
          change sdeg E x=5 at he
          dsimp [flag]
          rw [if_neg (by omega : ¬ degree E x≤7)]
          omega
        · have hxs : sdeg E x≤6 := by
            by_cases hsmall : sdeg E x≤5
            · omega
            · by_cases hx6 : 6≤degree E x
              · exact (strong_wide_shadow E hs x hx6 (by omega)).1.le
              · exact (weak_neighbor_shadow x (by omega) hx).1
          dsimp [flag]
          rw [if_pos (by omega : degree E x≤7)]
          omega
      _ = _ := by rw [Finset.sum_add_distrib]; simp [hN]
  have hRl : 20≤(∑ x∈R,sdeg E x)+(∑ x∈R,flag x) := by
    have ht (x : V) (hx : x∈R) : 5≤sdeg E x+flag x := by
      by_cases hx8 : 8≤degree E x
      · have he := high_degree_shadow_five E hs.1 hs.2.1 x hx8
        change sdeg E x=5 at he
        omega
      · have h := hsmin x
        dsimp [flag]
        rw [if_pos (by omega : degree E x≤7)]
        omega
    have hh := Finset.sum_le_sum ht
    rw [Finset.sum_add_distrib] at hh
    simpa [hR] using hh
  have hsum : (∑ x∈N,flag x)+(∑ x∈R,flag x)≤(low E).card := by
    have hh := disjoint_region_sum_le flag N R hdis
    have he : (∑ x : V,flag x)=(low E).card := by
      unfold flag low
      rw [← Finset.sum_filter]
      simp
    rw [he] at hh
    exact hh
  have hcut := cut E hs hn v (by omega)
  change 2*degree E v+(∑ x∈R,sdeg E x)≤7+∑ x∈N,sdeg E x at hcut
  omega

/-- Complete exclusion, including degree-ten vertices, at order ten
and defect at most twenty-five. -/
theorem impossible (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=10) (hD : totalDefect E≤25) : False := by
  classical
  have hmax : ∀ x, degree E x≤9 := by
    intro x
    have h := degree_le_ten E hs.1 hs.2.1 x
    by_contra hh
    have hx10 : degree E x=10 := by omega
    by_cases hi : IsolatedSet E (closedNeighbors E x)
    · have hcard := small_isolated_ten_edges E hs (by omega) x hx10 hi
      rw [hn] at hcard
      norm_num [Nat.choose] at hcard
      have hd := totalDefect_add_edges E hs.1 hs.2.1
      rw [hn,hcard] at hd
      omega
    · have hd := small_crossing_ten_defect E hs (by omega) x hx10 hi
      omega
  exact maxeight_impossible E hs hn hD (maxnine_no_nine E hs hn hD hmax)

end TenAnalytic

end CampaignII.Berge
#print axioms CampaignII.Berge.TenAnalytic.cut
#print axioms CampaignII.Berge.TenAnalytic.maxeight_impossible
#print axioms CampaignII.Berge.TenAnalytic.maxnine_no_nine
#print axioms CampaignII.Berge.TenAnalytic.impossible
