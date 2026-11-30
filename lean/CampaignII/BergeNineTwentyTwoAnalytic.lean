import CampaignII.BergeTenAnalyticExclusion

/-! The nine-vertex cap-eight obstruction by shadow cut capacity.
No enumeration or external proof certificate is used. -/
namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]
namespace NineTwentyTwo
open TenAnalytic

theorem cut (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V = 9) (v : V) (hv : 8 ≤ degree E v) :
    2*degree E v + (∑ x ∈ univ \ closedNeighbors E v, sdeg E x) ≤
      1 + ∑ x ∈ shadowNeighbors E v, sdeg E x := by
  classical
  let N := shadowNeighbors E v
  let R := univ \ closedNeighbors E v
  have hN : N.card = 5 := high_degree_shadow_five E hs.1 hs.2.1 v hv
  have hvN : v ∉ N := not_mem_own_shadow E v
  have hvR : v ∉ R := by simp [R,closedNeighbors]
  have hR : R.card=3 := by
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
      sdeg E y ≤ 2+(shadowNeighbors E y ∩ N).card := by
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
  change 2*degree E v+ (∑ x ∈ R,sdeg E x) ≤ 1+∑ x ∈ N,sdeg E x
  omega

theorem cost_budget (E : Hypergraph V) (hn : Fintype.card V = 9)
    (hD : totalDefect E ≤ 24) (hmax : ∀ x, degree E x ≤ 9) :
    (∑ x : V, cost E x) ≤ 6+(nine E).card := by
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
  change 9*2+(∑ x : V,cost E x)=totalDefect E+(nine E).card at hsum
  omega

theorem shadow_cost_lower (E : Hypergraph V) (hu : ThreeUniform E)
    (x : V) (hd : 2≤degree E x) (hmax : degree E x≤8) :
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


theorem maxeight_impossible (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=9) (hD : totalDefect E≤24)
    (hmax : ∀ x, degree E x≤8) : False := by
  classical
  let W := univ.filter (fun x : V => 6≤sdeg E x)
  have hY : nine E=∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro x hx
    have h9 := (Finset.mem_filter.mp hx).2
    have := hmax x
    omega
  have hb := cost_budget E hn hD (fun x => by have := hmax x; omega)
  rw [hY,Finset.card_empty,Nat.add_zero] at hb
  have hL := low_cost E
  have hpart : (high E).card+(low E).card=9 := by
    have he : high E = univ \ low E := by
      ext x
      simp only [high,low,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and]
      omega
    rw [he,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,hn]
  have hh : 3≤(high E).card := by omega
  have hd (x : V) : 2≤degree E x := by
    have hc := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)).trans hb
    unfold cost at hc
    omega
  have hWlow (w : V) (hw : w∈W) : degree E w≤7 := by
    have hw' := (Finset.mem_filter.mp hw).2
    by_contra h
    have he := high_degree_shadow_five E hs.1 hs.2.1 w (by omega)
    change 6≤(shadowNeighbors E w).card at hw'
    omega
  have hsupper (x : V) : sdeg E x ≤ 5+cost E x := by
    by_cases h : sdeg E x≤5
    · omega
    · have hxW : x∈W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
      have hx7 := hWlow x hxW
      by_cases h6 : 6≤degree E x
      · have he := (strong_wide_shadow E hs x h6 (by omega)).1
        unfold cost
        omega
      · have he : sdeg E x≤8 := by
          have hsub : shadowNeighbors E x ⊆ univ.erase x := by
            intro y hy
            exact Finset.mem_erase.mpr ⟨fun he => not_mem_own_shadow E x (he ▸ hy),Finset.mem_univ _⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hn] at hcard
          exact hcard
        unfold cost
        omega
  have hRsize (v : V) (hv : v∈high E) :
      (univ \ closedNeighbors E v).card=3 := by
    have hN := high_degree_shadow_five E hs.1 hs.2.1 v (Finset.mem_filter.mp hv).2
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,
      closedNeighbors,Finset.card_insert_of_not_mem (not_mem_own_shadow E v),hN]
  have hNsize (v : V) (hv : v∈high E) : (shadowNeighbors E v).card=5 :=
    high_degree_shadow_five E hs.1 hs.2.1 v (Finset.mem_filter.mp hv).2
  have hRdis (v : V) : Disjoint (shadowNeighbors E v) (univ \ closedNeighbors E v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem hx)
  have hWall (v : V) (hv : v∈high E) : W ⊆ shadowNeighbors E v := by
    intro w hw
    by_contra hwN
    have hw7 := hWlow w hw
    have hv8 : degree E v=8 := by have := (Finset.mem_filter.mp hv).2; have := hmax v; omega
    let N := shadowNeighbors E v
    let R := univ \ closedNeighbors E v
    have hN : N.card=5 := hNsize v hv
    have hR : R.card=3 := hRsize v hv
    have hwv : w≠v := by intro he; rw [he] at hw7; omega
    have hwR : w∈R := Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _,fun h => (Finset.mem_insert.mp h).elim hwv hwN⟩
    have hNu : (∑ x∈N,sdeg E x)≤25+∑ x∈N,cost E x := by
      calc
        _ ≤ ∑ x∈N,(5+cost E x) := Finset.sum_le_sum (fun x _ => hsupper x)
        _ = _ := by rw [Finset.sum_add_distrib]; simp [hN]
    have hwc : 7≤sdeg E w+cost E w := by
      have := (Finset.mem_filter.mp hw).2
      unfold cost
      omega
    have hRl : 17≤ (∑ x∈R,sdeg E x)+(∑ x∈R,cost E x) := by
      have hterm (x : V) (hx : x∈R) : 5+(if x=w then 2 else 0)≤sdeg E x+cost E x := by
        by_cases he : x=w
        · subst x; simpa using hwc
        · rw [if_neg he]
          have := shadow_cost_lower E hs.1 x (hd x) (hmax x)
          omega
      have h := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter] at h
      have he : R.filter (fun x => x=w)={w} := by
        ext x
        by_cases h : x=w
        · subst x; simp [hwR]
        · simp [h]
      rw [he] at h
      simpa [hR] using h
    have hcut := cut E hs hn v (by omega)
    change 2*degree E v+(∑ x∈R,sdeg E x)≤1+∑ x∈N,sdeg E x at hcut
    have hcost := (disjoint_region_sum_le (cost E) N R (hRdis v)).trans hb
    omega
  have hWne : W.Nonempty := by
    by_contra h
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(high E).card by omega)
    have hv8 : degree E v=8 := by have := (Finset.mem_filter.mp hv).2; have := hmax v; omega
    let N := shadowNeighbors E v
    let R := univ \ closedNeighbors E v
    have hN : N.card=5 := hNsize v hv
    have hR : R.card=3 := hRsize v hv
    have hNu : (∑ x∈N,sdeg E x)≤25 := by
      calc
        _ ≤ ∑ _x∈N,(5:ℕ) := Finset.sum_le_sum (fun x _ => by
          by_contra hn
          exact h ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩)
        _ = _ := by simp [hN]
    have hRl : 30≤2*(∑ x∈R,sdeg E x)+(∑ x∈R,cost E x) := by
      have h := Finset.sum_le_sum (fun x (_ : x∈R) =>
        shadow_cost_lower E hs.1 x (hd x) (hmax x))
      rw [Finset.sum_add_distrib,← Finset.mul_sum] at h
      simpa [hR] using h
    have hRc := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
      (fun x _ _ => Nat.zero_le (cost E x))).trans hb
    have hcut := cut E hs hn v (by omega)
    change 2*degree E v+(∑ x∈R,sdeg E x)≤1+∑ x∈N,sdeg E x at hcut
    omega
  obtain ⟨w,hw⟩ := hWne
  have hHle : (high E).card≤4 := by
    by_contra he
    obtain ⟨v,hv,hout⟩ := wide_avoids_some_high E hs w (Finset.mem_filter.mp hw).2 (by omega)
    exact hout (hWall v hv hw)
  have hLge : 5≤(low E).card := by omega
  have hd6 (x : V) : 6≤degree E x := by
    by_contra he
    have hm : x∈weak E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have hp := Finset.card_pos.mpr ⟨x,hm⟩
    omega
  have hWlarge : 4≤W.card := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(high E).card by omega)
    have hv8 : degree E v=8 := by have := (Finset.mem_filter.mp hv).2; have := hmax v; omega
    let N := shadowNeighbors E v
    let R := univ \ closedNeighbors E v
    have hN : N.card=5 := hNsize v hv
    have hR : R.card=3 := hRsize v hv
    have hNu : (∑ x∈N,sdeg E x)≤25+W.card := by
      calc
        _ ≤ ∑ x∈N,(5+(if x∈W then 1 else 0):ℕ) := by
          apply Finset.sum_le_sum
          intro x hx
          by_cases hxW : x∈W
          · rw [if_pos hxW]
            have := (strong_wide_shadow E hs x (hd6 x) (Finset.mem_filter.mp hxW).2).1
            omega
          · rw [if_neg hxW]
            have hn : ¬ 6≤sdeg E x := fun h => hxW (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
            omega
        _ ≤ _ := by
          rw [Finset.sum_add_distrib,← Finset.sum_filter]
          have hsub : N.filter (fun x => x∈W) ⊆ W := fun x hx => (Finset.mem_filter.mp hx).2
          have hc := Finset.card_le_card hsub
          simp [hN]
          omega
    have hpoint (x : V) : 5+(if degree E x≤7 then 1 else 0)≤sdeg E x+cost E x := by
      have hpair := shadow_pair_bound E hs.1 x
      change degree E x≤(sdeg E x).choose 2 at hpair
      have hl := hd6 x
      have hu := hmax x
      by_cases he : 5≤sdeg E x
      · unfold cost; split <;> omega
      · have hc : sdeg E x=0 ∨ sdeg E x=1 ∨ sdeg E x=2 ∨ sdeg E x=3 ∨ sdeg E x=4 := by omega
        unfold cost
        rcases hc with he|he|he|he|he <;> rw [he] at hpair ⊢ <;>
          norm_num [Nat.choose] at hpair <;> split <;> omega
    have hRl : 15+(low E).card≤(∑ x∈R,sdeg E x)+∑ x : V,cost E x := by
      have ht (x : V) (hx : x∈(univ:Finset V)) :
          (if x∈R then 5 else 0)+(if degree E x≤7 then 1 else 0)≤
            (if x∈R then sdeg E x else 0)+cost E x := by
        by_cases he : x∈R
        · rw [if_pos he,if_pos he]
          exact hpoint x
        · rw [if_neg he,if_neg he]
          unfold cost
          split <;> omega
      have h := Finset.sum_le_sum ht
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
        ← Finset.sum_filter,← Finset.sum_filter] at h
      simpa [hR,low] using h
    have hcut := cut E hs hn v (by omega)
    change 2*degree E v+(∑ x∈R,sdeg E x)≤1+∑ x∈N,sdeg E x at hcut
    omega
  have h7wide : ∃ a∈W, degree E a=7 := by
    by_contra he
    have ht (x : V) (hx : x∈(univ:Finset V)) :
        (if degree E x≤7 then 1 else 0)+(if x∈W then 1 else 0)≤cost E x := by
      by_cases hxW : x∈W
      · have hx7 := hWlow x hxW
        have hx6 : degree E x=6 := by
          have hn : degree E x≠7 := fun h => he ⟨x,hxW,h⟩
          have := hd6 x
          omega
        simp [hxW,hx6,cost]
      · rw [if_neg hxW]
        unfold cost
        split <;> omega
    have h := Finset.sum_le_sum ht
    rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter] at h
    have h' : (low E).card+W.card≤∑ x : V,cost E x := by simpa [low] using h
    omega
  obtain ⟨a,ha,h7⟩ := h7wide
  obtain ⟨S,p,hS,hp,hdis,hN,hlink⟩ := degree_seven_wide_link_structure E hs.1 hs.2.1 a h7
    (Finset.mem_filter.mp ha).2
  have hHS : high E⊆S := by
    intro v hv
    have hvN : v∈shadowNeighbors E a := (shadow_symmetric E v a).mp (hWall v hv ha)
    rcases Finset.mem_union.mp (hN ▸ hvN) with h|h
    · exact h
    · have h1 := wide_link_pair_codegree_one E a S p (S.powersetCard 2) hdis hN
        Finset.Subset.rfl hlink v h
      have hl := codegree_one_neighbor_low E hs.1 hs.2.1 a v hvN h1
      have := (Finset.mem_filter.mp hv).2
      omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<(high E).card by omega)
  have hsub : W ∪ (high E).erase v ⊆ shadowNeighbors E v := by
    apply Finset.union_subset (hWall v hv)
    intro x hx
    have hne := (Finset.mem_erase.mp hx).1
    have hxS := hHS (Finset.mem_erase.mp hx).2
    have hvS := hHS hv
    have hp' : ({v,x}:Finset V) ∈ S.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hvS (Finset.singleton_subset_iff.mpr hxS),
        Finset.card_eq_two.mpr ⟨v,x,Ne.symm hne,rfl⟩⟩
    have hm : ({v,x}:Finset V)∈(incident E a).image (fun e => e.erase a) := by
      rw [hlink]
      exact Finset.mem_union_left _ hp'
    have he := link_pair_lifts E a _ hm
    exact shadow_of_edge E _ he v x (by simp) (by simp) hne
  have hdisj : Disjoint W ((high E).erase v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have h7 := hWlow x hx
    have h8 := (Finset.mem_filter.mp (Finset.mem_erase.mp hx').2).2
    omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,Finset.card_erase_of_mem hv,hNsize v hv] at hc
  omega

#print axioms maxeight_impossible
end NineTwentyTwo
end CampaignII.Berge
