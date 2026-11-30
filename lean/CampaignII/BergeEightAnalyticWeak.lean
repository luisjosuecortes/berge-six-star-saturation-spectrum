import CampaignII.BergeEightAnalyticCut

/-! The cap-eight case when no degree-six or seven vertex is wide. -/
namespace CampaignII.Berge.EightAnalytic
open Finset TenAnalytic
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

def wideSet (E : Hypergraph V) : Finset V :=
  univ.filter (fun x => 6≤sdeg E x)

theorem shadow_region_upper (E : Hypergraph V) (N : Finset V) (k : ℕ)
    (h : ∀ x∈wideSet E, sdeg E x≤5+k) :
    (∑ x∈N,sdeg E x)≤5*N.card+k*(wideSet E).card := by
  classical
  calc
    _ ≤ ∑ x∈N,(5+(if x∈wideSet E then k else 0)) := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases he : x∈wideSet E
      · rw [if_pos he]
        exact h x he
      · rw [if_neg he,Nat.add_zero]
        have h' : ¬ 6≤sdeg E x := fun h => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
        omega
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp only [Finset.sum_const,Nat.nsmul_eq_mul]
      have hc := Finset.card_le_card (show N.filter (fun x => x∈wideSet E)⊆wideSet E from
        fun x hx => (Finset.mem_filter.mp hx).2)
      have hh := Nat.mul_le_mul_right k hc
      rw [Nat.mul_comm (wideSet E).card k] at hh
      omega

/-- If no strong wide vertex exists, the weighted cut and the exact
seven-unit cost budget are already contradictory. -/
theorem weak_only_impossible (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=8) (hm : 19≤E.card)
    (hmax : ∀ x,degree E x≤8)
    (hweak : ∀ x∈wideSet E, degree E x≤5) : False := by
  classical
  obtain ⟨v,hv⟩ := exists_eight E hs.1 hn hm hmax
  let N := shadowNeighbors E v
  let R := univ \ closedNeighbors E v
  let W := wideSet E
  have hN : N.card=5 := high_degree_shadow_five E hs.1 hs.2.1 v (by omega)
  have hR : R.card=2 := by
    dsimp [R]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,
      closedNeighbors,Finset.card_insert_of_not_mem (not_mem_own_shadow E v),hN]
  have hcut := eight_cut E hs hn v hv
  change 19+(∑ x∈R,sdeg E x)≤∑ x∈N,sdeg E x at hcut
  have hbudget := eight_cost_budget E hs.1 hn hm hmax
  have hWsub : W⊆weak E := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hweak x hx⟩
  have hwl := Finset.card_le_card hWsub
  have hlow := low_cost E
  by_cases hz : W=∅
  · have hNu := shadow_region_upper E N 0 (fun x hx => by
      change x∈W at hx
      rw [hz] at hx
      exact False.elim (Finset.not_mem_empty _ hx))
    change (∑ x∈N,sdeg E x)≤5*N.card+0*W.card at hNu
    rw [hN,hz] at hNu
    obtain ⟨a,b,hab,hRab⟩ := Finset.card_eq_two.mp hR
    rw [hRab,Finset.sum_insert (by simp [hab]),Finset.sum_singleton] at hcut
    have habD := two_small_shadows E hs.1 a b (hmax a) (hmax b) (by omega)
    have hc := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a,b}:Finset V))
      (fun x _ _ => Nat.zero_le (cost E x))
    rw [Finset.sum_insert (by simp [hab]),Finset.sum_singleton] at hc
    change (8-degree E a)+(8-degree E b)≤∑ x : V,cost E x at hc
    have ha := hmax a
    have hb := hmax b
    omega
  have hWpos : 0<W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
  obtain ⟨w,hw⟩ := Finset.card_pos.mp hWpos
  have hwide : 6≤sdeg E w := (Finset.mem_filter.mp hw).2
  have hL3 : 3≤(low E).card := wide_three_low E hs w hwide
  have hWmax : W.card≤2 := by omega
  have hwide5 (x : V) (hx : x∈W) : degree E x=5 := by
    have h5 := hweak x hx
    have hxwide : 6≤sdeg E x := (Finset.mem_filter.mp hx).2
    have hcharge := weak_wide_low_charge E hs x hxwide h5
    have hmark := low_marked_budget E ({x}:Finset V)
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩))
    simp only [Finset.card_singleton,Finset.sum_singleton] at hmark
    change (low E).card-1+(8-degree E x)≤∑ x : V,cost E x at hmark
    omega
  have hw5 := hwide5 w hw
  by_cases h1 : W.card=1
  · have hW : W={w} := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hw) (by simp [h1]) |>.symm
    have hmark2 (x : V) (hx : x≠w) (hx7 : degree E x≤7) :
        (low E).card-2+cost E w+cost E x≤∑ y : V,cost E y := by
      have hsub : ({w,x}:Finset V)⊆low E := Finset.insert_subset
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx7⟩))
      have h := low_marked_budget E _ hsub
      have hcard : ({w,x}:Finset V).card=2 :=
        Finset.card_eq_two.mpr ⟨w,x,Ne.symm hx,rfl⟩
      rw [hcard,Finset.sum_insert (by simp [Ne.symm hx]),Finset.sum_singleton] at h
      omega
    have hmin5 (x : V) : 5≤degree E x := by
      by_cases hx : x=w
      · rw [hx,hw5]
      · by_contra he
        have hlt : degree E x < 5 := Nat.lt_of_not_ge he
        have h := hmark2 x hx (by omega)
        change (low E).card-2+(8-degree E w)+(8-degree E x)≤∑ y : V,cost E y at h
        omega
    by_cases hs6 : sdeg E w≤6
    · have hNu := shadow_region_upper E N 1 (fun x hx => by
        change x∈W at hx
        rw [hW] at hx
        rw [Finset.mem_singleton.mp hx]
        omega)
      change (∑ x∈N,sdeg E x)≤5*N.card+1*W.card at hNu
      rw [hN,h1] at hNu
      have hRl : 8≤∑ x∈R,sdeg E x := by
        calc
          _ = ∑ _x∈R,(4:ℕ) := by simp [hR]
          _ ≤ _ := Finset.sum_le_sum (fun x _ => shadow_ge_four E hs.1 x (hmin5 x))
      omega
    · have hs7 := shadow_at_most_seven E hn w
      have hcharge := weak_wide_low_charge E hs w hwide (by omega)
      have hL5 : 5≤(low E).card := by omega
      have hminS (x : V) : 5≤sdeg E x := by
        by_cases hx : x=w
        · rw [hx]; omega
        · apply shadow_ge_five E hs.1
          by_contra he
          have hlt : degree E x < 7 := Nat.lt_of_not_ge he
          have h := hmark2 x hx (by omega)
          change (low E).card-2+(8-degree E w)+(8-degree E x)≤∑ y : V,cost E y at h
          omega
      have hNu := shadow_region_upper E N 2 (fun x _ => shadow_at_most_seven E hn x)
      change (∑ x∈N,sdeg E x)≤5*N.card+2*W.card at hNu
      rw [hN,h1] at hNu
      have hRl : 10≤∑ x∈R,sdeg E x := by
        calc
          _ = ∑ _x∈R,(5:ℕ) := by simp [hR]
          _ ≤ _ := Finset.sum_le_sum (fun x _ => hminS x)
      omega
  · have h2 : W.card=2 := by omega
    have hL : (low E).card=3 := by omega
    obtain ⟨a,b,hab,hW⟩ := Finset.card_eq_two.mp h2
    have haW : a∈W := by rw [hW]; simp
    have hbW : b∈W := by rw [hW]; simp
    have ha5 := hwide5 a haW
    have hb5 := hwide5 b hbW
    have hS6 (x : V) (hx : x∈W) : sdeg E x≤6 := by
      have h := weak_wide_low_charge E hs x (Finset.mem_filter.mp hx).2 (hweak x hx)
      rw [hwide5 x hx,hL] at h
      omega
    have hminS (x : V) : 5≤sdeg E x := by
      by_cases hxW : x∈W
      · have h := (Finset.mem_filter.mp hxW).2
        omega
      · apply shadow_ge_five E hs.1
        by_contra he
        have hxa : x≠a := fun h => hxW (h.symm ▸ haW)
        have hxb : x≠b := fun h => hxW (h.symm ▸ hbW)
        have hc := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a,b,x}:Finset V))
          (fun y _ _ => Nat.zero_le (cost E y))
        rw [Finset.sum_insert (by simp [hab,Ne.symm hxa]),
          Finset.sum_insert (by simp [Ne.symm hxb]),Finset.sum_singleton] at hc
        change (8-degree E a)+((8-degree E b)+(8-degree E x))≤∑ y : V,cost E y at hc
        omega
    have hNu := shadow_region_upper E N 1 hS6
    change (∑ x∈N,sdeg E x)≤5*N.card+1*W.card at hNu
    rw [hN,h2] at hNu
    have hRl : 10≤∑ x∈R,sdeg E x := by
      calc
        _ = ∑ _x∈R,(5:ℕ) := by simp [hR]
        _ ≤ _ := Finset.sum_le_sum (fun x _ => hminS x)
    omega

end CampaignII.Berge.EightAnalytic
#print axioms CampaignII.Berge.EightAnalytic.weak_only_impossible
