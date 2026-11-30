import CampaignII.BergeNineSevenWide

/-! The remaining maximum-seven branch. Tight shadow cuts on every
narrow degree-seven center force exact codegrees and incompatible
shadow degrees. No enumeration of hypergraphs is used. -/
namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

namespace NineSeven
open TenAnalytic (sdeg)

/-- The order-nine cut, including its exact codegree consequence
when both cut capacities are tight. -/
theorem narrow_cut (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=9) (v : V) (hv : degree E v=7)
    (hN : (shadowNeighbors E v).card=5) :
    let N := shadowNeighbors E v
    let R := univ \ closedNeighbors E v
    13+(∑ x∈R,sdeg E x)≤∑ x∈N,sdeg E x ∧
      (13+(∑ x∈R,sdeg E x)=∑ x∈N,sdeg E x →
        ∀ x∈N,codegree E v x=(shadowNeighbors E x∩N).card) := by
  classical
  dsimp only
  let N := shadowNeighbors E v
  let R := univ \ closedNeighbors E v
  have hvN : v∉N := not_mem_own_shadow E v
  have hvR : v∉R := by simp [R,closedNeighbors]
  have hR : R.card=3 := by
    dsimp [R]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,
      closedNeighbors,Finset.card_insert_of_not_mem hvN,hN]
  have hterm (x : V) (hx : x∈N) :
      1+(shadowNeighbors E x∩N).card+(shadowNeighbors E x∩R).card≤sdeg E x := by
    let A := shadowNeighbors E x∩N
    let B := shadowNeighbors E x∩R
    have hd : Disjoint A B := by
      apply Finset.disjoint_left.mpr
      intro y hyA hyB
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hyB).2).2
        (Finset.mem_insert_of_mem (Finset.mem_inter.mp hyA).2)
    have hnv : v∉A∪B := by
      intro h
      rcases Finset.mem_union.mp h with h|h
      · exact hvN (Finset.mem_inter.mp h).2
      · exact hvR (Finset.mem_inter.mp h).2
    have hsub : insert v (A∪B)⊆shadowNeighbors E x := Finset.insert_subset
      ((shadow_symmetric E v x).mp hx) (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_not_mem hnv,Finset.card_union_of_disjoint hd] at hc
    change (shadowNeighbors E x∩N).card+(shadowNeighbors E x∩R).card+1≤sdeg E x at hc
    omega
  let f := fun x : V => 1+codegree E v x+(shadowNeighbors E x∩R).card
  have hle (x : V) (hx : x∈N) : f x≤sdeg E x := by
    have h1 := hterm x hx
    have h2 := codegree_le_shadow_inter E hs.1 v x hx
    change codegree E v x≤(shadowNeighbors E x∩N).card at h2
    dsimp [f]
    omega
  have hf : (∑ x∈N,f x)=19+(∑ x∈N,(shadowNeighbors E x∩R).card) := by
    dsimp [f]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,codegree_sum_shadow E hs.1 v,hv]
    have hNc : N.card=5 := hN
    simp [hNc]
  have hupper := Finset.sum_le_sum hle
  rw [hf] at hupper
  have hlow (y : V) (hy : y∈R) : sdeg E y≤2+(shadowNeighbors E y∩N).card := by
    have hyP := (Finset.mem_sdiff.mp hy).2
    have hyN : y∉N := fun h => hyP (Finset.mem_insert_of_mem h)
    have hsub : shadowNeighbors E y⊆R.erase y∪(shadowNeighbors E y∩N) := by
      intro z hz
      by_cases hzN : z∈N
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz,hzN⟩)
      · apply Finset.mem_union_left
        apply Finset.mem_erase.mpr
        refine ⟨fun h => not_mem_own_shadow E y (h ▸ hz),Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩⟩
        intro h
        rcases Finset.mem_insert.mp h with he|he
        · subst z
          exact hyN ((shadow_symmetric E y v).mp hz)
        · exact hzN he
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hy,hR] at hc
    exact hc
  have hlower := Finset.sum_le_sum hlow
  rw [Finset.sum_add_distrib] at hlower
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,hR] at hlower
  have hcut := shadow_cut_count E N R
  change (13+(∑ x∈R,sdeg E x)≤∑ x∈N,sdeg E x) ∧
    (13+(∑ x∈R,sdeg E x)=∑ x∈N,sdeg E x →
        ∀ x∈N,codegree E v x=(shadowNeighbors E x∩N).card)
  refine ⟨by omega,?_⟩
  intro heq x hx
  have hsum : (∑ x∈N,f x)=∑ x∈N,sdeg E x := by rw [hf]; omega
  have hxEq : f x=sdeg E x := by
    apply Classical.byContradiction
    intro hh
    have hlt : f x<sdeg E x := lt_of_le_of_ne (hle x hx) hh
    have ht := Finset.sum_lt_sum hle ⟨x,hx,hlt⟩
    omega
  have hh := hterm x hx
  have hh' := codegree_le_shadow_inter E hs.1 v x hx
  change codegree E v x≤(shadowNeighbors E x∩N).card at hh'
  dsimp [f] at hxEq
  omega

/-- A budget of at most three units forces both regional inequalities
to be exact. The weight may assign a special larger value to one weak
vertex; it is otherwise arbitrary. -/
theorem tight_weight (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=9) (v : V) (hv : degree E v=7)
    (hN : (shadowNeighbors E v).card=5) (f : V→ℕ)
    (hup : ∀ x∈shadowNeighbors E v,sdeg E x≤5+f x)
    (hlo : ∀ x∈univ\closedNeighbors E v,5≤sdeg E x+f x)
    (hb : (∑ x : V,f x)≤3) :
    3≤(∑ x : V,f x) ∧
    (∀ x∈shadowNeighbors E v,sdeg E x=5+f x) ∧
    (∀ x∈univ\closedNeighbors E v,sdeg E x+f x=5) ∧
    (∀ x∈shadowNeighbors E v,codegree E v x=(shadowNeighbors E x∩shadowNeighbors E v).card) := by
  classical
  let N := shadowNeighbors E v
  let R := univ\closedNeighbors E v
  have hR : R.card=3 := by
    dsimp [R]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,
      closedNeighbors,Finset.card_insert_of_not_mem (not_mem_own_shadow E v),hN]
  have hdis : Disjoint N R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem hx)
  have hc := TenAnalytic.disjoint_region_sum_le f N R hdis
  have hNc : N.card=5 := hN
  have hu : (∑ x∈N,sdeg E x)≤∑ x∈N,(5+f x) := Finset.sum_le_sum hup
  have hl : (∑ _x∈R,(5:ℕ))≤∑ x∈R,(sdeg E x+f x) := Finset.sum_le_sum hlo
  rw [Finset.sum_add_distrib] at hu hl
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,hNc,hR] at hu hl
  have hcut := narrow_cut E hs hn v hv hN
  change 13+(∑ x∈R,sdeg E x)≤∑ x∈N,sdeg E x ∧
    (13+(∑ x∈R,sdeg E x)=∑ x∈N,sdeg E x→
      ∀ x∈N,codegree E v x=(shadowNeighbors E x∩N).card) at hcut
  have hu' : (∑ x∈N,sdeg E x)=∑ x∈N,(5+f x) := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,hNc]
    omega
  have hl' : (∑ _x∈R,(5:ℕ))=∑ x∈R,(sdeg E x+f x) := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,hR]
    omega
  have hcut' : 13+(∑ x∈R,sdeg E x)=∑ x∈N,sdeg E x := by omega
  refine ⟨by omega,?_,?_,hcut.2 hcut'⟩
  · intro x hx
    apply Classical.byContradiction
    intro h
    have ht : (∑ x∈N,sdeg E x)<∑ x∈N,(5+f x) := Finset.sum_lt_sum hup ⟨x,hx,lt_of_le_of_ne (hup x hx) h⟩
    omega
  · intro x hx
    apply Classical.byContradiction
    intro h
    have ht : (∑ _x∈R,(5:ℕ))<∑ x∈R,(sdeg E x+f x) := Finset.sum_lt_sum hlo ⟨x,hx,lt_of_le_of_ne (hlo x hx) (Ne.symm h)⟩
    omega

/-- A strong vertex's shadow deviations are bounded by its deficit
from seven, after ruling out wide-seven centers. -/
theorem strong_shadow_budget (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (x : V) (h6 : 6≤degree E x) (hmax : degree E x≤7)
    (hnarrow : degree E x=7→sdeg E x≤5) :
    sdeg E x≤5+cost E x ∧ 5≤sdeg E x+cost E x := by
  have hpair := shadow_pair_bound E hs.1 x
  change degree E x≤(sdeg E x).choose 2 at hpair
  have h4 : 4≤sdeg E x := by
    by_contra h
    have hc : sdeg E x=0∨sdeg E x=1∨sdeg E x=2∨sdeg E x=3 := by omega
    rcases hc with he|he|he|he <;> rw [he] at hpair <;> norm_num [Nat.choose] at hpair <;> omega
  by_cases h7 : degree E x=7
  · have hn := hnarrow h7
    have h5 : 5≤sdeg E x := by
      by_contra h
      have he : sdeg E x=4 := by omega
      rw [he] at hpair
      norm_num [Nat.choose] at hpair
      omega
    unfold cost
    omega
  · have hupper : sdeg E x≤6 := by
      by_cases hw : 6≤sdeg E x
      · exact (TenAnalytic.strong_wide_shadow E hs x h6 hw).1.le
      · omega
    unfold cost
    omega

theorem shadow_ge_four (E : Hypergraph V) (hu : ThreeUniform E)
    (x : V) (h4 : 4≤degree E x) : 4≤sdeg E x := by
  have hpair := shadow_pair_bound E hu x
  change degree E x≤(sdeg E x).choose 2 at hpair
  by_contra h
  have hc : sdeg E x=0∨sdeg E x=1∨sdeg E x=2∨sdeg E x=3 := by omega
  rcases hc with he|he|he|he <;> rw [he] at hpair <;> norm_num [Nat.choose] at hpair <;> omega

theorem shadow_le_eight (E : Hypergraph V) (hn : Fintype.card V=9) (x : V) :
    sdeg E x≤8 := by
  have hsub : shadowNeighbors E x⊆(univ : Finset V).erase x := fun y hy =>
    Finset.mem_erase.mpr ⟨fun he => not_mem_own_shadow E x (he ▸ hy),Finset.mem_univ _⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ,hn] at hc
  exact hc

def sevens (E : Hypergraph V) : Finset V := univ.filter (fun x => degree E x=7)
def below (E : Hypergraph V) : Finset V := univ.filter (fun x => degree E x≤6)

theorem seven_partition (E : Hypergraph V) (hn : Fintype.card V=9)
    (hmax : ∀ x,degree E x≤7) : (sevens E).card+(below E).card=9 := by
  classical
  have he : sevens E=univ\below E := by
    ext x
    have hh := hmax x
    simp only [sevens,below,Finset.mem_filter,Finset.mem_sdiff,Finset.mem_univ,true_and]
    omega
  rw [he,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,hn]

theorem low_avoiding_sevens_bound (E : Hypergraph V) (hmax : ∀ x,degree E x≤7)
    (x : V) (hx : x∈below E)
    (havoid : ∀ v∈sevens E,x∉shadowNeighbors E v) :
    sdeg E x+1≤(below E).card := by
  have hsub : shadowNeighbors E x⊆(below E).erase x := by
    intro y hy
    have hy6 : degree E y≤6 := by
      by_contra hh
      have h7 : degree E y=7 := by have := hmax y; omega
      exact havoid y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h7⟩)
        ((shadow_symmetric E x y).mp hy)
    exact Finset.mem_erase.mpr ⟨fun he => not_mem_own_shadow E x (he ▸ hy),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy6⟩⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hx] at hc
  have hp := Finset.card_pos.mpr ⟨x,hx⟩
  change sdeg E x≤_ at hc
  omega

theorem sees_all_sevens (E : Hypergraph V) (hmax : ∀ x,degree E x≤7)
    (x : V) (hx6 : degree E x=6) (hL : (below E).card≤3)
    (hN : ∀ v∈sevens E,x∈shadowNeighbors E v→sdeg E x=6)
    (hR : ∀ v∈sevens E,x∉shadowNeighbors E v→sdeg E x=4)
    (hmin : 4≤sdeg E x) :
    sdeg E x=6 ∧ sevens E⊆shadowNeighbors E x := by
  classical
  have hex : ∃ v∈sevens E,x∈shadowNeighbors E v := by
    by_contra h
    have hc := low_avoiding_sevens_bound E hmax x
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
      (fun v hv hx => h ⟨v,hv,hx⟩)
    omega
  obtain ⟨v,hv,hx⟩ := hex
  have h6 := hN v hv hx
  refine ⟨h6,?_⟩
  intro y hy
  by_contra hh
  have h4 := hR y hy (fun hm => hh ((shadow_symmetric E y x).mp hm))
  omega

theorem replace_cost_sum (E : Hypergraph V) (w : V) (k : ℕ) :
    (∑ x : V,(if x=w then k else cost E x))+cost E w=
      (∑ x : V,cost E x)+k := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ w),
    ← Finset.sum_erase_add _ (cost E) (Finset.mem_univ w)]
  have h : (∑ x∈(univ : Finset V).erase w,(if x=w then k else cost E x))=
      ∑ x∈(univ : Finset V).erase w,cost E x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_neg (Finset.mem_erase.mp hx).1]
  rw [h]
  simp
  omega

/-- No weak vertices: the three degree-six vertices must be wide
and see all six degree-seven vertices. Their exceptional pairs then
contradict the tight cut at a degree-seven center. -/
theorem no_weak_impossible (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=9) (hcost : (∑ x : V,cost E x)=3)
    (hmax : ∀ x,degree E x≤7) (hmin : ∀ x,6≤degree E x)
    (hseven : ∀ v∈sevens E,sdeg E v=5) : False := by
  classical
  have hL : (below E).card=3 := by
    have he : (∑ x : V,cost E x)=∑ x : V,(if degree E x≤6 then 1 else 0:ℕ) := by
      apply Finset.sum_congr rfl
      intro x _
      unfold cost
      have := hmax x
      have := hmin x
      split <;> omega
    rw [← Finset.sum_filter] at he
    simpa [below,hcost] using he.symm
  have hH : (sevens E).card=6 := by
    have h := seven_partition E hn hmax
    omega
  have hstrong (x : V) : sdeg E x≤5+cost E x ∧ 5≤sdeg E x+cost E x :=
    strong_shadow_budget E hs x (hmin x) (hmax x) (fun h =>
      (hseven x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).le)
  have htight (v : V) (hv : v∈sevens E) :=
    tight_weight E hs hn v (Finset.mem_filter.mp hv).2 (hseven v hv)
      (cost E) (fun x _ => (hstrong x).1) (fun x _ => (hstrong x).2) hcost.le
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<(below E).card by omega)
  have hw6 : degree E w=6 := by have := (Finset.mem_filter.mp hw).2; have := hmin w; omega
  have hwc : cost E w=1 := by unfold cost; omega
  have hwall := sees_all_sevens E hmax w hw6 hL.le
    (fun v hv hx => by have hh := (htight v hv).2.1 w hx; omega)
    (fun v hv hx => by
      have hv7 := (Finset.mem_filter.mp hv).2
      have hwR : w∈univ\closedNeighbors E v := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _,fun hh => (Finset.mem_insert.mp hh).elim
          (fun he => by rw [he] at hw6; omega) hx⟩
      have hh := (htight v hv).2.2.1 w hwR
      omega)
    (shadow_ge_four E hs.1 w (by omega))
  have hweq : sevens E=shadowNeighbors E w :=
    Finset.eq_of_subset_of_card_le hwall.2 (by change sdeg E w≤(sevens E).card; omega)
  obtain ⟨S,p,L,hS,hp,hd,hN,hLsub,_,hlink⟩ :=
    wide_link_six_seven E hs.1 hs.2.1 w (by omega) (show 6≤sdeg E w by omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<p.card by omega)
  have haN : a∈shadowNeighbors E w := by rw [hN]; exact Finset.mem_union_right _ ha
  have haH : a∈sevens E := hweq.symm ▸ haN
  have h1 := wide_link_pair_codegree_one E w S p L hd hN hLsub hlink a ha
  have hwN : w∈shadowNeighbors E a := (shadow_symmetric E w a).mp haN
  have he := (htight a haH).2.2.2 w hwN
  rw [codegree_symm E a w,h1,← hweq] at he
  rw [Finset.inter_comm] at he
  have hsub : shadowNeighbors E a⊆(shadowNeighbors E a∩sevens E)∪below E := by
    intro x hx
    by_cases hx7 : degree E x=7
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx7⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := hmax x; omega⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have ha5 := hseven a haH
  change sdeg E a≤_ at hc
  omega

/-- The weak case: the unique weak vertex must become universal, and
then exact cut codegrees exceed its degree budget. -/
theorem weak_impossible (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=9) (hcost : (∑ x : V,cost E x)=3)
    (hmax : ∀ x,degree E x≤7) (hmin : ∀ x,4≤degree E x)
    (hseven : ∀ v∈sevens E,sdeg E v=5) (w : V) (hw : degree E w≤5) : False := by
  classical
  let H := sevens E
  let L := below E
  have hwL : w∈L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
  have hwcost : 2≤cost E w := by unfold cost; omega
  have hwSmin := shadow_ge_four E hs.1 w (hmin w)
  have hwSmax := shadow_le_eight E hn w
  have hJ := weak_card_le_one E (univ : Finset V) hcost
  have hstrong (x : V) (hx : x≠w) : 6≤degree E x := by
    by_contra h
    have hsub : ({w,x}:Finset V)⊆(univ.filter (fun a : V => degree E a≤5)) :=
      Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩)
        (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩))
    have hc := Finset.card_le_card hsub
    rw [Finset.card_eq_two.mpr ⟨w,x,Ne.symm hx,rfl⟩] at hc
    omega
  have hL : L.card≤2 := by
    have hc : L.card+1≤∑ x : V,cost E x := by
      calc
        _ = ∑ x : V,((if degree E x≤6 then 1 else 0)+(if x=w then 1 else 0):ℕ) := by
          rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
          have he : (univ.filter (fun x : V => x=w))={w} := by ext x; simp
          rw [he]
          simp [L,below]
        _ ≤ _ := Finset.sum_le_sum (fun x _ => by
          by_cases he : x=w
          · subst x
            simp only [if_pos (show degree E w≤6 by omega),if_true]
            omega
          · rw [if_neg he]
            unfold cost
            split <;> omega)
    omega
  have hH : 7≤H.card := by
    have hh := seven_partition E hn hmax
    change H.card+L.card=9 at hh
    omega
  have hstrongb (x : V) (hx : x≠w) : sdeg E x≤5+cost E x ∧ 5≤sdeg E x+cost E x :=
    strong_shadow_budget E hs x (hstrong x hx) (hmax x) (fun h =>
      (hseven x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).le)
  have hwseen (v : V) (hv : v∈H) : w∈shadowNeighbors E v := by
    by_contra hwN
    let f := fun x : V => if x=w then 1 else cost E x
    have hfb := replace_cost_sum E w 1
    change (∑ x : V,f x)+cost E w=(∑ x : V,cost E x)+1 at hfb
    have hfs : (∑ x : V,f x)≤2 := by omega
    have hu : ∀ x∈shadowNeighbors E v,sdeg E x≤5+f x := by
      intro x hx
      have hne : x≠w := fun he => hwN (he ▸ hx)
      simpa [f,hne] using (hstrongb x hne).1
    have hl : ∀ x∈univ\closedNeighbors E v,5≤sdeg E x+f x := by
      intro x hx
      by_cases he : x=w
      · subst x
        have he : f w=1 := by simp [f]
        rw [he]
        omega
      · simpa [f,he] using (hstrongb x he).2
    have hh := tight_weight E hs hn v (Finset.mem_filter.mp hv).2 (hseven v hv) f hu hl (by omega)
    omega
  have hHsub : H⊆shadowNeighbors E w := fun v hv => (shadow_symmetric E v w).mp (hwseen v hv)
  have hc := Finset.card_le_card hHsub
  change H.card≤sdeg E w at hc
  have hw7 : 7≤sdeg E w := by omega
  by_cases hw7eq : sdeg E w=7
  · let f := fun x : V => if x=w then 2 else cost E x
    have hfb := replace_cost_sum E w 2
    change (∑ x : V,f x)+cost E w=(∑ x : V,cost E x)+2 at hfb
    have hfs : (∑ x : V,f x)≤3 := by omega
    have htight (v : V) (hv : v∈H) := tight_weight E hs hn v
      (Finset.mem_filter.mp hv).2 (hseven v hv) f
      (fun x hx => by
        by_cases he : x=w
        · subst x; simp [f,hw7eq]
        · simpa [f,he] using (hstrongb x he).1)
      (fun x hx => by
        have hne : x≠w := fun he => (Finset.mem_sdiff.mp hx).2
          (Finset.mem_insert_of_mem (he.symm ▸ hwseen v hv))
        simpa [f,hne] using (hstrongb x hne).2) hfs
    have hsub : L⊆{w} := by
      intro x hx
      apply Classical.byContradiction
      intro hnot
      have hxne : x≠w := fun he => hnot (Finset.mem_singleton.mpr he)
      have hx6 : degree E x=6 := by have := hstrong x hxne; have := (Finset.mem_filter.mp hx).2; omega
      have hxc : cost E x=1 := by unfold cost; omega
      have hxf : f x=1 := by simp [f,hxne,hxc]
      have hh := sees_all_sevens E hmax x hx6 (by change L.card≤3; omega : (below E).card≤3)
        (fun v hv hm => by have h := (htight v hv).2.1 x hm; omega)
        (fun v hv hm => by
          have hv7 := (Finset.mem_filter.mp hv).2
          have hxR : x∈univ\closedNeighbors E v := Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _,fun hh => (Finset.mem_insert.mp hh).elim
              (fun he => by rw [he] at hx6; omega) hm⟩
          have h := (htight v hv).2.2.1 x hxR
          omega)
        (shadow_ge_four E hs.1 x (by omega))
      have hl := Finset.card_le_card hh.2
      change H.card≤sdeg E x at hl
      omega
    have hL1 := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hL1
    have hpart := seven_partition E hn hmax
    change H.card+L.card=9 at hpart
    omega
  have hw8 : sdeg E w=8 := by omega
  let f := fun x : V => if x=w then (3:ℕ) else 0
  have hf3 : (∑ x : V,f x)=3 := by
    dsimp [f]
    rw [← Finset.sum_filter]
    have he : (univ.filter (fun x : V => x=w))={w} := by ext x; simp
    rw [he]
    simp
  have hothers (x : V) (hxne : x≠w) : sdeg E x=5 := by
    apply Classical.byContradiction
    intro hneq
    have hx6 : degree E x=6 := by
      have hh := hstrong x hxne
      have hm := hmax x
      apply Classical.byContradiction
      intro he
      have h7 : degree E x=7 := by omega
      exact hneq (hseven x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h7⟩))
    have hxL : x∈L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have hxlo := shadow_ge_four E hs.1 x (by omega)
    have hxc : cost E x=1 := by unfold cost; omega
    have hxup := (hstrongb x hxne).1
    have hLpair : L={w,x} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hwL (Finset.singleton_subset_iff.mpr hxL))
      rw [Finset.card_eq_two.mpr ⟨w,x,Ne.symm hxne,rfl⟩]
      exact hL
    have hnormal (y : V) (hyw : y≠w) (hyx : y≠x) : sdeg E y=5 := by
      have hy7 : degree E y=7 := by
        apply Classical.byContradiction
        intro h
        have h6 : degree E y≤6 := by have := hmax y; omega
        have hm : y∈L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h6⟩
        rw [hLpair] at hm
        rcases Finset.mem_insert.mp hm with hh|hh
        · exact hyw hh
        · exact hyx (Finset.mem_singleton.mp hh)
      exact hseven y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy7⟩)
    have hcases : sdeg E x=4∨sdeg E x=6 := by omega
    have hex : ∃ v∈H,(sdeg E x=4 ∧ x∈shadowNeighbors E v)∨
        (sdeg E x=6 ∧ x∉shadowNeighbors E v) := by
      rcases hcases with h4|h6
      · have hsome : ∃ v∈H,x∈shadowNeighbors E v := by
          apply Classical.byContradiction
          intro hh
          have h := low_avoiding_sevens_bound E hmax x hxL (fun v hv hm => hh ⟨v,hv,hm⟩)
          change sdeg E x+1≤L.card at h
          omega
        obtain ⟨v,hv,hm⟩ := hsome
        exact ⟨v,hv,Or.inl ⟨h4,hm⟩⟩
      · have hh : ¬H⊆shadowNeighbors E x := by
          intro hh
          have hc := Finset.card_le_card hh
          change H.card≤sdeg E x at hc
          omega
        obtain ⟨v,hv,hm⟩ := Finset.not_subset.mp hh
        exact ⟨v,hv,Or.inr ⟨h6,fun he => hm ((shadow_symmetric E v x).mp he)⟩⟩
    obtain ⟨v,hv,hcase⟩ := hex
    have hv7 := (Finset.mem_filter.mp hv).2
    have hwN := hwseen v hv
    have hu : ∀ y∈shadowNeighbors E v,sdeg E y≤5+f y := by
      intro y hy
      by_cases hyw : y=w
      · subst y; simp [f,hw8]
      · by_cases hyx : y=x
        · subst y
          rcases hcase with h4|h6
          · simp [f,hxne,h4.1]
          · exact False.elim (h6.2 hy)
        · simp [f,hyw,hnormal y hyw hyx]
    have hl : ∀ y∈univ\closedNeighbors E v,5≤sdeg E y+f y := by
      intro y hy
      have hyw : y≠w := fun he => (Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem (he.symm ▸ hwN))
      by_cases hyx : y=x
      · subst y
        rcases hcase with h4|h6
        · exact False.elim ((Finset.mem_sdiff.mp hy).2 (Finset.mem_insert_of_mem h4.2))
        · simp [f,hxne,h6.1]
      · simp [f,hyw,hnormal y hyw hyx]
    have ht := tight_weight E hs hn v hv7 (hseven v hv) f hu hl hf3.le
    rcases hcase with h4|h6
    · have hh := ht.2.1 x h4.2
      simp [f,hxne,h4.1] at hh
    · have hxR : x∈univ\closedNeighbors E v := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _,fun hh => (Finset.mem_insert.mp hh).elim
          (fun he => by rw [he] at hx6; omega) h6.2⟩
      have hh := ht.2.2.1 x hxR
      simp [f,hxne,h6.1] at hh
  have hwuniv : shadowNeighbors E w=(univ : Finset V).erase w := by
    have hsub : shadowNeighbors E w⊆(univ : Finset V).erase w := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun he => not_mem_own_shadow E w (he ▸ hx),Finset.mem_univ _⟩
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ w),Finset.card_univ,hn]
    exact hw8.ge
  have hc4 (v : V) (hv : v∈H) : codegree E w v=4 := by
    have hwN := hwseen v hv
    have ht := tight_weight E hs hn v (Finset.mem_filter.mp hv).2 (hseven v hv) f
      (fun x hx => by by_cases he : x=w
                      · subst x; simp [f,hw8]
                      · simp [f,he,hothers x he])
      (fun x hx => by
        have he : x≠w := fun hh => (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (hh.symm ▸ hwN))
        simp [f,he,hothers x he]) hf3.le
    have hh := ht.2.2.2 w hwN
    have heq : shadowNeighbors E w∩shadowNeighbors E v=(shadowNeighbors E v).erase w := by
      rw [hwuniv]
      ext x
      simp [and_comm]
    have hcard : (shadowNeighbors E v).card=5 := hseven v hv
    rw [heq,Finset.card_erase_of_mem hwN,hcard,codegree_symm] at hh
    exact hh
  have hsum : 4*H.card≤2*degree E w := by
    calc
      _ = ∑ _x∈H,(4:ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ x∈H,codegree E w x := Finset.sum_le_sum (fun x hx => (hc4 x hx).ge)
      _ ≤ ∑ x∈shadowNeighbors E w,codegree E w x :=
        Finset.sum_le_sum_of_subset_of_nonneg hHsub (fun _ _ _ => Nat.zero_le _)
      _ = _ := codegree_sum_shadow E hs.1 w
  omega

/-- Complete order-nine, twenty-edge obstruction under the maximum
degree seven hypothesis. -/
theorem maxseven_impossible (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=9) (hm : E.card=20) (hmax : ∀ x,degree E x≤7) : False := by
  classical
  have hcost := cost_sum E hs hn hm hmax
  have hmin (x : V) : 4≤degree E x := by
    have hh := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x) (f:=cost E)
    rw [hcost] at hh
    unfold cost at hh
    omega
  have hseven (v : V) (hv : v∈sevens E) : sdeg E v=5 := by
    have hv7 := (Finset.mem_filter.mp hv).2
    have hupper : sdeg E v≤5 := by
      by_contra h
      exact wide_seven_impossible E hs hn hm hmax v hv7 (by change 6≤sdeg E v; omega)
    have hl := shadow_ge_four E hs.1 v (by omega)
    have hp := shadow_pair_bound E hs.1 v
    change degree E v≤(sdeg E v).choose 2 at hp
    by_contra h
    have he : sdeg E v=4 := by omega
    rw [he] at hp
    norm_num [Nat.choose] at hp
    omega
  by_cases hex : ∃ w,degree E w≤5
  · obtain ⟨w,hw⟩ := hex
    exact weak_impossible E hs hn hcost hmax hmin hseven w hw
  · exact no_weak_impossible E hs hn hcost hmax
      (fun x => by by_contra hh; exact hex ⟨x,by omega⟩) hseven

end NineSeven
end CampaignII.Berge
#print axioms CampaignII.Berge.NineSeven.narrow_cut
#print axioms CampaignII.Berge.NineSeven.tight_weight
#print axioms CampaignII.Berge.NineSeven.no_weak_impossible
#print axioms CampaignII.Berge.NineSeven.weak_impossible
#print axioms CampaignII.Berge.NineSeven.maxseven_impossible
