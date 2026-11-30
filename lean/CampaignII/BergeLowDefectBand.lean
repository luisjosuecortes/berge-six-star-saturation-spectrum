import CampaignII.BergeSmallOrderConstraints
import CampaignII.BergeResidualSharpBound
import CampaignII.BergeArbitrarySeedComposition
import CampaignII.BergeDenseResidueSeeds7
import Mathlib.Tactic.IntervalCases

/-! Exact first arbitrary-order defect band, using a weighted wide-neighbor
budget and the regular-block structure. No enumeration of hypergraphs. -/
namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

namespace LowDefect

def nine (E : Hypergraph V) : Finset V := univ.filter (fun v => degree E v = 9)
def belowEight (E : Hypergraph V) : Finset V := univ.filter (fun v => degree E v ≤ 8)
def low (E : Hypergraph V) : Finset V := univ.filter (fun v => degree E v ≤ 7)
def six (E : Hypergraph V) : Finset V := univ.filter (fun v => degree E v ≤ 6)
def weak (E : Hypergraph V) : Finset V := univ.filter (fun v => degree E v ≤ 5)
def strongWide (E : Hypergraph V) : Finset V :=
  (low E \ weak E).filter (fun v => 6 ≤ (shadowNeighbors E v).card)
def weakWide (E : Hypergraph V) : Finset V :=
  (weak E).filter (fun v => 6 ≤ (shadowNeighbors E v).card)

theorem weak_subset_six (E : Hypergraph V) : weak E ⊆ six E := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := (Finset.mem_filter.mp hx).2; omega⟩

theorem six_subset_low (E : Hypergraph V) : six E ⊆ low E := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := (Finset.mem_filter.mp hx).2; omega⟩

theorem low_subset_belowEight (E : Hypergraph V) : low E ⊆ belowEight E := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := (Finset.mem_filter.mp hx).2; omega⟩

theorem nine_belowEight_sum (E : Hypergraph V) (hmax : ∀ v, degree E v ≤ 9) :
    (nine E).card+(belowEight E).card=Fintype.card V := by
  have h : nine E = univ \ belowEight E := by
    ext v
    simp only [nine,belowEight,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
    have := hmax v
    omega
  rw [h,← Finset.card_univ]
  exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)

theorem threshold_budget (E : Hypergraph V) (hmax : ∀ v, degree E v ≤ 9) :
    Fintype.card V+(belowEight E).card+(low E).card+(six E).card+(weak E).card ≤
      totalDefect E := by
  have h := residual_degree_budget_five E (Finset.univ : Finset V) (fun v _ => hmax v)
  simpa only [Finset.card_univ,belowEight,low,six,weak] using h

/-- Narrow low vertices cover no degree-nine vertex in this count.
Strong and weak wide vertices have distinct capacities, four and two. -/
theorem weighted_nine_cover (E : Hypergraph V) (hs : BergeSixStarSaturated E) :
    (nine E).card ≤ 4*(strongWide E).card+2*(weakWide E).card := by
  classical
  let S := strongWide E
  let T := weakWide E
  let N (v : V) := (shadowNeighbors E v).filter (fun u => degree E u = 9)
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro v hv ht
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).2 (Finset.mem_filter.mp ht).1
  have hcover : nine E ⊆ (S ∪ T).biUnion N := by
    intro v hv
    have h9 := (Finset.mem_filter.mp hv).2
    obtain ⟨u,hu,hwide⟩ := degree_nine_has_wide_neighbor E hs v h9
    have hu7 : degree E u ≤ 7 := by
      by_contra hh
      have h5 := high_degree_shadow_five E hs.1 hs.2.1 u (by omega)
      omega
    have huL : u ∈ low E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu7⟩
    have huU : u ∈ S ∪ T := by
      by_cases huJ : u ∈ weak E
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huJ,hwide⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨huL,huJ⟩,hwide⟩)
    exact Finset.mem_biUnion.mpr ⟨u,huU,Finset.mem_filter.mpr
      ⟨(shadow_symmetric E v u).mp hu,h9⟩⟩
  have hS : ∑ u ∈ S, (N u).card ≤ 4*S.card := by
    calc
      _ ≤ ∑ _u ∈ S, (4:ℕ) := by
        apply Finset.sum_le_sum
        intro u hu
        have hu7 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1).2
        exact low_degree_nine_neighbor_bound E hs.1 hs.2.1 u hu7
      _ = _ := by simp [Nat.mul_comm]
  have hT : ∑ u ∈ T, (N u).card ≤ 2*T.card := by
    calc
      _ ≤ ∑ _u ∈ T, (2:ℕ) := by
        apply Finset.sum_le_sum
        intro u hu
        exact weak_wide_nine_neighbor_bound E hs u
          (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2 (Finset.mem_filter.mp hu).2
      _ = _ := by simp [Nat.mul_comm]
  have h := (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  rw [Finset.sum_union hd] at h
  change (nine E).card ≤ 4*S.card+2*T.card
  omega

theorem strongWide_card_le (E : Hypergraph V) :
    (strongWide E).card+(weak E).card ≤ (low E).card := by
  have hsub : strongWide E ⊆ low E \ weak E := Finset.filter_subset _ _
  have hc := Finset.card_le_card hsub
  have hd := Finset.card_sdiff_add_card_eq_card ((weak_subset_six E).trans (six_subset_low E))
  omega

theorem weighted_nine_low (E : Hypergraph V) (hs : BergeSixStarSaturated E) :
    (nine E).card+2*(weak E).card ≤ 4*(low E).card := by
  have h := weighted_nine_cover E hs
  have hS := strongWide_card_le E
  have hT : (weakWide E).card ≤ (weak E).card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- The near-dense budget D≤n+9 severely restricts the threshold counts
whenever a weak vertex and a degree-nine vertex both occur. -/
theorem weak_profile (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hmax : ∀ v, degree E v ≤ 9) (hD : totalDefect E ≤ Fintype.card V+9)
    (h9 : (nine E).Nonempty) (hj : (weak E).Nonempty) :
    (low E).card=3 ∧ (weak E).card=1 ∧ (belowEight E).card≤4 := by
  have hJ := Finset.card_pos.mpr hj
  obtain ⟨v,hv⟩ := h9
  obtain ⟨u,_,hw⟩ := degree_nine_has_wide_neighbor E hs v (Finset.mem_filter.mp hv).2
  have hL : 3 ≤ (low E).card := wide_three_low E hs u hw
  have h1 := Finset.card_le_card (weak_subset_six E)
  have h2 := Finset.card_le_card (six_subset_low E)
  have h3 := Finset.card_le_card (low_subset_belowEight E)
  have hb := threshold_budget E hmax
  omega

omit [Fintype V] in
private theorem codegree_positive (E : Hypergraph V) (v u : V)
    (h : u ∈ shadowNeighbors E v) : 1 ≤ codegree E v u := by
  obtain ⟨e,he,hve,hue,_⟩ := (mem_shadowNeighbors E v u).mp h
  exact Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨he,hve⟩,hue⟩⟩

/-- If there are just three low vertices and at most four vertices of
degree below nine, a weak wide vertex is impossible. Its six or more
neighbors include at least four high neighbors, using all ten available
codegree incidences, so all those high neighbors would have degree eight. -/
theorem no_weak_wide_of_profile (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hmax : ∀ v, degree E v ≤ 9)
    (hL : (low E).card=3) (hW : (belowEight E).card≤4) :
    (weakWide E) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨haJ,haWide⟩ := Finset.mem_filter.mp ha
  have ha5 := (Finset.mem_filter.mp haJ).2
  let N := shadowNeighbors E a
  let H := N \ low E
  let Y := N.filter (fun x => degree E x = 9)
  have haL : a ∈ low E := ((weak_subset_six E).trans (six_subset_low E)) haJ
  have hNL : (N ∩ low E).card ≤ 2 := by
    have hsub : N ∩ low E ⊆ (low E).erase a := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hx).2⟩
      intro hh
      subst x
      exact not_mem_own_shadow E a (Finset.mem_inter.mp hx).1
    have h := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem haL,hL] at h
    exact h
  have hHN : H.card+(N ∩ low E).card=N.card := by
    have he : N \ (N ∩ low E) = H := by
      ext x; simp only [H,Finset.mem_sdiff,Finset.mem_inter]; tauto
    have h := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : N ∩ low E ⊆ N)
    rwa [he] at h
  have hHigh : 4 ≤ H.card := by change 6 ≤ N.card at haWide; omega
  have hcode : N.card+H.card+Y.card ≤ 2*degree E a := by
    calc
      _ = ∑ x ∈ N, (1+(if x ∈ H then 1 else 0)+(if degree E x=9 then 1 else 0):ℕ) := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter]
        have he : N.filter (fun x => x ∈ H)=H :=
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr Finset.sdiff_subset)
        rw [he]
        simp [Y]
      _ ≤ ∑ x ∈ N, codegree E a x := by
        apply Finset.sum_le_sum
        intro x hx
        by_cases hxL : x ∈ low E
        · have hxH : x ∉ H := fun h => (Finset.mem_sdiff.mp h).2 hxL
          have hx7 := (Finset.mem_filter.mp hxL).2
          have hx9 : degree E x ≠ 9 := by omega
          simp only [if_neg hxH,if_neg hx9,Nat.add_zero]
          exact codegree_positive E a x hx
        · have hxH : x ∈ H := Finset.mem_sdiff.mpr ⟨hx,hxL⟩
          have hx8 : 8 ≤ degree E x := by
            by_contra hh
            have hx7 : degree E x ≤ 7 := by omega
            exact hxL (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx7⟩)
          by_cases hx9 : degree E x=9
          · rw [if_pos hxH,if_pos hx9]
            have h := degree_nine_codegree_ge_three E hs.1 hs.2.1 x a hx9
              ((shadow_symmetric E a x).mp hx)
            rwa [codegree_symm] at h
          · rw [if_pos hxH,if_neg hx9]
            have h := codegree_ge_two_of_degree_ge_eight E hs.1 hs.2.1 x a hx8
              ((shadow_symmetric E a x).mp hx)
            rwa [codegree_symm] at h
      _ = _ := codegree_sum_shadow E hs.1 a
  have hY0 : Y.card=0 := by change 6 ≤ N.card at haWide; omega
  have hYempty : Y = ∅ := Finset.card_eq_zero.mp hY0
  have hsub : H ⊆ belowEight E \ low E := by
    intro x hx
    obtain ⟨hxN,hxL⟩ := Finset.mem_sdiff.mp hx
    have hx9 : degree E x ≠ 9 := by
      intro hh
      have hm : x ∈ Y := Finset.mem_filter.mpr ⟨hxN,hh⟩
      rw [hYempty] at hm
      exact Finset.not_mem_empty _ hm
    have := hmax x
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,hxL⟩
  have hc := Finset.card_le_card hsub
  have hd := Finset.card_sdiff_add_card_eq_card (low_subset_belowEight E)
  omega

theorem no_weak_wide_near_dense (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hmax : ∀ v, degree E v ≤ 9) (hD : totalDefect E ≤ Fintype.card V+9)
    (h9 : (nine E).Nonempty) :
    weakWide E = ∅ := by
  by_cases hj : (weak E).Nonempty
  · obtain ⟨hL,_,hW⟩ := weak_profile E hs hmax hD h9 hj
    exact no_weak_wide_of_profile E hs hmax hL hW
  · have he : weak E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hj
    simp [weakWide,he]

end LowDefect

/-- At the near-dense budget, degree-nine vertices force every wide
vertex to have degree at least six, even if some narrow vertices are weak. -/
theorem near_dense_wide_strong (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hmax : ∀ v, degree E v ≤ 9) (hD : totalDefect E ≤ Fintype.card V+9)
    (v : V) (h9 : degree E v=9) :
    ∀ a, 6 ≤ (shadowNeighbors E a).card → 6 ≤ degree E a := by
  have hem := LowDefect.no_weak_wide_near_dense E hs hmax hD
    ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h9⟩⟩
  intro a ha
  by_contra hh
  have hm : a ∈ LowDefect.weakWide E := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,ha⟩
  rw [hem] at hm
  exact Finset.not_mem_empty _ hm


/-! Adapt the prior locked-core proof, using the degree-six premise only
for wide vertices. This weakening is essential in the weak profile. -/
theorem degree_nine_locked_core_strong_wide (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hmin : ∀ a : V, 6 ≤ (shadowNeighbors E a).card → 6 ≤ degree E a)
    (v : V) (h9 : degree E v = 9) :
    ∃ C p : Finset V, LockedNineCore E v C p := by
  classical
  let N := shadowNeighbors E v
  have hN : N.card = 5 := high_degree_shadow_five E hs.1 hs.2.1 v (by omega)
  obtain ⟨p,hp2,hpN,hprof⟩ := degree_nine_codegree_profile E hs.1 hs.2.1 v h9
  let C := insert v (N \ p)
  have hvN : v ∉ N := not_mem_own_shadow E v
  have hC4 : C.card = 4 := by
    dsimp [C]
    rw [Finset.card_insert_of_not_mem (fun hm => hvN (Finset.mem_sdiff.mp hm).1),
      Finset.card_sdiff hpN,hN,hp2]
  have hd : Disjoint C p := by
    apply Finset.disjoint_left.mpr
    intro a ha hp
    rcases Finset.mem_insert.mp ha with h | h
    · subst a
      exact hvN (hpN hp)
    · exact (Finset.mem_sdiff.mp h).2 hp
  have hP : closedNeighbors E v = C ∪ p := by
    ext a
    change a ∈ insert v N ↔ a ∈ insert v (N \ p) ∪ p
    simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases hp' : a ∈ p
        · exact Or.inr hp'
        · exact Or.inl (Or.inr ⟨h,hp'⟩)
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr h.1
      · exact Or.inr (hpN h)
  have hCeq : ∀ a ∈ C, closedNeighbors E a = C ∪ p := by
    intro a ha
    rcases Finset.mem_insert.mp ha with heq | haN
    · subst a
      exact hP
    · obtain ⟨hm,hnot⟩ := Finset.mem_sdiff.mp haN
      have h4 : codegree E v a = 4 := by rw [hprof a hm,if_neg hnot]
      have hn : (shadowNeighbors E a).card ≤ 5 := by
        by_contra hh
        have h6 := hmin a (by omega)
        have hnar := nine_four_neighbor_narrow_of_six E hs v a h9 hm h4 h6
        omega
      exact (narrow_codegree_four_closed_eq E hs.1 v a hN hm h4 hn).trans hP
  have hPc : (C ∪ p).card = 6 := by
    rw [Finset.card_union_of_disjoint hd,hC4,hp2]
  have hnarrow (a : V) (ha : a ∈ C) : (shadowNeighbors E a).card = 5 := by
    rw [← closedNeighbors_erase_self E a,hCeq a ha,
      Finset.card_erase_of_mem (Finset.mem_union_left _ ha),hPc]
  have hcore : C.powersetCard 3 ⊆ E := by
    intro e he
    obtain ⟨heC,he3⟩ := Finset.mem_powersetCard.mp he
    apply narrow_triangle_mem E hs e he3
    · intro a ha
      rw [hnarrow a (heC ha)]
    · intro a ha b hb hne
      rw [← closedNeighbors_erase_self E a,hCeq a (heC ha)]
      exact Finset.mem_erase.mpr ⟨hne,Finset.mem_union_left _ (heC hb)⟩
  have hport : ∀ a ∈ p, codegree E v a = 3 := by
    intro a ha
    rw [hprof a (hpN ha),if_pos ha]
  have hspokes : ∀ a ∈ p, ∀ c ∈ C.erase v, ({v,a,c}:Finset V) ∈ E := by
    intro a ha c hc
    obtain ⟨hcv,hcC⟩ := Finset.mem_erase.mp hc
    have hcN : c ∈ N \ p := (Finset.mem_insert.mp hcC).resolve_left hcv
    have h4 : codegree E v c = 4 := by
      rw [hprof c (Finset.mem_sdiff.mp hcN).1,if_neg (Finset.mem_sdiff.mp hcN).2]
    have hne : a ≠ c := fun h => (Finset.mem_sdiff.mp hcN).2 (h ▸ ha)
    have he := codegree_four_all_spokes E hs.1 v c hN (Finset.mem_sdiff.mp hcN).1 h4 a
      (Finset.mem_erase.mpr ⟨hne,hpN ha⟩)
    have heq : ({v,c,a}:Finset V) = {v,a,c} := by ext b; simp [or_comm,or_left_comm]
    rwa [heq] at he
  have hwide : ∃ a ∈ p, 6 ≤ (shadowNeighbors E a).card := by
    obtain ⟨a,ha,hw⟩ := degree_nine_has_wide_neighbor E hs v h9
    refine ⟨a,?_ ,hw⟩
    by_contra hn
    have haC : a ∈ C := Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨ha,hn⟩))
    have hc := hnarrow a haC
    omega
  exact ⟨C,p,⟨hC4,hp2,hd,Finset.mem_insert_self _ _,hCeq,hcore,hport,hspokes,hwide⟩⟩

theorem locked_core_regular_strong_wide (E : Hypergraph V)
    (hs : BergeSixStarSaturated E)
    (hmin : ∀ a : V, 6 ≤ (shadowNeighbors E a).card → 6 ≤ degree E a) (hmax : ∀ a : V, degree E a ≤ 9)
    (v : V) (C P : Finset V) (h : LockedNineCore E v C P) :
    RegularNineBlock E C P := by
  classical
  obtain ⟨a,ha,hw⟩ := h.wide_port
  have hp1 : (P.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha,h.ports_card]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hp1
  have hbm : b ∈ P.erase a := by rw [hb]; simp
  have hbP := (Finset.mem_erase.mp hbm).2
  have hab : a ≠ b := Ne.symm (Finset.mem_erase.mp hbm).1
  have hP : P = {a,b} := by rw [← Finset.insert_erase ha,hb]
  have haC := h.port_ne_core E v C P a ha
  have hbC := h.port_ne_core E v C P b hbP
  have haR : RegularCorePort E C a := Or.inr (h.strong_wide_port E hs v C P a ha hw (hmin a hw))
  have hbR : RegularCorePort E C b := by
    by_cases hwide : 6 ≤ (shadowNeighbors E b).card
    · exact Or.inr (h.strong_wide_port E hs v C P b hbP hwide (hmin b hwide))
    have hn : (shadowNeighbors E b).card ≤ 5 := by omega
    have hNsub := h.narrow_port_inside E hs v C P b hbP hn
    have haN : a ∉ shadowNeighbors E b := by
      intro hm
      obtain ⟨e,he,hbe,hae,_⟩ := (mem_shadowNeighbors E b a).mp hm
      have hS : ((e.erase a).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab,hbe⟩),
          Finset.card_erase_of_mem hae,hs.1 e he]
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < ((e.erase a).erase b).card by omega)
      obtain ⟨hxb,hx'⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxa,hxe⟩ := Finset.mem_erase.mp hx'
      have hxN := shadow_of_edge E e he b x hbe hxe hxb
      have hxC : x ∈ C := by
        rcases Finset.mem_union.mp (hNsub hxN) with hc | hp
        · exact hc
        · rw [hP] at hp
          simp only [Finset.mem_insert,Finset.mem_singleton] at hp
          exact False.elim (hp.elim hxa hxb)
      exact haR.no_mixed_pair E C a e he hae x b hxC hbC hxa
        (Ne.symm hab) hxe hbe
    have hN : shadowNeighbors E b = C := by
      apply Finset.Subset.antisymm _ (h.core_subset_port_shadow E v C P b hbP)
      intro x hx
      rcases Finset.mem_union.mp (hNsub hx) with hc | hp
      · exact hc
      · rw [hP] at hp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with hea | heb
        · exact False.elim (haN (hea ▸ hx))
        · exact False.elim (not_mem_own_shadow E b (heb ▸ hx))
    have hl : ((incident E b).image fun e => e.erase b) = C.powersetCard 2 := by
      apply Finset.Subset.antisymm
      · apply link_image_subset E b hs.1 _ subset_rfl
        intro e he x hx
        rw [← hN]
        exact Finset.mem_biUnion.mpr ⟨e,he,hx⟩
      · intro r hr
        have hbr : b ∉ r := fun hh => hbC ((Finset.mem_powersetCard.mp hr).1 hh)
        have he := h.narrow_port_complete E hs v C P b hbP hn r hr
        have hm := edge_erased_mem_link E b _ he (Finset.mem_insert_self _ _)
        rw [Finset.erase_insert hbr] at hm
        exact hm
    have hd : degree E b = 6 := by
      have hcard := link_image_card E b (incident E b) subset_rfl
      rw [hl,Finset.card_powersetCard,h.core_card] at hcard
      exact hcard.symm
    exact Or.inl ⟨hd,hN,hl⟩
  have hR : ∀ p ∈ P, RegularCorePort E C p := by
    intro p hp
    rw [hP] at hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with hea | heb
    · exact hea.symm ▸ haR
    · exact heb.symm ▸ hbR
  have h9 : ∀ x ∈ C, degree E x = 9 := by
    intro x hx
    have hge := complete_four_core_two_ports_degree_ge_nine E hs.1 C h.core_card
      a b hab haC hbC h.core_edges (fun p hp => (hR p (hP.symm ▸ hp)).complete E C p) x hx
    have := hmax x
    omega
  exact ⟨h.core_card,h.ports_card,h.disjoint,h.closed_eq,h9,h.core_edges,hR,
    ⟨a,ha,(h.strong_wide_port E hs v C P a ha hw (hmin a hw)).1⟩⟩

theorem degree_nine_regular_block_strong_wide (E : Hypergraph V)
    (hs : BergeSixStarSaturated E)
    (hmin : ∀ a : V, 6 ≤ (shadowNeighbors E a).card → 6 ≤ degree E a) (hmax : ∀ a : V, degree E a ≤ 9)
    (v : V) (h9 : degree E v = 9) :
    ∃ C P : Finset V, v ∈ C ∧ RegularNineBlock E C P := by
  obtain ⟨C,P,h⟩ := degree_nine_locked_core_strong_wide E hs hmin v h9
  exact ⟨C,P,h.center_mem,locked_core_regular_strong_wide E hs hmin hmax v C P h⟩

/-- No-ten dense exclusions at every order seven through eleven.
This closes the D=n+9 cases, including weak narrow vertices. -/
theorem no_ten_small_defect_gap (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn7 : 7 ≤ Fintype.card V) (hn11 : Fintype.card V ≤ 11)
    (hmax : ∀ v, degree E v ≤ 9) :
    Fintype.card V+10 ≤ totalDefect E := by
  classical
  by_contra hD
  have hb : totalDefect E ≤ Fintype.card V+9 := by omega
  by_cases h9 : ∃ v : V, degree E v = 9
  · obtain ⟨v,hv⟩ := h9
    obtain ⟨C,P,_,h⟩ := degree_nine_regular_block_strong_wide E hs
      (near_dense_wide_strong E hs hmax hb v hv) hmax v hv
    let A := C ∪ P
    let R := univ \ A
    have hA : A.card=6 := h.block_card_six E C P
    have hR : R.card=Fintype.card V-6 := by
      dsimp [R]
      rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hA]
    have hAd : 10 ≤ ∑ x ∈ A, (10-degree E x) := (h.defect_bounds E C P).1
    have hsplit : (∑ x ∈ R, (10-degree E x)) + (∑ x ∈ A, (10-degree E x)) =
        totalDefect E := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff : Disjoint A (univ \ A)).symm,
        Finset.sdiff_union_of_subset (Finset.subset_univ _)]
      rfl
    have hRd : 3*R.card ≤ ∑ x ∈ R, (10-degree E x) := by
      calc
        _ = ∑ _x ∈ R, (3:ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun x hx => by
          have h7 := regular_block_small_outside_low E hs hn11 C P h x (Finset.mem_sdiff.mp hx).2
          omega)
    have hn8 : Fintype.card V ≤ 8 := by omega
    have hR3 (x : V) (hx : x ∈ R) : degree E x ≤ 3 := by
      have hxout := (Finset.mem_sdiff.mp hx).2
      have hxC : x ∈ univ \ C := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _,fun hh => hxout (Finset.mem_union_left _ hh)⟩
      have hsub : shadowNeighbors E x ⊆ (univ \ C).erase x := by
        intro y hy
        refine Finset.mem_erase.mpr ⟨fun hh => not_mem_own_shadow E x (hh ▸ hy),?_⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
        intro hyC
        have hxN := (shadow_symmetric E x y).mp hy
        have hm : x ∈ closedNeighbors E y := Finset.mem_insert_of_mem hxN
        rw [h.core_closed y hyC] at hm
        exact hxout hm
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hxC,Finset.card_sdiff (Finset.subset_univ _),
        Finset.card_univ,h.core_card] at hc
      have hchoose := Nat.choose_le_choose 2 (show (shadowNeighbors E x).card ≤ 3 by omega)
      rw [show Nat.choose 3 2 = 3 by decide] at hchoose
      exact (shadow_pair_bound E hs.1 x).trans hchoose
    have hRd' : 7*R.card ≤ ∑ x ∈ R, (10-degree E x) := by
      calc
        _ = ∑ _x ∈ R, (7:ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun x hx => by have := hR3 x hx; omega)
    omega
  · have h8 : ∀ v, degree E v ≤ 8 := by
      intro v
      have := hmax v
      have hne : degree E v ≠ 9 := fun h => h9 ⟨v,h⟩
      omega
    have := small_max_eight_defect E hs hn7 hn11 h8
    omega

/-- No-ten residuals of orders fourteen and fifteen cannot attain the
target deficits 23 and 24. In particular the weak cases are excluded. -/
theorem fourteen_fifteen_no_ten_gap (E : Hypergraph V)
    (hs : BergeSixStarSaturated E)
    (hn14 : 14 ≤ Fintype.card V) (hn15 : Fintype.card V ≤ 15)
    (hmax : ∀ v, degree E v ≤ 9) :
    Fintype.card V+10 ≤ totalDefect E := by
  classical
  by_contra hD
  have hb : totalDefect E ≤ Fintype.card V+9 := by omega
  have hnine : (LowDefect.nine E).Nonempty := by
    by_contra hn
    have he : LowDefect.nine E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have h8sum := LowDefect.nine_belowEight_sum E hmax
    rw [he,Finset.card_empty,zero_add] at h8sum
    have hbudget := LowDefect.threshold_budget E hmax
    omega
  have hmin : ∀ v, 6 ≤ degree E v := by
    intro v
    by_contra hv
    have hj : (LowDefect.weak E).Nonempty := ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩
    obtain ⟨hL,hJ,hW⟩ := LowDefect.weak_profile E hs hmax hb hnine hj
    have hem := LowDefect.no_weak_wide_of_profile E hs hmax hL hW
    have hcover := LowDefect.weighted_nine_cover E hs
    rw [hem,Finset.card_empty] at hcover
    have hS := LowDefect.strongWide_card_le E
    have hsum := LowDefect.nine_belowEight_sum E hmax
    omega
  have := fourteen_fifteen_min_six_defect E hs hn14 hn15 hmin hmax
  omega

/-- Every saturated system of order at most six is complete. -/
theorem tiny_saturated_edge_count (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V ≤ 6) :
    E.card = (Fintype.card V).choose 3 := by
  have h := isolated_six_complete E hs (univ : Finset V) (by simpa)
    (fun _ _ _ _ => Finset.subset_univ _)
  have he : E = (univ : Finset V).powersetCard 3 := by
    apply Finset.Subset.antisymm _ h
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hs.1 e he⟩
  rw [he,Finset.card_powersetCard,Finset.card_univ]

/-- The five exact possibilities through degree defect twenty, including
the least order at the exceptional residue-one defect nineteen. -/
def FirstTwentyDefect (n D : ℕ) : Prop :=
  (D=0 ∧ n%6=0) ∨
  (D=10 ∧ n%6=1) ∨
  (D=19 ∧ n%6=1 ∧ 7≤n) ∨
  (D=20 ∧ n%6=2) ∨
  (D=20 ∧ n%6=5)

theorem first_twenty_pad (n D c : ℕ) (h : FirstTwentyDefect n D) :
    FirstTwentyDefect (n+6*c) D := by
  unfold FirstTwentyDefect at *
  rcases h with h|h|h|h|h
  · exact Or.inl ⟨h.1,by omega⟩
  · exact Or.inr (Or.inl ⟨h.1,by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h.1,by omega,by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1,by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1,by omega⟩)))

/-- Negative direction for the actual bounded residual. No list of
candidate hypergraphs is tested. -/
theorem first_twenty_residual_negative (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (D : ℕ)
    (hD : totalDefect E=D) (hd20 : D≤20)
    (hsharp : 7*Fintype.card V≤5*D) :
    FirstTwentyDefect (Fintype.card V) D := by
  classical
  let n := Fintype.card V
  let m := E.card
  have hsum := totalDefect_add_edges E hs.1 hs.2.1
  rw [hD] at hsum
  change D+3*m=10*n at hsum
  change 7*n≤5*D at hsharp
  change FirstTwentyDefect n D
  have hn14 : n≤14 := by omega
  by_cases hn6 : n≤6
  · have hm : m=n.choose 3 := tiny_saturated_edge_count E hs hn6
    unfold FirstTwentyDefect
    interval_cases n <;> norm_num [Nat.choose] at hm ⊢ <;> omega
  · by_cases hn11 : n≤11
    · have hn7 : 7≤n := by omega
      by_cases hten : ∃ v : V, degree E v=10
      · obtain ⟨v,hv⟩ := hten
        by_cases hi : IsolatedSet E (closedNeighbors E v)
        · have hm : m=20+(n-6).choose 3 := small_isolated_ten_edges E hs hn11 v hv hi
          unfold FirstTwentyDefect
          interval_cases n <;> norm_num [Nat.choose] at hm ⊢ <;> omega
        · have hcross := small_crossing_ten_defect E hs hn11 v hv hi
          rw [hD] at hcross
          change 3*n≤D+1 at hcross
          have h7 : n=7 := by omega
          have h20 : D=20 := by omega
          rw [h7,h20] at hsum
          omega
      · have hmax : ∀ v : V, degree E v≤9 := by
          intro v
          have hle := degree_le_ten E hs.1 hs.2.1 v
          have hne : degree E v≠10 := fun h => hten ⟨v,h⟩
          omega
        have hgap := no_ten_small_defect_gap E hs hn7 hn11 hmax
        rw [hD] at hgap
        change n+10≤D at hgap
        unfold FirstTwentyDefect
        interval_cases n <;> norm_num at hsum hgap ⊢ <;> omega
    · have hcases : n=12 ∨ n=13 ∨ n=14 := by omega
      rcases hcases with h12|h13|h14
      · have hm : 20*2-6≤E.card := by omega
        have hzero := first_six_deficits_zero E hs 2 (by change n=6*2; omega) hm
        change m=20*2 at hzero
        unfold FirstTwentyDefect
        omega
      · unfold FirstTwentyDefect
        omega
      · unfold FirstTwentyDefect
        omega

/-- Exact arbitrary-order realizability through D=20. -/
theorem arbitrary_first_twenty_defect (n m D : ℕ) (hD : D+3*m=10*n)
    (hd20 : D≤20) : ArbitraryRealized n m ↔ FirstTwentyDefect n D := by
  constructor
  · intro hE
    obtain ⟨n0,m0,c,⟨E,hs,hE⟩,hsharp,hn,_,hsum⟩ :=
      (arbitrary_defect_reduction_sharp n m D hD).mp hE
    have h := totalDefect_add_edges E hs.1 hs.2.1
    rw [Fintype.card_fin,hE] at h
    have he : totalDefect E=D := by omega
    have h0 := first_twenty_residual_negative E hs D he hd20
      (by simpa only [Fintype.card_fin] using hsharp)
    rw [Fintype.card_fin] at h0
    rw [hn]
    exact first_twenty_pad n0 D c h0
  · intro h
    unfold FirstTwentyDefect at h
    rcases h with h|h|h|h|h
    · obtain ⟨rfl,hr⟩ := h
      exact realize_from_defect_seed (complete_small_arbitrary_rank 0 (by decide)).realized
        (by decide) hD (by omega) (by omega)
    · obtain ⟨rfl,hr⟩ := h
      exact realize_from_defect_seed (complete_small_arbitrary_rank 1 (by decide)).realized
        (by decide) hD (by omega) (by omega)
    · obtain ⟨rfl,hr,hn⟩ := h
      exact realize_from_defect_seed dense_residue_seed_7_17.realized
        (by decide) hD hn (by omega)
    · obtain ⟨rfl,hr⟩ := h
      exact realize_from_defect_seed (complete_small_arbitrary_rank 2 (by decide)).realized
        (by decide) hD (by omega) (by omega)
    · obtain ⟨rfl,hr⟩ := h
      exact realize_from_defect_seed (complete_small_arbitrary_rank 5 (by decide)).realized
        (by decide) hD (by omega) (by omega)

#print axioms LowDefect.weighted_nine_cover
#print axioms LowDefect.weighted_nine_low
#print axioms LowDefect.weak_profile
#print axioms LowDefect.no_weak_wide_of_profile
#print axioms LowDefect.no_weak_wide_near_dense
#print axioms near_dense_wide_strong
#print axioms degree_nine_locked_core_strong_wide
#print axioms locked_core_regular_strong_wide
#print axioms degree_nine_regular_block_strong_wide
#print axioms no_ten_small_defect_gap
#print axioms fourteen_fifteen_no_ten_gap
#print axioms tiny_saturated_edge_count
#print axioms first_twenty_pad
#print axioms first_twenty_residual_negative
#print axioms arbitrary_first_twenty_defect
#check arbitrary_first_twenty_defect
#check fourteen_fifteen_no_ten_gap
end CampaignII.Berge

