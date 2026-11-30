import CampaignII.BergeEightAnalyticCoreCharge
import CampaignII.BergeEightAnalyticWeak

/-! Regional incidence charge and the complete order-eight cap-eight
obstruction. No enumeration of hypergraph edge sets is used. -/
namespace CampaignII.Berge.EightAnalytic
open Finset TenAnalytic
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem singleCore_sum (E : Hypergraph V) (w : V) (S : Finset V) :
    (∑ x∈S,singleCoreCount E w S x) =
      ∑ e∈E,(if (e∩S).card=1 ∧ w∉e then 1 else 0:ℕ) := by
  classical
  calc
    _ = ∑ x∈S,∑ e∈E,(if (e∩S).card=1 ∧ w∉e then
        (if x∈e then 1 else 0) else 0:ℕ) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [singleCoreCount,singleCoreEdges,incident,Finset.card_eq_sum_ones,
        Finset.sum_filter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hx : x∈e <;> by_cases hp : (e∩S).card=1 ∧ w∉e <;> simp [hx,hp]
    _ = ∑ e∈E,∑ x∈S,(if (e∩S).card=1 ∧ w∉e then
        (if x∈e then 1 else 0) else 0:ℕ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases hp : (e∩S).card=1 ∧ w∉e
      · simp only [if_pos hp]
        rw [← Finset.sum_filter,← Finset.card_eq_sum_ones,
          Finset.filter_mem_eq_inter,Finset.inter_comm,hp.1]
      · simp [hp]

theorem regional_core_budget (E : Hypergraph V) (hu : ThreeUniform E)
    (hn : Fintype.card V=8) (w : V) (S p : Finset V) (L : Hypergraph V)
    (hwS : w∉S) (hS : S.card=4)
    (hLsub : L⊆S.powersetCard 2)
    (hlink : ((incident E w).image fun e => e.erase w)=L∪{p}) :
    2*E.card+(E.filter (fun e => e⊆S)).card ≤
      4+∑ x∈S,(degree E x+singleCoreCount E w S x) := by
  classical
  let Q := univ\insert w S
  have hQ : Q.card=3 := by
    dsimp [Q]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,
      Finset.card_insert_of_not_mem hwS,hS]
  have hf : (E.filter (fun e => e⊆Q)).card≤1 := by
    have hsub : E.filter (fun e => e⊆Q)⊆Q.powersetCard 3 :=
      fun e he => Finset.mem_powersetCard.mpr
        ⟨(Finset.mem_filter.mp he).2,hu e (Finset.mem_filter.mp he).1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_powersetCard,hQ] at hc
    exact hc
  have hp : (E.filter (fun e => e=insert w p)).card≤1 := by
    have hsub : E.filter (fun e => e=insert w p)⊆{insert w p} := by
      intro e he
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp he).2
    simpa using Finset.card_le_card hsub
  have hterm (e : Finset V) (he : e∈E) :
      2+(if e⊆S then 1 else 0:ℕ) ≤ (e∩S).card+
        (if (e∩S).card=1 ∧ w∉e then 1 else 0)+
        (if e⊆Q then 2 else 0)+(if e=insert w p then 2 else 0) := by
    by_cases hinside : e⊆S
    · rw [if_pos hinside,Finset.inter_eq_left.mpr hinside,hu e he]
      omega
    · rw [if_neg hinside]
      by_cases hwe : w∈e
      · have hl := edge_erased_mem_link E w e he hwe
        rw [hlink] at hl
        rcases Finset.mem_union.mp hl with h|h
        · have hsub := (Finset.mem_powersetCard.mp (hLsub h)).1
          have hsub' : e.erase w⊆e∩S := by
            intro x hx
            exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hx).2,hsub hx⟩
          have hc := Finset.card_le_card hsub'
          rw [Finset.card_erase_of_mem hwe,hu e he] at hc
          omega
        · have heq : e=insert w p := by
            rw [← Finset.mem_singleton.mp h,Finset.insert_erase hwe]
          rw [if_pos heq]
          omega
      · by_cases hc : (e∩S).card=0
        · have hq : e⊆Q := by
            intro x hx
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => by
              rcases Finset.mem_insert.mp h with h|h
              · exact hwe (h ▸ hx)
              · exact Finset.not_mem_empty x
                  ((Finset.card_eq_zero.mp hc) ▸ Finset.mem_inter.mpr ⟨hx,h⟩)⟩
          rw [if_pos hq]
          omega
        · by_cases hc' : (e∩S).card=1
          · rw [if_pos ⟨hc',hwe⟩]
            omega
          · omega
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    ← Finset.sum_filter,← Finset.sum_filter] at hsum
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at hsum
  have hdeg := NineAnalytic.regional_degree_sum E S
  have hsingle := singleCore_sum E w S
  rw [Finset.sum_add_distrib,hdeg,hsingle,← Finset.sum_filter]
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one]
  omega

theorem strong_core_impossible (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=8) (hm : 19≤E.card)
    (hmax : ∀ x,degree E x≤8)
    (w : V) (hw6 : 6≤degree E w) (hw : 6≤sdeg E w) : False := by
  classical
  obtain ⟨S,p,L,hS,hp,hd,hshadow,hLsub,hLc,hlink⟩ :=
    wide_link_six_seven E hs.1 hs.2.1 w hw6 hw
  have hwS : w∉S := by
    intro h
    exact not_mem_own_shadow E w (hshadow.symm ▸ Finset.mem_union_left p h)
  have hL5 : 5≤L.card := by omega
  have hwx (x : V) (hx : x∈S) : w∈shadowNeighbors E x :=
    (shadow_symmetric E w x).mp (hshadow.symm ▸ Finset.mem_union_left p hx)
  have hxw (x : V) (hx : x∈S) : x≠w := fun he => hwS (he ▸ hx)
  have hcb (x : V) (hx : x∈S) : 2≤codegree E w x ∧ codegree E w x≤3 :=
    core_codegree_bounds E w S p L hS hd hLsub hL5 hlink x hx (hxw x hx)
  have hC (x : V) (hx : x∈S) :
      codegree E w x≤(shadowNeighbors E x∩S).card :=
    core_internal_shadow E hs.1 w S p L hd hLsub hlink x hx (hxw x hx)
  have hwide7 (x : V) (hx : 6≤sdeg E x) : degree E x≤7 := by
    by_contra h
    have hh := high_degree_shadow_five E hs.1 hs.2.1 x (by omega)
    change 6≤(shadowNeighbors E x).card at hx
    omega
  have hcSum : 10≤∑ x∈S,codegree E w x := by
    have h := codegree_sum_shadow E hs.1 w
    rw [hshadow,Finset.sum_union hd] at h
    have hpSum : (∑ x∈p,codegree E w x)=2 := by
      calc
        _ = ∑ _x∈p,(1:ℕ) := Finset.sum_congr rfl (fun x hx =>
          wide_link_pair_codegree_one E w S p L hd hshadow hLsub hlink x hx)
        _ = _ := by simp [hp]
    rw [hpSum] at h
    omega
  have hpoint (x : V) (hx : x∈S) :
      degree E x+singleCoreCount E w S x+codegree E w x≤11 := by
    have h := hcb x hx
    have h8 := hmax x
    by_cases hnarrow : sdeg E x≤5
    · obtain ⟨hb,hzero⟩ := narrow_singleCore_bound E hs.1 w S hwS x hx
        (hwx x hx) hnarrow h.1 (hC x hx)
      by_cases he : codegree E w x=3
      · have hh := hzero he
        omega
      · omega
    · by_cases hweak : degree E x≤5
      · have hb := singleCore_add_codegree E w S x
        omega
      · have hb := strong_singleCore_bound E hs w S p L hd hLsub hlink hwS x hx
          (hxw x hx) (by omega) (by omega) (hwx x hx) h.1
        have h7 := hwide7 x (by omega)
        omega
  have hs44 := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at hs44
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,hS] at hs44
  have hregional := regional_core_budget E hs.1 hn w S p L hwS hS hLsub hlink
  have hzero : (E.filter (fun e => e⊆S)).card=0 := by omega
  have hnone (e : Finset V) (he : e∈E) : ¬e⊆S := by
    intro hh
    exact Finset.not_mem_empty e ((Finset.card_eq_zero.mp hzero) ▸ Finset.mem_filter.mpr ⟨he,hh⟩)
  have hpoint' (x : V) (hx : x∈S) :
      degree E x+singleCoreCount E w S x≤8 := by
    have h := hcb x hx
    have h8 := hmax x
    by_cases hnarrow : sdeg E x≤5
    · obtain ⟨hb,_⟩ := narrow_singleCore_bound E hs.1 w S hwS x hx
        (hwx x hx) hnarrow h.1 (hC x hx)
      by_cases hbpos : 0<singleCoreCount E w S x
      · have h7 := narrow_singleCore_no_inside E hs.1 w S hwS x hx
          (hwx x hx) hnarrow h.1 (hC x hx) hnone hbpos
        omega
      · omega
    · by_cases hweak : degree E x≤5
      · have hb := singleCore_add_codegree E w S x
        omega
      · have hb := strong_singleCore_bound E hs w S p L hd hLsub hlink hwS x hx
          (hxw x hx) (by omega) (by omega) (hwx x hx) h.1
        have h7 := hwide7 x (by omega)
        omega
  have hs32 := Finset.sum_le_sum hpoint'
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,hS] at hs32
  omega

/-- The complete analytic cap-eight exclusion at order eight. -/
theorem maxeight_impossible (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=8) (hm : 19≤E.card)
    (hmax : ∀ x,degree E x≤8) : False := by
  by_cases h : ∀ x∈wideSet E, degree E x≤5
  · exact weak_only_impossible E hs hn hm hmax h
  · push_neg at h
    obtain ⟨w,hw,h6⟩ := h
    exact strong_core_impossible E hs hn hm hmax w (by omega) (Finset.mem_filter.mp hw).2

end CampaignII.Berge.EightAnalytic
#print axioms CampaignII.Berge.EightAnalytic.singleCore_sum
#print axioms CampaignII.Berge.EightAnalytic.regional_core_budget
#print axioms CampaignII.Berge.EightAnalytic.strong_core_impossible
#print axioms CampaignII.Berge.EightAnalytic.maxeight_impossible
