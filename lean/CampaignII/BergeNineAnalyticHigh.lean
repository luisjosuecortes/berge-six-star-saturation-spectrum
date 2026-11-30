import CampaignII.BergeTenAnalyticExclusion

/-! A regional crossing budget around a degree-nine center. Unlike
local case enumeration, it charges every crossing triple to one of the
vertices which can actually afford a crossing. -/
namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

namespace NineAnalytic

def crossingCount (E : Hypergraph V) (P : Finset V) (x : V) : ℕ :=
  ((incident E x).filter (fun e => ¬e ⊆ P)).card

/-- Count actual exterior incidences, once per edge and vertex. -/
theorem regional_degree_sum (E : Hypergraph V) (Q : Finset V) :
    (∑ x ∈ Q,degree E x)=∑ e ∈ E,(e∩Q).card := by
  classical
  calc
    _ = ∑ x ∈ Q,∑ e ∈ E,(if x∈e then 1 else 0:ℕ) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [degree,incident,Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ e ∈ E,∑ x ∈ Q,(if x∈e then 1 else 0:ℕ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      simp [Finset.filter_mem_eq_inter,Finset.inter_comm]

/-- A six-set's exterior has at most three internal incidences and
each actual crossing contributes at most two more. -/
theorem exterior_degree_budget (E : Hypergraph V) (hu : ThreeUniform E)
    (P Q A : Finset V) (hQ : Q=univ \ P) (hq : Q.card=3)
    (hcover : ∀ e∈E, ¬ e⊆P → ¬ e⊆Q →
      ∃ x∈A,x∈e) :
    (∑ x∈Q,degree E x)≤3+2*(∑ x∈A,crossingCount E P x) := by
  classical
  let F := E.filter (fun e => e⊆Q)
  let X := E.filter (fun e => ¬e⊆P ∧ ¬e⊆Q)
  have hFc : F.card≤1 := by
    have hsub : F⊆Q.powersetCard 3 := fun e he =>
      Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2,hu e (Finset.mem_filter.mp he).1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_powersetCard,hq] at hc
    exact hc
  have hXc : X.card≤∑ x∈A,crossingCount E P x := by
    have hsub : X⊆A.biUnion (fun x => (incident E x).filter (fun e => ¬e⊆P)) := by
      intro e he
      obtain ⟨heE,heP,heQ⟩ := Finset.mem_filter.mp he
      obtain ⟨x,hx,hxe⟩ := hcover e heE heP heQ
      exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨heE,hxe⟩,heP⟩⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hterm (e : Finset V) (he : e∈E) :
      (e∩Q).card≤(if e⊆Q then 3 else 0)+(if ¬e⊆P ∧ ¬e⊆Q then 2 else 0) := by
    by_cases heQ : e⊆Q
    · rw [if_pos heQ]
      have hc := Finset.card_le_card (Finset.inter_subset_left : e∩Q⊆e)
      rw [hu e he] at hc
      omega
    · rw [if_neg heQ]
      by_cases heP : e⊆P
      · have hz : e∩Q=∅ := by
          apply Finset.eq_empty_iff_forall_not_mem.mpr
          intro x hx
          obtain ⟨hxe,hxQ⟩ := Finset.mem_inter.mp hx
          rw [hQ] at hxQ
          exact (Finset.mem_sdiff.mp hxQ).2 (heP hxe)
        simp [hz]
      · rw [if_pos ⟨heP,heQ⟩]
        have hc : (e∩Q).card<e.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left,fun hh => heQ (hh ▸ Finset.inter_subset_right)⟩)
        rw [hu e he] at hc
        omega
  have h := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter] at h
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at h
  change (∑ e∈E,(e∩Q).card)≤F.card*3+X.card*2 at h
  rw [regional_degree_sum]
  omega

/-- Crossing triples through a neighbor omit the center. -/
theorem cross_add_codegree (E : Hypergraph V) (v x : V) :
    crossingCount E (closedNeighbors E v) x+codegree E v x≤degree E x := by
  classical
  let A := (incident E x).filter (fun e => ¬e⊆closedNeighbors E v)
  let B := (incident E x).filter (fun e => v∈e)
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e heA heB
    exact (Finset.mem_filter.mp heA).2
      (edge_subset_closed E v e (Finset.mem_filter.mp (Finset.mem_filter.mp heB).1).1
        (Finset.mem_filter.mp heB).2)
  have h := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) : A∪B⊆incident E x)
  rw [Finset.card_union_of_disjoint hd] at h
  change crossingCount E (closedNeighbors E v) x+codegree E x v≤degree E x at h
  rwa [codegree_symm] at h

/-- A strong wide vertex with four internal core neighbors and
an exceptional link pair has at most one crossing triple. -/
theorem strong_wide_crossing_bound (E : Hypergraph V) (P : Finset V)
    (x : V) (hx : x∈P) (S p : Finset V) (L : Finset (Finset V))
    (hS : S⊆P) (hLsub : L⊆S.powersetCard 2)
    (hlink : ((incident E x).image fun e => e.erase x)=L∪{p}) :
    crossingCount E P x≤1 := by
  classical
  let T := (incident E x).filter (fun e => ¬e⊆P)
  have hsub : T.image (fun e => e.erase x)⊆{p} := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
    have hm := edge_erased_mem_link E x e
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    rw [hlink] at hm
    rcases Finset.mem_union.mp hm with h | h
    · exfalso
      apply (Finset.mem_filter.mp he).2
      intro a ha
      by_cases hax : a=x
      · exact hax.symm ▸ hx
      · exact hS ((Finset.mem_powersetCard.mp (hLsub h)).1 (Finset.mem_erase.mpr ⟨hax,ha⟩))
    · exact h
  have hc := Finset.card_le_card hsub
  rw [link_image_card E x T (Finset.filter_subset _ _),Finset.card_singleton] at hc
  exact hc

/-- A degree-nine center at order nine forces total degree at most 57,
under the cap-nine hypothesis. -/
theorem degree_nine_sum_bound (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=9) (hmax : ∀ x,degree E x≤9)
    (v : V) (hv9 : degree E v=9) :
    (∑ x : V,degree E x)≤57 := by
  classical
  let N := shadowNeighbors E v
  let P := closedNeighbors E v
  let Q := univ \ P
  have hN : N.card=5 := high_degree_shadow_five E hs.1 hs.2.1 v (by omega)
  have hvN : v∉N := not_mem_own_shadow E v
  have hP : P.card=6 := by
    dsimp [P,closedNeighbors]
    rw [Finset.card_insert_of_not_mem hvN,hN]
  have hQ : Q.card=3 := by
    dsimp [Q]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,hP]
  obtain ⟨p,hp,hpN,hprof⟩ := degree_nine_codegree_profile E hs.1 hs.2.1 v hv9
  let C := insert v (N\p)
  have hC : C.card=4 := by
    dsimp [C]
    rw [Finset.card_insert_of_not_mem (fun h => hvN (Finset.mem_sdiff.mp h).1),
      Finset.card_sdiff hpN,hN,hp]
  have hCP : C⊆P := by
    intro x hx
    rcases Finset.mem_insert.mp hx with he|hx
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hx).1
  have hspoke (x : V) (hx : x∈p) (z : V) (hz : z∈N\p) :
      ({v,x,z}:Finset V)∈E := by
    have hz4 : codegree E v z=4 := by rw [hprof z (Finset.mem_sdiff.mp hz).1,if_neg (Finset.mem_sdiff.mp hz).2]
    have hne : x≠z := fun he => (Finset.mem_sdiff.mp hz).2 (he ▸ hx)
    have he := codegree_four_all_spokes E hs.1 v z hN (Finset.mem_sdiff.mp hz).1 hz4 x
      (Finset.mem_erase.mpr ⟨hne,hpN hx⟩)
    have heq : ({v,z,x}:Finset V)={v,x,z} := by ext y; simp [or_comm,or_left_comm]
    rwa [heq] at he
  have hCshadow (x : V) (hx : x∈p) : C⊆shadowNeighbors E x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with he|hz
    · subst z
      exact (shadow_symmetric E v x).mp (hpN hx)
    · have he := hspoke x hx z hz
      exact shadow_of_edge E _ he x z (by simp) (by simp)
        (fun h => (Finset.mem_sdiff.mp hz).2 (h.symm ▸ hx))
  let A := N.filter (fun x => degree E x≤5 ∨ 6≤(shadowNeighbors E x).card)
  have hcost (x : V) (hx : x∈A) : degree E x+2*crossingCount E P x≤9 := by
    obtain ⟨hxN,hxA⟩ := Finset.mem_filter.mp hx
    rcases hxA with hx5|hxwide
    · have h := cross_add_codegree E v x
      have h3 := degree_nine_codegree_ge_three E hs.1 hs.2.1 v x hv9 hxN
      change crossingCount E P x+codegree E v x≤degree E x at h
      omega
    · by_cases hx5 : degree E x≤5
      · have h := cross_add_codegree E v x
        have h3 := degree_nine_codegree_ge_three E hs.1 hs.2.1 v x hv9 hxN
        change crossingCount E P x+codegree E v x≤degree E x at h
        omega
      · have hxp : x∈p := by
          by_contra hxnp
          have hx4 : codegree E v x=4 := by rw [hprof x hxN,if_neg hxnp]
          have h := nine_four_neighbor_narrow_of_six E hs v x hv9 hxN hx4 (by omega)
          omega
        have hx3 : codegree E v x=3 := by rw [hprof x hxN,if_pos hxp]
        obtain ⟨S,q,L,hS,hq,hd,hxshadow,hLsub,hLc,hlink⟩ :=
          wide_link_six_seven E hs.1 hs.2.1 x (by omega) hxwide
        have hvS : v∈S := by
          have hvsh := (shadow_symmetric E v x).mp hxN
          rcases Finset.mem_union.mp (hxshadow ▸ hvsh) with hm|hm
          · exact hm
          · have h1 := wide_link_pair_codegree_one E x S q L hd hxshadow hLsub hlink v hm
            rw [codegree_symm] at h1
            omega
        have hCS : C⊆S := by
          intro z hz
          rcases Finset.mem_insert.mp hz with he|hz
          · exact he.symm ▸ hvS
          · have he := hspoke x hxp z hz
            have hmv : v∈({v,x,z}:Finset V).erase x := Finset.mem_erase.mpr
              ⟨fun he => hvN (he.symm ▸ hxN),by simp⟩
            have hmz : z∈({v,x,z}:Finset V).erase x := Finset.mem_erase.mpr
              ⟨fun he => (Finset.mem_sdiff.mp hz).2 (he.symm ▸ hxp),by simp⟩
            have hm := edge_erased_mem_link E x _ he (by simp)
            rw [hlink] at hm
            rcases Finset.mem_union.mp hm with ha|ha
            · exact (Finset.mem_powersetCard.mp (hLsub ha)).1 hmz
            · have hqv := (Finset.mem_singleton.mp ha) ▸ hmv
              exact False.elim ((Finset.disjoint_left.mp hd) hvS hqv)
        have heq : C=S := Finset.eq_of_subset_of_card_le hCS (by rw [hC,hS])
        have hSP : S⊆P := heq ▸ hCP
        have hc := strong_wide_crossing_bound E P x (Finset.mem_insert_of_mem hxN) S q L hSP hLsub hlink
        have hx7 : degree E x≤7 := by
          by_contra h
          have := high_degree_shadow_five E hs.1 hs.2.1 x (by omega)
          omega
        omega
  have hcover (e : Finset V) (he : e∈E) (heP : ¬ e⊆P) (heQ : ¬ e⊆Q) :
      ∃ x∈A,x∈e := by
    by_contra hno
    have hvne : v∉e := fun hv => heP (edge_subset_closed E v e he hv)
    have heC : Disjoint e C := by
      apply Finset.disjoint_left.mpr
      intro x hxe hxC
      rcases Finset.mem_insert.mp hxC with heq|hx
      · exact hvne (heq ▸ hxe)
      · have hxN := (Finset.mem_sdiff.mp hx).1
        have hx4 : codegree E v x=4 := by rw [hprof x hxN,if_neg (Finset.mem_sdiff.mp hx).2]
        have hxnot : x∉A := fun ha => hno ⟨x,ha,hxe⟩
        have hxnar : (shadowNeighbors E x).card≤5 := by
          by_contra hh
          exact hxnot (Finset.mem_filter.mpr ⟨hxN,Or.inr (by omega)⟩)
        have heq := narrow_codegree_four_closed_eq E hs.1 v x hN hxN hx4 hxnar
        have hh := edge_subset_closed E x e he hxe
        rw [heq] at hh
        exact heP hh
    have hex : ∃ x∈e,x∈P := by
      apply Classical.byContradiction
      intro h
      apply heQ
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh => h ⟨x,hx,hh⟩⟩
    obtain ⟨x,hxe,hxP⟩ := hex
    have hxN := (Finset.mem_insert.mp hxP).resolve_left (fun heq => hvne (heq ▸ hxe))
    have hxp : x∈p := by
      apply Classical.byContradiction
      intro h
      exact (Finset.disjoint_left.mp heC) hxe (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxN,h⟩))
    have hxnar : (shadowNeighbors E x).card≤5 := by
      apply Classical.byContradiction
      intro h
      exact hno ⟨x,Finset.mem_filter.mpr ⟨hxN,Or.inr (by omega)⟩,hxe⟩
    have hdis : Disjoint C (e.erase x) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact (Finset.disjoint_left.mp heC) (Finset.mem_erase.mp hz').2 hz
    have hsub : C∪e.erase x⊆shadowNeighbors E x := Finset.union_subset (hCshadow x hxp)
      (fun z hz => Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hxe⟩,hz⟩)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis,hC,Finset.card_erase_of_mem hxe,hs.1 e he] at hc
    omega
  have hQbudget := exterior_degree_budget E hs.1 P Q A rfl hQ hcover
  have hNbudget : (∑ x∈N,degree E x)+2*(∑ x∈A,crossingCount E P x)≤45 := by
    calc
      _ = ∑ x∈N,(degree E x+(if x∈A then 2*crossingCount E P x else 0)) := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        have heq : N.filter (fun x => x∈A)=A :=
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
        rw [heq,Finset.mul_sum]
      _ ≤ ∑ _x∈N,(9:ℕ) := Finset.sum_le_sum (fun x hx => by
        by_cases hh : x∈A
        · rw [if_pos hh]
          exact hcost x hh
        · rw [if_neg hh,Nat.add_zero]
          exact hmax x)
      _ = _ := by simp [hN]
  have htotal : (∑ x∈N,degree E x)+degree E v+(∑ x∈Q,degree E x)=
      ∑ x : V,degree E x := by
    rw [add_comm (∑ x∈N,degree E x) (degree E v),← Finset.sum_insert hvN]
    change (∑ x∈P,degree E x)+(∑ x∈Q,degree E x)=_
    rw [← Finset.sum_union (Finset.disjoint_sdiff : Disjoint P (univ\P)),
      Finset.union_comm,Finset.sdiff_union_of_subset (Finset.subset_univ _)]
  omega

theorem degree_nine_impossible (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=9) (hm : 20≤E.card)
    (hmax : ∀ x,degree E x≤9) : ∀ x,degree E x≤8 := by
  intro v
  by_contra h
  have hv : degree E v=9 := by have := hmax v; omega
  have hb := degree_nine_sum_bound E hs hn hmax v hv
  rw [degree_sum_eq_three_mul E hs.1] at hb
  omega

end NineAnalytic
end CampaignII.Berge
#print axioms CampaignII.Berge.NineAnalytic.regional_degree_sum
#print axioms CampaignII.Berge.NineAnalytic.exterior_degree_budget
#print axioms CampaignII.Berge.NineAnalytic.degree_nine_sum_bound
#print axioms CampaignII.Berge.NineAnalytic.degree_nine_impossible
