import CampaignII.BergeResidualSharpBound
import CampaignII.BergeLocalRegularNine

/-! Exclusion of a crossing degree-ten center when the residual, after
removing all isolated complete six-sets, has order fifteen and defect
at most thirty. The proof concerns literal incidence sets. -/

namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The sharp exterior budget forces seven degree-nine and two
degree-seven vertices. -/
theorem nine_vertex_exterior_profile (E : Hypergraph V) (Q : Finset V)
    (hQ : Q.card = 9)
    (hmax : ∀ x ∈ Q, degree E x ≤ 9)
    (hbudget : (∑ x ∈ Q, (10-degree E x)) ≤ 13)
    (hcover : (Q.filter (fun x => degree E x = 9)).card ≤
      4*(Q.filter (fun x => degree E x ≤ 7)).card) :
    (Q.filter (fun x => degree E x = 9)).card = 7 ∧
    (Q.filter (fun x => degree E x ≤ 7)).card = 2 ∧
    ∀ x ∈ Q, 7 ≤ degree E x := by
  classical
  let Y := Q.filter (fun x => degree E x = 9)
  let W := Q.filter (fun x => degree E x ≤ 8)
  let L := Q.filter (fun x => degree E x ≤ 7)
  let T := Q.filter (fun x => degree E x ≤ 6)
  have hYeq : Y = Q \ W := by
    ext x
    by_cases hx : x ∈ Q
    · have hh := hmax x hx
      simp only [Y,W,Finset.mem_filter,Finset.mem_sdiff,hx,true_and]
      omega
    · simp [Y,W,hx]
  have hYW : Y.card+W.card=Q.card := by
    rw [hYeq]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hLW : L.card ≤ W.card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxQ,hx7⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxQ,by omega⟩
  have hsum : Q.card+W.card+L.card+T.card ≤
      ∑ x ∈ Q, (10-degree E x) := by
    calc
      _ = ∑ x ∈ Q, (1+(if degree E x ≤ 8 then 1 else 0)+
          (if degree E x ≤ 7 then 1 else 0)+
          (if degree E x ≤ 6 then 1 else 0) : ℕ) := by
        rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
          ← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_filter]
        simp [W,L,T]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        have hh := hmax x hx
        split <;> split <;> split <;> omega
  change Y.card ≤ 4*L.card at hcover
  have hy : Y.card=7 := by omega
  have hl : L.card=2 := by omega
  have ht : T.card=0 := by omega
  refine ⟨hy,hl,?_⟩
  intro x hx
  by_contra hn
  have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hx,by omega⟩
  have hpos := Finset.card_pos.mpr ⟨x,hxT⟩
  omega

/-- A region of nine vertices with the forced seven-nine/two-low
profile cannot contain the closed neighborhoods of all its nines. -/
theorem nine_exterior_regular_blocks_impossible (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (Q : Finset V)
    (hmax : ∀ x ∈ Q, degree E x ≤ 9)
    (hmin : ∀ x ∈ Q, 7 ≤ degree E x)
    (hY : (Q.filter (fun x => degree E x = 9)).card = 7)
    (hL : (Q.filter (fun x => degree E x ≤ 7)).card = 2)
    (hclosed : ∀ x ∈ Q, degree E x = 9 → closedNeighbors E x ⊆ Q) :
    False := by
  classical
  let Y := Q.filter (fun x => degree E x = 9)
  let L := Q.filter (fun x => degree E x ≤ 7)
  have hblock (x : V) (hx : x ∈ Y) :
      ∃ C P : Finset V, x ∈ C ∧ RegularNineBlock E C P ∧ P = L := by
    obtain ⟨hxQ,hx9⟩ := Finset.mem_filter.mp hx
    have hsub := hclosed x hxQ hx9
    obtain ⟨C,P,hxC,hreg⟩ := degree_nine_regular_block_local_strong E hs x hx9
      (fun a ha _ => (by have hh := hmin a (hsub ha); omega))
      (fun a ha => hmax a (hsub ha))
    have hCP : C ∪ P ⊆ Q := by
      rw [← hreg.core_closed x hxC]
      exact hsub
    have hPL : P ⊆ L := by
      intro a ha
      have haQ := hCP (Finset.mem_union_right _ ha)
      have hdeg := (hreg.regular_port a ha).degree_cases E C a
      exact Finset.mem_filter.mpr ⟨haQ,by omega⟩
    have heq : P = L := Finset.eq_of_subset_of_card_le hPL
      (by rw [hreg.ports_card]; exact hL.le)
    exact ⟨C,P,hxC,hreg,heq⟩
  have hy7 : Y.card = 7 := hY
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < Y.card by omega)
  obtain ⟨C,P,hvC,hreg,hPL⟩ := hblock v hv
  have hC4 := hreg.core_card
  have hnot : ¬ Y ⊆ C := by
    intro hsub
    have hcard := Finset.card_le_card hsub
    change Y.card = 7 at hY
    omega
  obtain ⟨w,hwY,hwC⟩ := Finset.not_subset.mp hnot
  obtain ⟨A,B,hwA,hreg',hBL⟩ := hblock w hwY
  obtain ⟨a,haP⟩ := Finset.card_pos.mp
    (show 0 < P.card by rw [hreg.ports_card]; decide)
  have haB : a ∈ B := by rw [hBL,← hPL]; exact haP
  have hcore := (hreg.regular_port a haP).core_characterized E C hreg.core_card a
  have hcore' := (hreg'.regular_port a haB).core_characterized E A hreg'.core_card a
  exact hwC ((hcore.trans hcore'.symm).symm ▸ hwA)

/-- The order-fifteen stripped residual cannot contain any crossing
degree-ten center when total defect is at most thirty. This version
also allows arbitrary isolated complete six-blocks in the ambient graph. -/
theorem residual_fifteen_no_crossing_defect_thirty (E : Hypergraph V)
    (hs : BergeSixStarSaturated E)
    (hn : (boundedDefectResidual E).card = 15)
    (hD : totalDefect E ≤ 30) :
    crossingHighVertices E = ∅ := by
  classical
  by_contra hne
  obtain ⟨v,hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  let Z := boundedDefectResidual E
  let H := crossingHighVertices E
  let P := closedNeighbors E v
  let Q := Z \ P
  have hHmem (x : V) :
      x ∈ H ↔ degree E x = 10 ∧ ¬ IsolatedSet E (closedNeighbors E x) := by
    simp only [H,crossingHighVertices,isolatedHighVertices,Finset.mem_sdiff,
      Finset.mem_filter,highVertices,Finset.mem_univ,true_and]
    tauto
  obtain ⟨hv10,hvno⟩ := (hHmem v).mp hv
  have hvZ : v ∈ Z := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hv).2⟩
  have hPZ : P ⊆ Z := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | hxN
    · exact h.symm ▸ hvZ
    · obtain ⟨e,he,hve,hxe,_⟩ := (mem_shadowNeighbors E v x).mp hxN
      exact arbitrary_residual_isolated E hs v hvZ e
        (Finset.mem_filter.mpr ⟨he,hve⟩) hxe
  have hP6 : P.card=6 := closed_card_six E hs.1 hs.2.1 v hv10
  have hQ9 : Q.card=9 := by
    dsimp [Q]
    rw [Finset.card_sdiff hPZ]
    change (boundedDefectResidual E).card - P.card = 9
    omega
  have hH1 : H.card ≤ 1 := by
    have h := arbitrary_residual_sharp_defect_bound E hs
    change 7*(boundedDefectResidual E).card+43*H.card ≤ 5*totalDefect E at h
    omega
  obtain ⟨a,ha,hcross⟩ := degree_ten_nonisolated_cross E v hvno
  have hPdef : 17 ≤ ∑ x ∈ P, (10-degree E x) :=
    crossing_local_defect_seventeen E hs.1 hs.2.1 v a hv10 ha hcross
  have hsum : (∑ x ∈ P, (10-degree E x))+(∑ x ∈ Q, (10-degree E x)) ≤
      totalDefect E := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff : Disjoint P (Z \ P))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hQdef : (∑ x ∈ Q, (10-degree E x)) ≤ 13 := by omega
  have hQmax : ∀ x ∈ Q, degree E x ≤ 9 := by
    intro x hx
    have hle := degree_le_ten E hs.1 hs.2.1 x
    by_contra hh
    have hx10 : degree E x=10 := by omega
    have hxZ := (Finset.mem_sdiff.mp hx).1
    have hxH : x ∈ H := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx10⟩,
        (Finset.mem_sdiff.mp hxZ).2⟩
    have hneq : x ≠ v := fun he => (Finset.mem_sdiff.mp hx).2
      (he.symm ▸ Finset.mem_insert_self v (shadowNeighbors E v))
    have hsub : ({x,v}:Finset V) ⊆ H := Finset.insert_subset hxH
      (Finset.singleton_subset_iff.mpr hv)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_eq_two.mpr ⟨x,v,hneq,rfl⟩] at hc
    omega
  have hclosed : ∀ x ∈ Q, degree E x = 9 → closedNeighbors E x ⊆ Q := by
    intro x hx hx9 y hy
    rcases Finset.mem_insert.mp hy with he | hyN
    · exact he.symm ▸ hx
    · obtain ⟨e,he,hxe,hye,_⟩ := (mem_shadowNeighbors E x y).mp hyN
      have hyZ := arbitrary_residual_isolated E hs x (Finset.mem_sdiff.mp hx).1 e
        (Finset.mem_filter.mpr ⟨he,hxe⟩) hye
      have hyP : y ∉ P := by
        intro hyP
        exact exterior_high_not_adjacent_degree_ten E hs.1 hs.2.1 v x hv10
          (by omega) (Finset.mem_sdiff.mp hx).2 y hyP hyN
      exact Finset.mem_sdiff.mpr ⟨hyZ,hyP⟩
  let Y := Q.filter (fun x => degree E x=9)
  let L := Q.filter (fun x => degree E x≤7)
  have hcover : Y ⊆ L.biUnion (fun u =>
      (shadowNeighbors E u).filter (fun x => degree E x=9)) := by
    intro x hx
    obtain ⟨hxQ,hx9⟩ := Finset.mem_filter.mp hx
    obtain ⟨u,hu,hwide⟩ := degree_nine_has_wide_neighbor E hs x hx9
    have huQ := hclosed x hxQ hx9 (Finset.mem_insert_of_mem hu)
    have hu7 : degree E u ≤ 7 := by
      by_contra h
      have h5 := high_degree_shadow_five E hs.1 hs.2.1 u (by omega)
      omega
    exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr ⟨huQ,hu7⟩,
      Finset.mem_filter.mpr ⟨(shadow_symmetric E x u).mp hu,hx9⟩⟩
  have hYL : Y.card ≤ 4*L.card := by
    calc
      _ ≤ (L.biUnion (fun u => (shadowNeighbors E u).filter
            (fun x => degree E x=9))).card := Finset.card_le_card hcover
      _ ≤ ∑ u ∈ L, ((shadowNeighbors E u).filter (fun x => degree E x=9)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ L, (4:ℕ) := Finset.sum_le_sum (fun u hu =>
        low_degree_nine_neighbor_bound E hs.1 hs.2.1 u (Finset.mem_filter.mp hu).2)
      _ = _ := by simp [Nat.mul_comm]
  obtain ⟨hY,hL,hmin⟩ := nine_vertex_exterior_profile E Q hQ9 hQmax hQdef hYL
  exact nine_exterior_regular_blocks_impossible E hs Q hQmax hmin hY hL hclosed

end CampaignII.Berge
#print axioms CampaignII.Berge.nine_vertex_exterior_profile
#print axioms CampaignII.Berge.nine_exterior_regular_blocks_impossible
#print axioms CampaignII.Berge.residual_fifteen_no_crossing_defect_thirty
