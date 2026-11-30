import CampaignII.BergeLocalRegularNine
import CampaignII.BergeFifteenSingleBlock

/-! Close the degree-nine branch at order fifteen and defect at most
thirty. A regional weighted cover forces regular blocks without a
complete enumeration of the possible irregular local links. -/
namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

namespace FifteenNine

def nine (E : Hypergraph V) (Q : Finset V) : Finset V :=
  Q.filter (fun v => degree E v = 9)

def leDegree (E : Hypergraph V) (Q : Finset V) (d : ℕ) : Finset V :=
  Q.filter (fun v => degree E v ≤ d)

def weakWide (E : Hypergraph V) (Q : Finset V) : Finset V :=
  (leDegree E Q 5).filter (fun v => 6 ≤ (shadowNeighbors E v).card)

omit [Fintype V] in
theorem threshold_mono (E : Hypergraph V) (Q : Finset V) {a b : ℕ}
    (h : a ≤ b) : leDegree E Q a ⊆ leDegree E Q b := by
  intro v hv
  obtain ⟨hvQ,hvD⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hvQ,hvD.trans h⟩

omit [Fintype V] in
theorem nine_partition (E : Hypergraph V) (Q : Finset V)
    (hmax : ∀ v ∈ Q, degree E v ≤ 9) :
    (nine E Q).card+(leDegree E Q 8).card=Q.card := by
  have he : nine E Q = Q \ leDegree E Q 8 := by
    ext v
    by_cases hv : v ∈ Q
    · have := hmax v hv
      simp only [nine,leDegree,Finset.mem_filter,Finset.mem_sdiff,hv,true_and]
      omega
    · simp [nine,leDegree,hv]
  rw [he]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)

omit [Fintype V] in
/-- Local threshold budget with the sum over the actual region, not
the global defect. -/
theorem regional_threshold (E : Hypergraph V) (Q : Finset V)
    (hmax : ∀ v ∈ Q, degree E v ≤ 9) :
    Q.card+(leDegree E Q 8).card+(leDegree E Q 7).card+
      (leDegree E Q 6).card+(leDegree E Q 5).card ≤
        ∑ v ∈ Q,(10-degree E v) := by
  classical
  calc
    _ = ∑ v ∈ Q,(1+(if degree E v≤8 then 1 else 0)+
        (if degree E v≤7 then 1 else 0)+(if degree E v≤6 then 1 else 0)+
        (if degree E v≤5 then 1 else 0):ℕ) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
        Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
        ← Finset.sum_filter,← Finset.sum_filter]
      simp [leDegree]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v hv
      have := hmax v hv
      split <;> split <;> split <;> split <;> omega

omit [Fintype V] in
private theorem codegree_positive (E : Hypergraph V) (v u : V)
    (h : u ∈ shadowNeighbors E v) : 1 ≤ codegree E v u := by
  obtain ⟨e,he,hve,hue,_⟩ := (mem_shadowNeighbors E v u).mp h
  exact Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨he,hve⟩,hue⟩⟩

omit [Fintype V] in
/-- Charge every shadow neighbor one, every high neighbor one more,
and every degree-nine neighbor one more again. -/
theorem shadow_weighted_budget (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (a : V) :
    (shadowNeighbors E a).card+
      ((shadowNeighbors E a).filter (fun x => 8 ≤ degree E x)).card+
      ((shadowNeighbors E a).filter (fun x => degree E x=9)).card ≤ 2*degree E a := by
  classical
  let N := shadowNeighbors E a
  calc
    _ = ∑ x ∈ N,(1+(if 8 ≤ degree E x then 1 else 0)+
        (if degree E x=9 then 1 else 0):ℕ) := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
        ← Finset.sum_filter]
      simp [N]
    _ ≤ ∑ x ∈ N,codegree E a x := by
      apply Finset.sum_le_sum
      intro x hx
      by_cases hx9 : degree E x=9
      · have hx8 : 8 ≤ degree E x := by omega
        rw [if_pos hx8,if_pos hx9]
        have h := degree_nine_codegree_ge_three E hs.1 hs.2.1 x a hx9
          ((shadow_symmetric E a x).mp hx)
        rwa [codegree_symm] at h
      · rw [if_neg hx9]
        by_cases hx8 : 8 ≤ degree E x
        · rw [if_pos hx8]
          have h := codegree_ge_two_of_degree_ge_eight E hs.1 hs.2.1 x a hx8
            ((shadow_symmetric E a x).mp hx)
          rwa [codegree_symm] at h
        · rw [if_neg hx8]
          exact codegree_positive E a x hx
    _ = _ := codegree_sum_shadow E hs.1 a

/-- A nine vertex which does not belong to any regular core must see
a weak wide vertex. This is the contrapositive of the local regular
block theorem; no classification of irregular links is required. -/
theorem irregular_nine_has_weak_wide (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hmax : ∀ v, degree E v ≤ 9)
    (v : V) (h9 : degree E v=9)
    (hno : ¬ ∃ C P : Finset V, v ∈ C ∧ RegularNineBlock E C P) :
    ∃ a ∈ shadowNeighbors E v, degree E a ≤ 5 ∧
      6 ≤ (shadowNeighbors E a).card := by
  classical
  apply Classical.byContradiction
  intro hn
  apply hno
  apply degree_nine_regular_block_local_strong E hs v h9 _ (fun a _ => hmax a)
  intro a ha hw
  by_contra hh
  have ha5 : degree E a ≤ 5 := by omega
  have hne : a ≠ v := by
    intro he
    subst a
    omega
  have haN := (Finset.mem_insert.mp ha).resolve_left hne
  exact hn ⟨a,haN,ha5,hw⟩

omit [Fintype V] in
/-- Count the degree-nine vertices of a region covered by weak wide
neighbors in that region. A sharper individual capacity can be
substituted for the usual bound two. -/
theorem weak_wide_cover_count (E : Hypergraph V) (Q : Finset V) (c : ℕ)
    (hcover : ∀ v ∈ nine E Q, ∃ a ∈ weakWide E Q, a ∈ shadowNeighbors E v)
    (hcap : ∀ a ∈ weakWide E Q,
      ((shadowNeighbors E a).filter (fun v => degree E v=9)).card ≤ c) :
    (nine E Q).card ≤ c*(leDegree E Q 5).card := by
  classical
  let J := weakWide E Q
  let N (v : V) := (shadowNeighbors E v).filter (fun x => degree E x=9)
  have hsub : nine E Q ⊆ J.biUnion N := by
    intro v hv
    obtain ⟨a,ha,hav⟩ := hcover v hv
    exact Finset.mem_biUnion.mpr ⟨a,ha,Finset.mem_filter.mpr
      ⟨(shadow_symmetric E v a).mp hav,(Finset.mem_filter.mp hv).2⟩⟩
  have hcard := Finset.card_le_card (Finset.filter_subset
    (fun v : V => 6 ≤ (shadowNeighbors E v).card) (leDegree E Q 5))
  calc
    _ ≤ (J.biUnion N).card := Finset.card_le_card hsub
    _ ≤ ∑ a ∈ J,(N a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ J,c := Finset.sum_le_sum hcap
    _ = c*J.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left c hcard

omit [Fintype V] in
/-- The ordinary capacity two for weak wide vertices. -/
theorem weak_wide_cover_two (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (Q : Finset V)
    (hcover : ∀ v ∈ nine E Q, ∃ a ∈ weakWide E Q, a ∈ shadowNeighbors E v) :
    (nine E Q).card ≤ 2*(leDegree E Q 5).card := by
  apply weak_wide_cover_count E Q 2 hcover
  intro a ha
  obtain ⟨haJ,haW⟩ := Finset.mem_filter.mp ha
  exact weak_wide_nine_neighbor_bound E hs a (Finset.mem_filter.mp haJ).2 haW

/-- In the exterior of a regular block, a weak wide vertex has at
most l-1 degree-nine neighbors, where l is the number of exterior
low vertices. All its low neighbors are among the other exterior
lows or the two ports. -/
theorem exterior_weak_wide_capacity (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (C P : Finset V)
    (h : RegularNineBlock E C P)
    (Q : Finset V) (hQ : Q = univ \ (C ∪ P))
    (a : V) (ha : a ∈ weakWide E Q) :
    ((shadowNeighbors E a).filter (fun v => degree E v=9)).card+1 ≤
      (leDegree E Q 7).card := by
  classical
  obtain ⟨haJ,haW⟩ := Finset.mem_filter.mp ha
  obtain ⟨haQ,ha5⟩ := Finset.mem_filter.mp haJ
  let L := leDegree E Q 7
  let N := shadowNeighbors E a
  let B := N.filter (fun x => degree E x ≤ 7)
  let H := N.filter (fun x => 8 ≤ degree E x)
  let Y := N.filter (fun x => degree E x=9)
  have haL : a ∈ L := Finset.mem_filter.mpr ⟨haQ,by omega⟩
  have haout : a ∉ C ∪ P := (Finset.mem_sdiff.mp (hQ ▸ haQ)).2
  have hsub : B ⊆ L.erase a ∪ P := by
    intro x hx
    obtain ⟨hxN,hx7⟩ := Finset.mem_filter.mp hx
    have hxC : x ∉ C := by
      intro hh
      have haN := (shadow_symmetric E a x).mp hxN
      exact haout ((h.core_closed x hh) ▸ Finset.mem_insert_of_mem haN)
    by_cases hxP : x ∈ P
    · exact Finset.mem_union_right _ hxP
    · apply Finset.mem_union_left
      have hxQ : x ∈ Q := hQ.symm ▸ Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _,fun hh => (Finset.mem_union.mp hh).elim hxC hxP⟩
      have hne : x ≠ a := by
        intro hh
        subst x
        exact not_mem_own_shadow E a hxN
      exact Finset.mem_erase.mpr ⟨hne,Finset.mem_filter.mpr ⟨hxQ,hx7⟩⟩
  have hB := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem haL,h.ports_card] at hB
  have hpart : H.card+B.card=N.card := by
    have he : H = N \ B := by
      ext x
      by_cases hx : x ∈ N
      · simp only [H,B,Finset.mem_filter,Finset.mem_sdiff,hx,true_and]
        omega
      · simp [H,B,hx]
    rw [he]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hb := shadow_weighted_budget E hs a
  change N.card+H.card+Y.card ≤ 2*degree E a at hb
  change 6 ≤ N.card at haW
  have hl : 0 < L.card := Finset.card_pos.mpr ⟨a,haL⟩
  change Y.card+1 ≤ L.card
  omega

end FifteenNine

/-- At order fifteen and defect at most thirty, any degree-nine
vertex forces the existence of at least one regular block. -/
theorem fifteen_regular_block_exists_of_nine (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V=15)
    (hD : totalDefect E ≤ 30) (hmax : ∀ v, degree E v ≤ 9)
    (h9 : ∃ v, degree E v=9) :
    ∃ C P : Finset V, RegularNineBlock E C P := by
  classical
  apply Classical.byContradiction
  intro hno
  let Q : Finset V := univ
  have hQ : Q.card=15 := by simp [Q,hn]
  have hcover : ∀ v ∈ FifteenNine.nine E Q,
      ∃ a ∈ FifteenNine.weakWide E Q, a ∈ shadowNeighbors E v := by
    intro v hv
    have hv9 := (Finset.mem_filter.mp hv).2
    obtain ⟨a,ha,ha5,haW⟩ := FifteenNine.irregular_nine_has_weak_wide E hs hmax v hv9
      (fun ⟨C,P,_,h⟩ => hno ⟨C,P,h⟩)
    exact ⟨a,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha5⟩,haW⟩,ha⟩
  have hc := FifteenNine.weak_wide_cover_two E hs Q hcover
  have hb := FifteenNine.regional_threshold E Q (fun v _ => hmax v)
  change _ ≤ totalDefect E at hb
  have hpart := FifteenNine.nine_partition E Q (fun v _ => hmax v)
  have hJK := Finset.card_le_card (FifteenNine.threshold_mono E Q (by decide : 5≤6))
  have hKL := Finset.card_le_card (FifteenNine.threshold_mono E Q (by decide : 6≤7))
  obtain ⟨v,hv⟩ := h9
  have hy : 0 < (FifteenNine.nine E Q).card :=
    Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  omega

/-- If a regular block has an exterior degree-nine vertex at the
fifteen-vertex defect-thirty budget, a second disjoint regular block
must exist. Weak wide witnesses alone cannot cover the exterior
degree-nine vertices. -/
theorem fifteen_second_regular_block_of_exterior_nine (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V=15)
    (hD : totalDefect E ≤ 30) (hmax : ∀ v, degree E v ≤ 9)
    (C P : Finset V) (h : RegularNineBlock E C P)
    (h9 : ∃ v ∉ C ∪ P, degree E v=9) :
    ∃ A B : Finset V, RegularNineBlock E A B ∧ Disjoint (C ∪ P) (A ∪ B) := by
  classical
  apply Classical.byContradiction
  intro hno
  let Q := univ \ (C ∪ P)
  have hQ : Q.card=9 := by
    dsimp [Q]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,h.block_card_six E C P]
  have hsum : (∑ v ∈ Q,(10-degree E v))+(∑ v ∈ C ∪ P,(10-degree E v)) =
      totalDefect E := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff : Disjoint (C ∪ P) (univ \ (C ∪ P))).symm,
      Finset.sdiff_union_of_subset (Finset.subset_univ _)]
    rfl
  have hAd := (h.defect_bounds E C P).1
  have hQd : (∑ v ∈ Q,(10-degree E v)) ≤ 20 := by omega
  have hcover : ∀ v ∈ FifteenNine.nine E Q,
      ∃ a ∈ FifteenNine.weakWide E Q, a ∈ shadowNeighbors E v := by
    intro v hv
    obtain ⟨hvQ,hv9⟩ := Finset.mem_filter.mp hv
    have hvout := (Finset.mem_sdiff.mp hvQ).2
    have hnot : ¬ ∃ A B : Finset V, v ∈ A ∧ RegularNineBlock E A B := by
      rintro ⟨A,B,hvA,h'⟩
      rcases h.disjoint_or_eq E C P A B h' with hd | he
      · exact hno ⟨A,B,h',hd⟩
      · exact hvout (he.symm ▸ Finset.mem_union_left B hvA)
    obtain ⟨a,ha,ha5,haW⟩ := FifteenNine.irregular_nine_has_weak_wide E hs hmax v hv9 hnot
    have haout : a ∉ C ∪ P := fun hh =>
      h.outside_high_not_adjacent E hs.1 hs.2.1 C P v hvout (by omega) a hh ha
    have haQ : a ∈ Q := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,haout⟩
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haQ,ha5⟩,haW⟩,ha⟩
  let Y := FifteenNine.nine E Q
  let W := FifteenNine.leDegree E Q 8
  let L := FifteenNine.leDegree E Q 7
  let K := FifteenNine.leDegree E Q 6
  let J := FifteenNine.leDegree E Q 5
  have hpart : Y.card+W.card=Q.card := FifteenNine.nine_partition E Q (fun v _ => hmax v)
  have hb : Q.card+W.card+L.card+K.card+J.card ≤
      ∑ v ∈ Q,(10-degree E v) := FifteenNine.regional_threshold E Q (fun v _ => hmax v)
  have hJK : J.card≤K.card := Finset.card_le_card (FifteenNine.threshold_mono E Q (by decide : 5≤6))
  have hKL : K.card≤L.card := Finset.card_le_card (FifteenNine.threshold_mono E Q (by decide : 6≤7))
  have htwo : Y.card≤2*J.card := FifteenNine.weak_wide_cover_two E hs Q hcover
  obtain ⟨v,hvout,hv9⟩ := h9
  have hy : 0<Y.card := Finset.card_pos.mpr
    ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hvout⟩,hv9⟩⟩
  have hL : L.card≤2 := by omega
  have hsharp (a : V) (ha : a ∈ FifteenNine.weakWide E Q) :
      ((shadowNeighbors E a).filter (fun x => degree E x=9)).card+1 ≤ L.card :=
    FifteenNine.exterior_weak_wide_capacity E hs C P h Q rfl a ha
  have hone : Y.card≤J.card := by
    have hh := FifteenNine.weak_wide_cover_count E Q 1 hcover
      (fun a ha => by have := hsharp a ha; omega)
    simpa [Y,J] using hh
  have hl2 : L.card=2 := by
    by_contra hn2
    have hzero := FifteenNine.weak_wide_cover_count E Q 0 hcover
      (fun a ha => by have := hsharp a ha; omega)
    change Y.card ≤ 0*J.card at hzero
    omega
  omega

/-- Complete kernel exclusion of the degree-nine branch, including
irregular vertices, at order fifteen and total defect thirty or less. -/
theorem fifteen_defect_thirty_no_nine (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V=15)
    (hD : totalDefect E ≤ 30) (hmax : ∀ v, degree E v ≤ 9) :
    ∀ v, degree E v ≤ 8 := by
  classical
  intro v
  by_contra hh
  have hv9 : degree E v=9 := by have := hmax v; omega
  obtain ⟨C,P,h⟩ := fifteen_regular_block_exists_of_nine E hs hn hD hmax ⟨v,hv9⟩
  by_cases hex : ∃ x ∉ C ∪ P, degree E x=9
  · obtain ⟨A,B,h',hd⟩ := fifteen_second_regular_block_of_exterior_nine E hs hn hD hmax C P h hex
    exact fifteen_two_regular_blocks_impossible E hs hn hD C P A B h h' hd
  · apply fifteen_regular_block_no_exterior_nine_impossible E hs hn hD C P h
    intro x hx
    have := hmax x
    have hne : degree E x ≠ 9 := fun he => hex ⟨x,hx,he⟩
    omega

#print axioms FifteenNine.threshold_mono
#print axioms FifteenNine.nine_partition
#print axioms FifteenNine.regional_threshold
#print axioms FifteenNine.shadow_weighted_budget
#print axioms FifteenNine.irregular_nine_has_weak_wide
#print axioms FifteenNine.weak_wide_cover_count
#print axioms FifteenNine.weak_wide_cover_two
#print axioms FifteenNine.exterior_weak_wide_capacity
#print axioms fifteen_regular_block_exists_of_nine
#print axioms fifteen_second_regular_block_of_exterior_nine
#print axioms fifteen_defect_thirty_no_nine
#check fifteen_defect_thirty_no_nine

end CampaignII.Berge
