import CampaignII.BergeArbitraryOrderReduction
import CampaignII.BergeEightBlocks

/-! Small-order exclusions for arbitrary residues. The arguments use
literal shadow and codegree constraints, not a hypergraph enumeration. -/
namespace CampaignII.Berge
open Finset
open scoped BigOperators

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
/-- No exterior high vertex can see a degree-ten closed neighborhood,
even if the latter is not isolated. -/
theorem exterior_high_avoids_ten_closed (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v w : V) (hv : degree E v = 10)
    (hw : 8 ≤ degree E w) (hout : w ∉ closedNeighbors E v)
    (b : V) (hb : b ∈ closedNeighbors E v) :
    b ∉ shadowNeighbors E w := by
  intro h
  obtain ⟨e,he,hwe,hbe,_⟩ := (mem_shadowNeighbors E w b).mp h
  rcases Finset.mem_insert.mp hb with heq | hbN
  · subst b
    exact hout (edge_subset_closed E v e he hbe hwe)
  · have h7 := crossing_exterior_degree_le_seven E hs.1 hs.2.1 v b hv hbN
      e he hbe w hwe hout
    omega

/-- With at most eleven vertices, a nonisolated degree-ten center is
the only vertex of degree at least eight. -/
theorem small_crossing_ten_other_low (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V ≤ 11)
    (v : V) (hv : degree E v = 10)
    (hi : ¬ IsolatedSet E (closedNeighbors E v)) :
    ∀ w : V, w ≠ v → degree E w ≤ 7 := by
  classical
  obtain ⟨a,ha,hcross⟩ := degree_ten_nonisolated_cross E v hi
  intro w hw
  by_cases hmem : w ∈ closedNeighbors E v
  · have hwN := (Finset.mem_insert.mp hmem).resolve_left hw
    exact crossing_all_neighbors_low E hs.1 hs.2.1 v a hv ha hcross w hwN
  · by_contra h
    let P := closedNeighbors E v
    have hP : P.card = 6 := closed_card_six E hs.1 hs.2.1 v hv
    have hsub : shadowNeighbors E w ⊆ (Finset.univ \ P).erase w := by
      intro b hb
      refine Finset.mem_erase.mpr ⟨fun he => not_mem_own_shadow E w (he ▸ hb),?_⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hbP =>
        exterior_high_avoids_ten_closed E hs v w hv (by omega) hmem b hbP hb⟩
    have hwP : w ∈ Finset.univ \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hmem⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hwP,Finset.card_sdiff (Finset.subset_univ P),
      Finset.card_univ,hP,high_degree_shadow_five E hs.1 hs.2.1 w (by omega)] at hc
    omega

/-- The degree-ten crossing costs at least 3n-1 units of defect at
orders at most eleven, using a degree-five crossing neighbor. -/
theorem small_crossing_ten_defect (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V ≤ 11)
    (v : V) (hv : degree E v = 10)
    (hi : ¬ IsolatedSet E (closedNeighbors E v)) :
    3*Fintype.card V ≤ totalDefect E+1 := by
  classical
  obtain ⟨a,ha,e,he,hae,u,hue,hout⟩ := degree_ten_nonisolated_cross E v hi
  have ha5 := crossing_neighbor_degree_le_five E hs.1 hs.2.1 v a hv ha e he hae u hue hout
  have hav : a ≠ v := fun h => not_mem_own_shadow E v (h ▸ ha)
  let R := ((Finset.univ : Finset V).erase v).erase a
  have haR : a ∈ (Finset.univ : Finset V).erase v := Finset.mem_erase.mpr ⟨hav,Finset.mem_univ _⟩
  have hR : R.card = Fintype.card V-1-1 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem haR,Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ]
  have hN := closed_card_six E hs.1 hs.2.1 v hv
  have hn6 := Finset.card_le_univ (closedNeighbors E v)
  rw [hN] at hn6
  have hsum : 3*R.card ≤ ∑ b ∈ R, (10-degree E b) := by
    calc
      _ = ∑ _b ∈ R, (3:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro b hb
        have hbv := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
        have h7 := small_crossing_ten_other_low E hs hn v hv hi b hbv
        omega
  have hsplit : (∑ b ∈ R, (10-degree E b)) + (10-degree E a) +
      (10-degree E v) = totalDefect E := by
    unfold totalDefect
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
      ← Finset.sum_erase_add _ _ haR]
  rw [hR] at hsum
  omega

/-- If an isolated degree-ten component occurs at order 7..11, the
complement has at most five vertices and is itself complete. -/
theorem small_isolated_ten_edges (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V ≤ 11)
    (v : V) (hv : degree E v = 10)
    (hi : IsolatedSet E (closedNeighbors E v)) :
    E.card = 20+(Fintype.card V-6).choose 3 := by
  classical
  let P := closedNeighbors E v
  let R := Finset.univ \ P
  have hP : P.card = 6 := closed_card_six E hs.1 hs.2.1 v hv
  have hR : R.card = Fintype.card V-6 := by
    dsimp [R]
    rw [Finset.card_sdiff (Finset.subset_univ P),Finset.card_univ,hP]
  have hRiso : IsolatedSet E R := by
    intro a ha e he b hb
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro hbP
    have haP := hi b hbP e (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,hb⟩)
      (Finset.mem_filter.mp he).2
    exact (Finset.mem_sdiff.mp ha).2 haP
  have hPc := isolated_six_complete E hs P (by omega) hi
  have hRc := isolated_six_complete E hs R (by omega) hRiso
  have hE : E = P.powersetCard 3 ∪ R.powersetCard 3 := by
    apply Finset.Subset.antisymm _ (Finset.union_subset hPc hRc)
    intro e he
    have he3 := hs.1 e he
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    by_cases haP : a ∈ P
    · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr
        ⟨hi a haP e (Finset.mem_filter.mpr ⟨he,ha⟩),he3⟩)
    · have haR : a ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,haP⟩
      exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr
        ⟨hRiso a haR e (Finset.mem_filter.mpr ⟨he,ha⟩),he3⟩)
  have hd : Disjoint (P.powersetCard 3) (R.powersetCard 3) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨heP,he3⟩ := Finset.mem_powersetCard.mp he
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hf).1 ha)).2 (heP ha)
  rw [hE,Finset.card_union_of_disjoint hd,Finset.card_powersetCard,
    Finset.card_powersetCard,hP,hR]
  rw [show Nat.choose 6 3 = 20 by decide]

omit [Fintype V] in
private theorem positive_codegree_of_shadow (E : Hypergraph V) (v u : V)
    (hu : u ∈ shadowNeighbors E v) : 1 ≤ codegree E v u := by
  obtain ⟨e,he,hve,hue,_⟩ := (mem_shadowNeighbors E v u).mp hu
  exact Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨he,hve⟩,hue⟩⟩

omit [Fintype V] in
/-- A wide vertex of degree at most five supports at most two
degree-nine neighbors. Every shadow neighbor consumes one codegree
incidence, and every degree-nine neighbor consumes two extra ones. -/
theorem weak_wide_nine_neighbor_bound (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v : V)
    (hv : degree E v ≤ 5) (hw : 6 ≤ (shadowNeighbors E v).card) :
    ((shadowNeighbors E v).filter (fun u => degree E u = 9)).card ≤ 2 := by
  classical
  let N := shadowNeighbors E v
  let Y := N.filter (fun u => degree E u = 9)
  have hY : Y ⊆ N := Finset.filter_subset _ _
  have hsum : N.card+2*Y.card ≤ 2*degree E v := by
    calc
      _ = ∑ u ∈ N, (1+(if degree E u = 9 then 2 else 0):ℕ) := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        simp [Y,Nat.mul_comm]
      _ ≤ ∑ u ∈ N, codegree E v u := by
        apply Finset.sum_le_sum
        intro u hu
        by_cases h9 : degree E u = 9
        · rw [if_pos h9]
          have hc := degree_nine_codegree_ge_three E hs.1 hs.2.1 u v h9
            ((shadow_symmetric E v u).mp hu)
          rw [codegree_symm E u v] at hc
          exact hc
        · rw [if_neg h9]
          exact positive_codegree_of_shadow E v u hu
      _ = _ := codegree_sum_shadow E hs.1 v
  change 6 ≤ N.card at hw
  change Y.card ≤ 2
  omega

/-- A wide degree-six/seven vertex requires two distinct low-degree
neighbors in addition to itself. -/
theorem wide_six_seven_three_low (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v : V)
    (h6 : 6 ≤ degree E v) (hw : 6 ≤ (shadowNeighbors E v).card) :
    3 ≤ (Finset.univ.filter (fun u => degree E u ≤ 7)).card := by
  classical
  have hv7 : degree E v ≤ 7 := by
    by_contra hn
    have := high_degree_shadow_five E hs.1 hs.2.1 v (by omega)
    omega
  obtain ⟨S,p,L,hS,hp,hd,hN,hLsub,hLc,hlink⟩ :=
    wide_link_six_seven E hs.1 hs.2.1 v h6 hw
  have hlow : p ⊆ Finset.univ.filter (fun u => degree E u ≤ 7) := by
    intro u hu
    have huN : u ∈ shadowNeighbors E v := by rw [hN]; exact Finset.mem_union_right _ hu
    have h1 := wide_link_pair_codegree_one E v S p L hd hN hLsub hlink u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,codegree_one_neighbor_low E hs.1 hs.2.1 v u huN h1⟩
  have hvp : v ∉ p := by
    intro h
    apply not_mem_own_shadow E v
    rw [hN]
    exact Finset.mem_union_right _ h
  have hcard := Finset.card_le_card (Finset.insert_subset
    (Finset.mem_filter.mpr ⟨Finset.mem_univ v,hv7⟩) hlow)
  rw [Finset.card_insert_of_not_mem hvp,hp] at hcard
  omega

/-- If there are at most two low vertices and no degree-ten vertex,
the defect is at least twice the order. -/
theorem few_low_no_ten_defect (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (h9 : ∀ v : V, degree E v ≤ 9)
    (hlow : (Finset.univ.filter (fun u => degree E u ≤ 7)).card ≤ 2) :
    2*Fintype.card V ≤ totalDefect E := by
  classical
  let W := Finset.univ.filter (fun u => degree E u ≤ 8)
  let L := Finset.univ.filter (fun u => degree E u ≤ 7)
  let B := Finset.univ.filter (fun u => 6 ≤ (shadowNeighbors E u).card)
  let Y := Finset.univ.filter (fun u => degree E u = 9)
  have hB5 : ∀ v ∈ B, degree E v ≤ 5 := by
    intro v hv
    by_contra hh
    have h := wide_six_seven_three_low E hs v (by omega) (Finset.mem_filter.mp hv).2
    omega
  have hcover : Y ⊆ B.biUnion (fun u =>
      (shadowNeighbors E u).filter (fun v => degree E v = 9)) := by
    intro v hv
    obtain ⟨u,hu,hw⟩ := degree_nine_has_wide_neighbor E hs v (Finset.mem_filter.mp hv).2
    exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩,
      Finset.mem_filter.mpr ⟨(shadow_symmetric E v u).mp hu,(Finset.mem_filter.mp hv).2⟩⟩
  have hY : Y.card ≤ 2*B.card := by
    calc
      _ ≤ (B.biUnion (fun u => (shadowNeighbors E u).filter
        (fun v => degree E v = 9))).card := Finset.card_le_card hcover
      _ ≤ ∑ u ∈ B, ((shadowNeighbors E u).filter (fun v => degree E v = 9)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ B, (2:ℕ) := Finset.sum_le_sum (fun u hu =>
        weak_wide_nine_neighbor_bound E hs u (hB5 u hu) (Finset.mem_filter.mp hu).2)
      _ = _ := by simp [Nat.mul_comm]
  have hYeq : Y = Finset.univ \ W := by
    ext v
    simp only [Y,W,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
    have := h9 v
    omega
  have hYW : Y.card+W.card=Fintype.card V := by
    rw [hYeq,← Finset.card_univ]
    exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
  have hB6 : B ⊆ Finset.univ.filter (fun v => degree E v ≤ 6) :=
    fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := hB5 v hv; omega⟩
  have hB5' : B ⊆ Finset.univ.filter (fun v => degree E v ≤ 5) :=
    fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hB5 v hv⟩
  have hbudget := residual_degree_budget_five E (Finset.univ : Finset V) (fun v _ => h9 v)
  rw [Finset.card_univ] at hbudget
  change Fintype.card V+W.card+L.card+_+_ ≤ totalDefect E at hbudget
  have h1 := Finset.card_le_card hB6
  have h2 := Finset.card_le_card hB5'
  omega

/-- Every no-degree-ten system on at least seven vertices has defect
at least n+6. The cases with at most two low vertices in fact have
defect at least 2n. -/
theorem no_ten_small_defect_lower (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : 6 ≤ Fintype.card V)
    (h9 : ∀ v : V, degree E v ≤ 9) :
    Fintype.card V+6 ≤ totalDefect E := by
  classical
  let L := Finset.univ.filter (fun u => degree E u ≤ 7)
  by_cases hL : L.card ≤ 2
  · have h := few_low_no_ten_defect E hs h9 hL
    omega
  · have hsub : L ⊆ Finset.univ.filter (fun u => degree E u ≤ 8) := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        have := (Finset.mem_filter.mp hu).2
        omega⟩
    have hcard := Finset.card_le_card hsub
    have hb := residual_degree_budget_five E (Finset.univ : Finset V) (fun v _ => h9 v)
    rw [Finset.card_univ] at hb
    change _+_+L.card+_+_ ≤ _ at hb
    omega

/-- Dense small-order systems either contain a complete isolated
six-block or obey an improved universal edge bound. -/
theorem small_order_dense_alternative (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : 7 ≤ Fintype.card V)
    (hn' : Fintype.card V ≤ 11) :
    E.card = 20+(Fintype.card V-6).choose 3 ∨
    Fintype.card V+6 ≤ totalDefect E := by
  classical
  by_cases h : ∃ v : V, degree E v = 10
  · obtain ⟨v,hv⟩ := h
    by_cases hi : IsolatedSet E (closedNeighbors E v)
    · exact Or.inl (small_isolated_ten_edges E hs hn' v hv hi)
    · have hd := small_crossing_ten_defect E hs hn' v hv hi
      exact Or.inr (by omega)
  · right
    apply no_ten_small_defect_lower E hs (by omega)
    intro v
    have hle := degree_le_ten E hs.1 hs.2.1 v
    by_contra hh
    exact h ⟨v,by omega⟩


/-- A codegree-four neighbor of degree at least six cannot be wide:
otherwise its crossing would force degree five. -/
theorem nine_four_neighbor_narrow_of_six (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v a : V) (h9 : degree E v = 9)
    (ha : a ∈ shadowNeighbors E v) (h4 : codegree E v a = 4)
    (h6 : 6 ≤ degree E a) : (shadowNeighbors E a).card ≤ 5 := by
  classical
  by_contra hn
  let P := closedNeighbors E v
  have hN := high_degree_shadow_five E hs.1 hs.2.1 v (by omega)
  have hP : P.card = 6 := by
    dsimp [P,closedNeighbors]
    rw [Finset.card_insert_of_not_mem (not_mem_own_shadow E v),hN]
  have haP : a ∈ P := Finset.mem_insert.mpr (Or.inr ha)
  have hcross : ∃ u ∈ shadowNeighbors E a, u ∉ P := by
    by_contra hh
    have hsub : shadowNeighbors E a ⊆ P.erase a := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨fun he => not_mem_own_shadow E a (he ▸ hu),
        by by_contra hout; exact hh ⟨u,hu,hout⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem haP,hP] at hc
    omega
  obtain ⟨u,hu,hout⟩ := hcross
  obtain ⟨e,he,hae,hue,_⟩ := (mem_shadowNeighbors E a u).mp hu
  have h5 := (codegree_four_crossing_incident E hs.1 hs.2.1 v a h9 ha h4
    e he hae u hue hout).1
  omega

/-- Locked four-vertex core under the simple minimum-degree hypothesis,
without a twelve-vertex or fixed-defect hypothesis. -/
theorem degree_nine_locked_core_min_six (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hmin : ∀ a : V, 6 ≤ degree E a)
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
      have hn := nine_four_neighbor_narrow_of_six E hs v a h9 hm h4 (hmin a)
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

/-- Regularize a locked core when all vertices have degree at least six
and at most nine. This avoids the previous special residual budget. -/
theorem locked_core_regular_min_six (E : Hypergraph V)
    (hs : BergeSixStarSaturated E)
    (hmin : ∀ a : V, 6 ≤ degree E a) (hmax : ∀ a : V, degree E a ≤ 9)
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
  have haR : RegularCorePort E C a := Or.inr (h.strong_wide_port E hs v C P a ha hw (hmin a))
  have hbR : RegularCorePort E C b := by
    by_cases hwide : 6 ≤ (shadowNeighbors E b).card
    · exact Or.inr (h.strong_wide_port E hs v C P b hbP hwide (hmin b))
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
    ⟨a,ha,(h.strong_wide_port E hs v C P a ha hw (hmin a)).1⟩⟩

theorem degree_nine_regular_block_min_six (E : Hypergraph V)
    (hs : BergeSixStarSaturated E)
    (hmin : ∀ a : V, 6 ≤ degree E a) (hmax : ∀ a : V, degree E a ≤ 9)
    (v : V) (h9 : degree E v = 9) :
    ∃ C P : Finset V, v ∈ C ∧ RegularNineBlock E C P := by
  obtain ⟨C,P,h⟩ := degree_nine_locked_core_min_six E hs hmin v h9
  exact ⟨C,P,h.center_mem,locked_core_regular_min_six E hs hmin hmax v C P h⟩

/-- A high exterior vertex needs at least six exterior vertices, since
it avoids every member of a regular block. -/
theorem regular_block_small_outside_low (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V ≤ 11)
    (C P : Finset V) (h : RegularNineBlock E C P)
    (v : V) (hv : v ∉ C ∪ P) : degree E v ≤ 7 := by
  classical
  by_contra h8
  let R := Finset.univ \ (C ∪ P)
  have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩
  have hsub : shadowNeighbors E v ⊆ R.erase v := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨fun he => not_mem_own_shadow E v (he ▸ hx),?_⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hm =>
      h.outside_high_not_adjacent E hs.1 hs.2.1 C P v hv (by omega) x hm hx⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hvR] at hc
  have hR : R.card = Fintype.card V-6 := by
    dsimp [R]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,h.block_card_six E C P]
  rw [hR,high_degree_shadow_five E hs.1 hs.2.1 v (by omega)] at hc
  omega

/-- Equality at the first dense no-ten defect threshold is impossible
for residual orders seven through eleven. -/
theorem no_ten_small_defect_strict (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : 7 ≤ Fintype.card V)
    (hn' : Fintype.card V ≤ 11) (hmax : ∀ v : V, degree E v ≤ 9) :
    Fintype.card V+7 ≤ totalDefect E := by
  classical
  by_contra hD
  let W := Finset.univ.filter (fun u => degree E u ≤ 8)
  let L := Finset.univ.filter (fun u => degree E u ≤ 7)
  let K := Finset.univ.filter (fun u => degree E u ≤ 6)
  have hL : 3 ≤ L.card := by
    by_contra hh
    have := few_low_no_ten_defect E hs hmax (by omega : L.card ≤ 2)
    omega
  have hLW : L ⊆ W := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      have := (Finset.mem_filter.mp hu).2
      omega⟩
  have hLle := Finset.card_le_card hLW
  have hbudget := residual_degree_budget_five E (Finset.univ : Finset V) (fun v _ => hmax v)
  rw [Finset.card_univ] at hbudget
  change Fintype.card V+W.card+L.card+K.card+_ ≤ totalDefect E at hbudget
  have hL3 : L.card = 3 := by omega
  have hW3 : W.card = 3 := by omega
  have hK0 : K.card = 0 := by omega
  have hmin : ∀ v : V, 7 ≤ degree E v := by
    intro v
    by_contra hh
    have hvK : v ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have := Finset.card_pos.mpr ⟨v,hvK⟩
    omega
  have hnine : ∃ v : V, degree E v = 9 := by
    have hc : (Finset.univ \ W).card = Fintype.card V-W.card := by
      rw [Finset.card_sdiff (Finset.subset_univ W),Finset.card_univ]
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (Finset.univ \ W).card by omega)
    have hh := hmax v
    have hv9 : ¬ degree E v ≤ 8 := fun h => (Finset.mem_sdiff.mp hv).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact ⟨v,by omega⟩
  obtain ⟨v,hv⟩ := hnine
  obtain ⟨C,P,_,h⟩ := degree_nine_regular_block_min_six E hs (fun x => by have := hmin x; omega) hmax v hv
  have hnotC : (Finset.univ \ C) ⊆ L := by
    intro x hx
    have hxC := (Finset.mem_sdiff.mp hx).2
    have hx7 : degree E x ≤ 7 := by
      by_cases hp : x ∈ P
      · exact h.port_low E C P x hp
      · exact regular_block_small_outside_low E hs hn' C P h x (fun h' =>
          (Finset.mem_union.mp h').elim hxC hp)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx7⟩
  have hc := Finset.card_le_card hnotC
  rw [Finset.card_sdiff (Finset.subset_univ C),Finset.card_univ,h.core_card,hL3] at hc
  have hn7 : Fintype.card V = 7 := by omega
  have hR : (Finset.univ \ (C ∪ P)).card = 1 := by
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,
      h.block_card_six E C P,hn7]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (Finset.univ \ (C ∪ P)).card by omega)
  have hxout := (Finset.mem_sdiff.mp hx).2
  have hNsub : shadowNeighbors E x ⊆ (Finset.univ \ C).erase x := by
    intro u hu
    refine Finset.mem_erase.mpr ⟨fun he => not_mem_own_shadow E x (he ▸ hu),?_⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    intro huC
    have hxN := (shadow_symmetric E x u).mp hu
    exact hxout ((h.core_closed u huC) ▸ Finset.mem_insert_of_mem hxN)
  have hxC : x ∈ Finset.univ \ C := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _,fun hxC => hxout (Finset.mem_union_left _ hxC)⟩
  have hN := Finset.card_le_card hNsub
  rw [Finset.card_erase_of_mem hxC,Finset.card_sdiff (Finset.subset_univ C),
    Finset.card_univ,hn7,h.core_card] at hN
  have hp := shadow_pair_bound E hs.1 x
  have hchoose := Nat.choose_le_choose 2 hN
  have hminx := hmin x
  norm_num [Nat.choose] at hchoose
  omega

/-- Strict dense alternative on small nonmultiples of six. -/
theorem small_order_dense_strict_alternative (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : 7 ≤ Fintype.card V)
    (hn' : Fintype.card V ≤ 11) :
    E.card = 20+(Fintype.card V-6).choose 3 ∨
    Fintype.card V+7 ≤ totalDefect E := by
  classical
  by_cases h : ∃ v : V, degree E v = 10
  · obtain ⟨v,hv⟩ := h
    by_cases hi : IsolatedSet E (closedNeighbors E v)
    · exact Or.inl (small_isolated_ten_edges E hs hn' v hv hi)
    · have hd := small_crossing_ten_defect E hs hn' v hv hi
      exact Or.inr (by omega)
  · right
    apply no_ten_small_defect_strict E hs hn hn'
    intro v
    have hle := degree_le_ten E hs.1 hs.2.1 v
    by_contra hh
    exact h ⟨v,by omega⟩

/-- Concrete negative band for the five small nonmultiples. The only
possible dense exception is the isolated complete six-block plus its
small complete complement. -/
theorem small_order_edge_constraints (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : 7 ≤ Fintype.card V)
    (hn' : Fintype.card V ≤ 11) :
    E.card = 20+(Fintype.card V-6).choose 3 ∨
    3*E.card+7 ≤ 9*Fintype.card V := by
  have h := small_order_dense_strict_alternative E hs hn hn'
  have hd := totalDefect_add_edges E hs.1 hs.2.1
  omega


omit [Fintype V] in
/-- Every crossing vertex of a degree-ten closed neighborhood has
exactly one crossing incident edge. -/
theorem ten_crossing_incident_card (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v a : V) (hv : degree E v = 10)
    (ha : a ∈ shadowNeighbors E v)
    (hc : CrossingAt E (closedNeighbors E v) a) :
    ((incident E a).filter (fun e => ¬ e ⊆ closedNeighbors E v)).card = 1 := by
  classical
  obtain ⟨e,he,hae,u,hue,hout⟩ := hc
  have hex := crossing_exact_incident E hs.1 hs.2.1 v a hv ha e he hae u hue hout
  have hEq : (incident E a).filter (fun g => ¬ g ⊆ closedNeighbors E v) = {e} := by
    ext g
    constructor
    · intro hg
      obtain ⟨hgI,hgout⟩ := Finset.mem_filter.mp hg
      rw [hex] at hgI
      rcases Finset.mem_insert.mp hgI with h | h
      · exact Finset.mem_singleton.mpr h
      · obtain ⟨b,hb,hbg⟩ := Finset.mem_image.mp h
        have hgsub : g ⊆ closedNeighbors E v := by
          rw [← hbg]
          exact Finset.insert_subset (Finset.mem_insert_self _ _)
            (Finset.insert_subset (Finset.mem_insert_of_mem ha)
              (Finset.singleton_subset_iff.mpr
                (Finset.mem_insert_of_mem (Finset.mem_erase.mp hb).2)))
        exact False.elim (hgout hgsub)
    · intro hg
      obtain rfl := Finset.mem_singleton.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he,hae⟩,fun hh => hout (hh hue)⟩
  rw [hEq,Finset.card_singleton]

/-- A crossing degree-ten closed neighborhood consumes six vertices
but can contribute at most fifteen edges that meet it. The other edges
are entirely exterior. This improves the global degree bound for small
orders and does not require any ambient congruence. -/
theorem crossing_ten_edge_bound (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (v : V) (hv : degree E v = 10)
    (hi : ¬ IsolatedSet E (closedNeighbors E v)) :
    E.card ≤ 15+(Fintype.card V-6).choose 3 := by
  classical
  let P := closedNeighbors E v
  let R := Finset.univ \ P
  let A := P.filter (CrossingAt E P)
  let T := E.filter (fun e => e ⊆ P)
  let X := E.filter (fun e => ¬ e ⊆ P ∧ ¬ e ⊆ R)
  let F := E.filter (fun e => e ⊆ R)
  have hP : P.card = 6 := closed_card_six E hs.1 hs.2.1 v hv
  have hvP : v ∈ P := Finset.mem_insert_self _ _
  have hvA : v ∉ A := by
    intro h
    obtain ⟨e,he,hve,u,hue,hout⟩ := (Finset.mem_filter.mp h).2
    exact hout (edge_subset_closed E v e he hve hue)
  have hA : A ⊆ P.erase v := by
    intro a ha
    exact Finset.mem_erase.mpr ⟨fun hh => hvA (hh ▸ ha),(Finset.mem_filter.mp ha).1⟩
  obtain ⟨a,ha,hcross⟩ := degree_ten_nonisolated_cross E v hi
  have hlow (x : V) (hx : x ∈ P.erase v) : degree E x ≤ 7 := by
    have hxN := (Finset.mem_insert.mp (Finset.mem_erase.mp hx).2).resolve_left (Finset.mem_erase.mp hx).1
    exact crossing_all_neighbors_low E hs.1 hs.2.1 v a hv ha hcross x hxN
  have hTsub (x : V) : incident T x ⊆ incident E x := by
    intro e he
    obtain ⟨heT,hx⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heT).1,hx⟩
  have hTle (x : V) : degree T x ≤ degree E x := Finset.card_le_card (hTsub x)
  have hT4 (x : V) (hx : x ∈ A) : degree T x ≤ 4 := by
    obtain ⟨e,he,hxe,u,hue,hout⟩ := (Finset.mem_filter.mp hx).2
    have hxN := (Finset.mem_insert.mp (Finset.mem_filter.mp hx).1).resolve_left
      (fun hh => hvA (hh ▸ hx))
    have hx5 := crossing_neighbor_degree_le_five E hs.1 hs.2.1 v x hv hxN
      e he hxe u hue hout
    have heT : e ∉ incident T x := by
      intro hh
      exact hout ((Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2 hue)
    have hcard := Finset.card_le_card (Finset.insert_subset
      (Finset.mem_filter.mpr ⟨he,hxe⟩ : e ∈ incident E x) (hTsub x))
    rw [Finset.card_insert_of_not_mem heT] at hcard
    change degree T x+1 ≤ degree E x at hcard
    omega
  have hTbound (x : V) (hx : x ∈ P.erase v) :
      degree T x + (if x ∈ A then 3 else 0) ≤ 7 := by
    by_cases hh : x ∈ A
    · rw [if_pos hh]
      have := hT4 x hh
      omega
    · rw [if_neg hh]
      have := hTle x
      have := hlow x hx
      omega
  have hsum : (∑ x ∈ P.erase v, degree T x)+3*A.card ≤ 35 := by
    calc
      _ = ∑ x ∈ P.erase v, (degree T x + (if x ∈ A then 3 else 0)) := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        have heq : (P.erase v).filter (fun x => x ∈ A) = A :=
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hA)
        rw [heq]
        simp [Nat.mul_comm]
      _ ≤ ∑ _x ∈ P.erase v, (7:ℕ) := Finset.sum_le_sum hTbound
      _ = _ := by rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_erase_of_mem hvP,hP]
  have hsumP : (∑ x ∈ P, degree T x)+3*A.card ≤ 45 := by
    rw [← Finset.sum_erase_add _ _ hvP]
    have hTv := hTle v
    omega
  have hsumall : (∑ x ∈ P, degree T x) = ∑ x : V, degree T x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    have heq : incident T x = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro e he
      exact hx ((Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        (Finset.mem_filter.mp he).2)
    simp [degree,heq]
  have hTu : ThreeUniform T := fun e he => hs.1 e (Finset.mem_filter.mp he).1
  rw [hsumall,degree_sum_eq_three_mul T hTu] at hsumP
  have hTcard : T.card+A.card ≤ 15 := by omega
  have hXsub : X ⊆ A.biUnion (fun x => (incident E x).filter (fun e => ¬ e ⊆ P)) := by
    intro e he
    obtain ⟨heE,hnotP,hnotR⟩ := Finset.mem_filter.mp he
    have hnotR' : ∃ x ∈ e, x ∈ P := by
      apply Classical.byContradiction
      intro hn
      apply hnotR
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hp => hn ⟨x,hx,hp⟩⟩
    have hnotP' : ∃ u ∈ e, u ∉ P := by
      apply Classical.byContradiction
      intro hn
      apply hnotP
      intro u hu
      by_contra hh
      exact hn ⟨u,hu,hh⟩
    obtain ⟨x,hx,hxP⟩ := hnotR'
    obtain ⟨u,hu,huP⟩ := hnotP'
    have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hxP,e,heE,hx,u,hu,huP⟩
    exact Finset.mem_biUnion.mpr ⟨x,hxA,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨heE,hx⟩,hnotP⟩⟩
  have hX : X.card ≤ A.card := by
    calc
      _ ≤ (A.biUnion (fun x => (incident E x).filter (fun e => ¬ e ⊆ P))).card :=
        Finset.card_le_card hXsub
      _ ≤ ∑ x ∈ A, ((incident E x).filter (fun e => ¬ e ⊆ P)).card :=
        Finset.card_biUnion_le
      _ = ∑ _x ∈ A, (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxN := (Finset.mem_insert.mp (Finset.mem_filter.mp hx).1).resolve_left
          (fun hh => hvA (hh ▸ hx))
        exact ten_crossing_incident_card E hs v x hv hxN (Finset.mem_filter.mp hx).2
      _ = _ := by simp
  have hFsub : F ⊆ R.powersetCard 3 := by
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2,hs.1 e (Finset.mem_filter.mp he).1⟩
  have hF := Finset.card_le_card hFsub
  have hR : R.card = Fintype.card V-6 := by
    dsimp [R]
    rw [Finset.card_sdiff (Finset.subset_univ P),Finset.card_univ,hP]
  rw [Finset.card_powersetCard,hR] at hF
  have hcover : E ⊆ T ∪ X ∪ F := by
    intro e he
    by_cases hp : e ⊆ P
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he,hp⟩))
    by_cases hr : e ⊆ R
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,hr⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he,hp,hr⟩))
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hc' := Finset.card_union_le T X
  omega

/-! A shadow-cut bound for a narrow degree-eight neighborhood. -/

omit [Fintype V] in
theorem codegree_le_shadow_inter (E : Hypergraph V) (hu : ThreeUniform E)
    (v x : V) (hx : x ∈ shadowNeighbors E v) :
    codegree E v x ≤ (shadowNeighbors E x ∩ shadowNeighbors E v).card := by
  classical
  let N := shadowNeighbors E v
  let S := shadowNeighbors E x ∩ N
  have hxv : x ≠ v := fun h => not_mem_own_shadow E v (h ▸ hx)
  have hxS : x ∉ S := fun h => not_mem_own_shadow E x (Finset.mem_inter.mp h).1
  rw [codegree_eq_link_filter E v x hxv]
  have hsub : (((incident E v).image fun e => e.erase v).filter fun p => x ∈ p) ⊆
      (((insert x S).powersetCard 2).filter fun p => x ∈ p) := by
    intro p hp
    obtain ⟨hp,hxp⟩ := Finset.mem_filter.mp hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨heE,hve⟩ := Finset.mem_filter.mp he
    have hxe := (Finset.mem_erase.mp hxp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,hxp⟩
    · intro y hy
      by_cases h : y = x
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
          ⟨shadow_of_edge E e heE x y hxe (Finset.mem_erase.mp hy).2 h,
            Finset.mem_biUnion.mpr ⟨e,he,hy⟩⟩)
    · rw [Finset.card_erase_of_mem hve,hu e heE]
  have h := Finset.card_le_card hsub
  rw [complete_pairs_filter_card _ x (Finset.mem_insert_self _ _),
    Finset.card_insert_of_not_mem hxS] at h
  simpa [S,N] using h

omit [Fintype V] in
theorem shadow_cut_count (E : Hypergraph V) (N R : Finset V) :
    (∑ x ∈ N, (shadowNeighbors E x ∩ R).card) =
      ∑ y ∈ R, (shadowNeighbors E y ∩ N).card := by
  classical
  calc
    _ = ∑ x ∈ N, ∑ y ∈ R, (if y ∈ shadowNeighbors E x then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp [Finset.filter_mem_eq_inter,Finset.inter_comm]
    _ = ∑ y ∈ R, ∑ x ∈ N, (if y ∈ shadowNeighbors E x then 1 else 0 : ℕ) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      have h : (∑ x ∈ N, (if y ∈ shadowNeighbors E x then 1 else 0 : ℕ)) =
          ∑ x ∈ N, (if x ∈ shadowNeighbors E y then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hh : y ∈ shadowNeighbors E x
        · simp [hh,(shadow_symmetric E x y).mp hh]
        · have hh' : x ∉ shadowNeighbors E y := fun h => hh ((shadow_symmetric E x y).mpr h)
          simp [hh,hh']
      rw [h,← Finset.sum_filter]
      simp [Finset.filter_mem_eq_inter,Finset.inter_comm]

/-- At a degree-eight center with narrow shadow neighbors, the cut from
its closed six-set to its exterior has at most four shadow pairs. -/
theorem degree_eight_cut_capacity (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (v : V) (hv : degree E v = 8)
    (hn : ∀ x ∈ shadowNeighbors E v, (shadowNeighbors E x).card ≤ 5) :
    (∑ x ∈ shadowNeighbors E v,
      (shadowNeighbors E x ∩ (Finset.univ \ closedNeighbors E v)).card) ≤ 4 := by
  classical
  let N := shadowNeighbors E v
  let R := Finset.univ \ closedNeighbors E v
  have hN : N.card = 5 := high_degree_shadow_five E hs.1 hs.2.1 v (by omega)
  have hvN : v ∉ N := not_mem_own_shadow E v
  have hvR : v ∉ R := by simp [R,closedNeighbors]
  have hterm (x : V) (hx : x ∈ N) :
      codegree E v x + (shadowNeighbors E x ∩ R).card ≤ 4 := by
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
      apply Finset.insert_subset
      · exact (shadow_symmetric E v x).mp hx
      · exact Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_not_mem hnv,Finset.card_union_of_disjoint hd] at hc
    have hcode := codegree_le_shadow_inter E hs.1 v x hx
    have hn' := hn x hx
    change codegree E v x ≤ A.card at hcode
    change codegree E v x+B.card ≤ 4
    omega
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib,codegree_sum_shadow E hs.1 v,hv] at hsum
  change 16 + (∑ x ∈ N, (shadowNeighbors E x ∩ R).card) ≤ _ at hsum
  simp [hN] at hsum
  change (∑ x ∈ N, (shadowNeighbors E x ∩ R).card) ≤ 4
  omega

/-- The exterior of a narrow degree-eight six-set cannot consist of
one through five vertices each having at least five shadow neighbors. -/
theorem small_degree_eight_cut_impossible (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn7 : 7 ≤ Fintype.card V)
    (hn11 : Fintype.card V ≤ 11) (v : V) (hv : degree E v = 8)
    (hn : ∀ x ∈ shadowNeighbors E v, (shadowNeighbors E x).card ≤ 5)
    (hext : ∀ y, y ∉ closedNeighbors E v → 5 ≤ (shadowNeighbors E y).card) : False := by
  classical
  let N := shadowNeighbors E v
  let R := Finset.univ \ closedNeighbors E v
  have hP : (closedNeighbors E v).card = 6 := by
    rw [closedNeighbors,Finset.card_insert_of_not_mem (not_mem_own_shadow E v),
      high_degree_shadow_five E hs.1 hs.2.1 v (by omega)]
  have hR : R.card = Fintype.card V-6 := by
    dsimp [R]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hP]
  have hterm (y : V) (hy : y ∈ R) :
      6-R.card ≤ (shadowNeighbors E y ∩ N).card := by
    have hyP := (Finset.mem_sdiff.mp hy).2
    have hyN : y ∉ N := fun h => hyP (Finset.mem_insert_of_mem h)
    have hsub : shadowNeighbors E y ⊆ R.erase y ∪ (shadowNeighbors E y ∩ N) := by
      intro z hz
      by_cases hzN : z ∈ N
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz,hzN⟩)
      · apply Finset.mem_union_left
        apply Finset.mem_erase.mpr
        refine ⟨fun h => not_mem_own_shadow E y (h ▸ hz),Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩⟩
        intro h
        rcases Finset.mem_insert.mp h with h | h
        · subst z
          exact hyN ((shadow_symmetric E y v).mp hz)
        · exact hzN h
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hy] at hcard
    have h5 := hext y hyP
    have hrpos := Finset.card_pos.mpr ⟨y,hy⟩
    omega
  have hsum : R.card*(6-R.card) ≤ ∑ y ∈ R, (shadowNeighbors E y ∩ N).card := by
    calc
      _ = ∑ _y ∈ R, (6-R.card) := by simp
      _ ≤ _ := Finset.sum_le_sum hterm
  have hcap := degree_eight_cut_capacity E hs v hv hn
  change (∑ x ∈ N, (shadowNeighbors E x ∩ R).card) ≤ 4 at hcap
  rw [shadow_cut_count] at hcap
  have hcases : R.card = 1 ∨ R.card = 2 ∨ R.card = 3 ∨ R.card = 4 ∨ R.card = 5 := by omega
  rcases hcases with hh|hh|hh|hh|hh <;> rw [hh] at hsum <;> norm_num at hsum <;> omega

/-- Even a weak wide vertex has two distinct low neighbors. This
removes the degree-six lower hypothesis from the wide-neighbor count. -/
theorem wide_three_low (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (v : V) (hw : 6 ≤ (shadowNeighbors E v).card) :
    3 ≤ (Finset.univ.filter (fun u => degree E u ≤ 7)).card := by
  classical
  by_cases h6 : 6 ≤ degree E v
  · exact wide_six_seven_three_low E hs v h6 hw
  let N := shadowNeighbors E v
  let A := N.filter (fun u => codegree E v u = 1)
  have hcount : N.card+ (N \ A).card ≤ 2*degree E v := by
    calc
      _ = ∑ u ∈ N, (1+(if u ∈ N \ A then 1 else 0):ℕ) := by
        rw [Finset.sum_add_distrib,← Finset.sum_filter]
        have he : N.filter (fun u => u ∈ N \ A) = N \ A :=
          Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr Finset.sdiff_subset)
        rw [he]
        simp
      _ ≤ ∑ u ∈ N, codegree E v u := by
        apply Finset.sum_le_sum
        intro u hu
        by_cases hc : codegree E v u = 1
        · have ha : u ∈ A := Finset.mem_filter.mpr ⟨hu,hc⟩
          simp [hc,ha]
        · have hpos := positive_codegree_of_shadow E v u hu
          split <;> omega
      _ = _ := codegree_sum_shadow E hs.1 v
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun u => codegree E v u = 1) N)
  change (N \ A).card+A.card = N.card at hsum
  have hA2 : 2 ≤ A.card := by
    change 6 ≤ N.card at hw
    omega
  have hsub : insert v A ⊆ Finset.univ.filter (fun u => degree E u ≤ 7) := by
    intro u hu
    rcases Finset.mem_insert.mp hu with h | h
    · subst u
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    · obtain ⟨huN,hu1⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        codegree_one_neighbor_low E hs.1 hs.2.1 v u huN hu1⟩
  have hvA : v ∉ A := fun h => not_mem_own_shadow E v (Finset.mem_filter.mp h).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_not_mem hvA] at hc
  omega

/-- In a no-nine, no-ten system, the first three degree-defect units
above the degree-eight baseline are impossible if at most two vertices
have degree below eight. -/
theorem small_max_eight_few_low_defect (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn7 : 7 ≤ Fintype.card V)
    (hn11 : Fintype.card V ≤ 11) (hmax : ∀ v : V, degree E v ≤ 8)
    (hL : (Finset.univ.filter (fun v => degree E v ≤ 7)).card ≤ 2) :
    2*Fintype.card V+4 ≤ totalDefect E := by
  classical
  by_contra hD
  let L := Finset.univ.filter (fun v => degree E v ≤ 7)
  let K := Finset.univ.filter (fun v => degree E v ≤ 6)
  have hKsub : K ⊆ L := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := (Finset.mem_filter.mp hx).2; omega⟩
  have hKle := Finset.card_le_card hKsub
  have hbudget := residual_degree_budget_five E (Finset.univ : Finset V)
    (fun v _ => by have := hmax v; omega)
  have h8all : (Finset.univ.filter (fun v : V => degree E v ≤ 8)) = Finset.univ := by
    ext x; simp [hmax x]
  rw [h8all,Finset.card_univ] at hbudget
  change Fintype.card V+Fintype.card V+L.card+K.card+_ ≤ totalDefect E at hbudget
  have hK : K.card ≤ 1 := by omega
  have hmin (v : V) : 5 ≤ degree E v := by
    have hsum : (∑ x ∈ (Finset.univ : Finset V).erase v, (10-degree E x)) +
        (10-degree E v) = totalDefect E := by
      unfold totalDefect
      rw [Finset.sum_erase_add _ _ (Finset.mem_univ v)]
    have hlow : 2*(Fintype.card V-1) ≤ ∑ x ∈ (Finset.univ : Finset V).erase v, (10-degree E x) := by
      calc
        _ = ∑ _x ∈ (Finset.univ : Finset V).erase v, (2:ℕ) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ v),Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun x _ => by have := hmax x; omega)
    omega
  have hnarrow (v : V) : (shadowNeighbors E v).card ≤ 5 := by
    by_contra hh
    have := wide_three_low E hs v (by omega)
    omega
  have hshadow5 (v : V) (hv : 7 ≤ degree E v) : 5 ≤ (shadowNeighbors E v).card := by
    by_contra hh
    have hp := shadow_pair_bound E hs.1 v
    have hc := Nat.choose_le_choose 2 (show (shadowNeighbors E v).card ≤ 4 by omega)
    have h42 : Nat.choose 4 2 = 6 := by decide
    rw [h42] at hc
    omega
  have hhigh : ∃ v : V, degree E v = 8 := by
    by_contra hh
    have heq : L = Finset.univ := by
      ext v
      simp only [L,Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      have := hmax v
      have hne : degree E v ≠ 8 := fun h => hh ⟨v,h⟩
      omega
    change L.card ≤ 2 at hL
    rw [heq,Finset.card_univ] at hL
    omega
  by_cases hK0 : K.card = 0
  · obtain ⟨v,hv⟩ := hhigh
    apply small_degree_eight_cut_impossible E hs hn7 hn11 v hv (fun x _ => hnarrow x)
    intro y _
    apply hshadow5
    by_contra hh
    have hyK : y ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    have := Finset.card_pos.mpr ⟨y,hyK⟩
    omega
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (show K.card = 1 by omega)
    have haK : a ∈ K := by simp [ha]
    have haN : 4 ≤ (shadowNeighbors E a).card := by
      by_contra hh
      have hp := shadow_pair_bound E hs.1 a
      have hc := Nat.choose_le_choose 2 (show (shadowNeighbors E a).card ≤ 3 by omega)
      have h32 : Nat.choose 3 2 = 3 := by decide
      rw [h32] at hc
      have := hmin a
      omega
    have hex : ∃ v ∈ shadowNeighbors E a, degree E v = 8 := by
      by_contra hh
      have hsub : shadowNeighbors E a ⊆ L := by
        intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          have := hmax v
          have hne : degree E v ≠ 8 := fun h => hh ⟨v,hv,h⟩
          omega⟩
      have hc := Finset.card_le_card hsub
      change L.card ≤ 2 at hL
      omega
    obtain ⟨v,hvA,hv⟩ := hex
    have haP : a ∈ closedNeighbors E v := Finset.mem_insert_of_mem ((shadow_symmetric E a v).mp hvA)
    apply small_degree_eight_cut_impossible E hs hn7 hn11 v hv (fun x _ => hnarrow x)
    intro y hy
    apply hshadow5
    by_contra hh
    have hyK : y ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩
    rw [ha] at hyK
    exact hy ((Finset.mem_singleton.mp hyK).symm ▸ haP)

/-- If no degree exceeds eight, fewer than three excess defect units
above the degree-eight baseline cannot occur at orders seven to eleven. -/
theorem small_max_eight_defect (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn7 : 7 ≤ Fintype.card V)
    (hn11 : Fintype.card V ≤ 11) (hmax : ∀ v : V, degree E v ≤ 8) :
    2*Fintype.card V+3 ≤ totalDefect E := by
  classical
  by_contra hD
  have hbudget := residual_degree_budget_five E (Finset.univ : Finset V)
    (fun v _ => by have := hmax v; omega)
  have h8all : (Finset.univ.filter (fun v : V => degree E v ≤ 8)) = Finset.univ := by
    ext x; simp [hmax x]
  rw [h8all,Finset.card_univ] at hbudget
  have hL : (Finset.univ.filter (fun v => degree E v ≤ 7)).card ≤ 2 := by omega
  have := small_max_eight_few_low_defect E hs hn7 hn11 hmax hL
  omega

/-- The minimum-six, maximum-nine band at orders fourteen and fifteen
cannot have small defect: one regular block costs ten, and a second
block forces the remaining two or three vertices to be low. -/
theorem fourteen_fifteen_min_six_defect (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn14 : 14 ≤ Fintype.card V)
    (hn15 : Fintype.card V ≤ 15) (hmin : ∀ v : V, 6 ≤ degree E v)
    (hmax : ∀ v : V, degree E v ≤ 9) :
    26 ≤ totalDefect E := by
  classical
  have hdef (S : Finset V) (b : ℕ) (h : ∀ v ∈ S, b ≤ 10-degree E v) :
      b*S.card ≤ ∑ v ∈ S, (10-degree E v) := by
    calc
      _ = ∑ _v ∈ S, b := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum h
  by_cases hnine : ∃ v : V, degree E v = 9
  · obtain ⟨v,hv⟩ := hnine
    obtain ⟨C,P,_,h⟩ := degree_nine_regular_block_min_six E hs hmin hmax v hv
    let A := C ∪ P
    have hA : A.card = 6 := h.block_card_six E C P
    have hAd : 10 ≤ ∑ x ∈ A, (10-degree E x) := (h.defect_bounds E C P).1
    by_cases hsecond : ∃ w : V, w ∉ A ∧ degree E w = 9
    · obtain ⟨w,hwA,hw⟩ := hsecond
      obtain ⟨D,Q,hwD,h'⟩ := degree_nine_regular_block_min_six E hs hmin hmax w hw
      let B := D ∪ Q
      have hB : B.card = 6 := h'.block_card_six E D Q
      have hBd : 10 ≤ ∑ x ∈ B, (10-degree E x) := (h'.defect_bounds E D Q).1
      have hd : Disjoint A B := by
        rcases h.disjoint_or_eq E C P D Q h' with hh | hh
        · exact hh
        · change A = B at hh
          exact False.elim (hwA (hh.symm ▸ (Finset.mem_union_left Q hwD : w ∈ B)))
      let R := Finset.univ \ (A ∪ B)
      have hAB : (A ∪ B).card = 12 := by rw [Finset.card_union_of_disjoint hd,hA,hB]
      have hR : R.card = Fintype.card V-12 := by
        dsimp [R]
        rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hAB]
      have hRlow : ∀ x ∈ R, degree E x ≤ 7 := by
        intro x hx
        by_contra hx8
        have hge : 8 ≤ degree E x := by omega
        have hxAB := (Finset.mem_sdiff.mp hx).2
        have hsub : shadowNeighbors E x ⊆ R.erase x := by
          intro y hy
          refine Finset.mem_erase.mpr ⟨fun hh => not_mem_own_shadow E x (hh ▸ hy),?_⟩
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
          intro hyAB
          rcases Finset.mem_union.mp hyAB with hyA | hyB
          · exact h.outside_high_not_adjacent E hs.1 hs.2.1 C P x
              (fun hh => hxAB (Finset.mem_union_left _ hh)) hge y hyA hy
          · exact h'.outside_high_not_adjacent E hs.1 hs.2.1 D Q x
              (fun hh => hxAB (Finset.mem_union_right _ hh)) hge y hyB hy
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hx,high_degree_shadow_five E hs.1 hs.2.1 x hge] at hc
        omega
      have hRd := hdef R 3 (fun x hx => by have := hRlow x hx; omega)
      have hsum : (∑ x ∈ R, (10-degree E x)) +
          (∑ x ∈ A, (10-degree E x)) + (∑ x ∈ B, (10-degree E x)) = totalDefect E := by
        rw [add_assoc,← Finset.sum_union hd,← Finset.sum_union
          (Finset.disjoint_sdiff : Disjoint (A ∪ B) (Finset.univ \ (A ∪ B))).symm,
          Finset.sdiff_union_of_subset (Finset.subset_univ _)]
        rfl
      omega
    · let R := Finset.univ \ A
      have hR : R.card = Fintype.card V-6 := by
        dsimp [R]
        rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hA]
      have hRd := hdef R 2 (fun x hx => by
        have hne : degree E x ≠ 9 := fun hh => hsecond ⟨x,(Finset.mem_sdiff.mp hx).2,hh⟩
        have := hmax x
        omega)
      have hsum : (∑ x ∈ R, (10-degree E x)) + (∑ x ∈ A, (10-degree E x)) = totalDefect E := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff : Disjoint A (Finset.univ \ A)).symm,
          Finset.sdiff_union_of_subset (Finset.subset_univ _)]
        rfl
      omega
  · have h := hdef Finset.univ 2 (fun x _ => by
      have hne : degree E x ≠ 9 := fun hh => hnine ⟨x,hh⟩
      have := hmax x
      omega)
    rw [Finset.card_univ] at h
    change 2*Fintype.card V ≤ totalDefect E at h
    omega

end CampaignII.Berge

#print axioms CampaignII.Berge.exterior_high_avoids_ten_closed
#print axioms CampaignII.Berge.small_crossing_ten_other_low
#print axioms CampaignII.Berge.small_crossing_ten_defect
#print axioms CampaignII.Berge.small_isolated_ten_edges
#print axioms CampaignII.Berge.weak_wide_nine_neighbor_bound
#print axioms CampaignII.Berge.wide_six_seven_three_low
#print axioms CampaignII.Berge.few_low_no_ten_defect
#print axioms CampaignII.Berge.no_ten_small_defect_lower
#print axioms CampaignII.Berge.small_order_dense_alternative
#print axioms CampaignII.Berge.nine_four_neighbor_narrow_of_six
#print axioms CampaignII.Berge.degree_nine_locked_core_min_six
#print axioms CampaignII.Berge.locked_core_regular_min_six
#print axioms CampaignII.Berge.degree_nine_regular_block_min_six
#print axioms CampaignII.Berge.regular_block_small_outside_low
#print axioms CampaignII.Berge.no_ten_small_defect_strict
#print axioms CampaignII.Berge.small_order_dense_strict_alternative
#print axioms CampaignII.Berge.small_order_edge_constraints
#print axioms CampaignII.Berge.ten_crossing_incident_card
#print axioms CampaignII.Berge.crossing_ten_edge_bound
#print axioms CampaignII.Berge.codegree_le_shadow_inter
#print axioms CampaignII.Berge.shadow_cut_count
#print axioms CampaignII.Berge.degree_eight_cut_capacity
#print axioms CampaignII.Berge.small_degree_eight_cut_impossible
#print axioms CampaignII.Berge.wide_three_low
#print axioms CampaignII.Berge.small_max_eight_few_low_defect
#print axioms CampaignII.Berge.small_max_eight_defect
#print axioms CampaignII.Berge.fourteen_fifteen_min_six_defect
