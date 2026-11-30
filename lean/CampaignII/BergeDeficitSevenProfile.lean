import CampaignII.BergeEightBlocks
import CampaignII.BergeDeficientDegree

/-! The exact degree and rank profile of every realized deficit-seven
system, derived from the literal regular-block lemmas. -/
namespace CampaignII.Berge.Padding
open Finset CampaignII.Berge
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

private theorem split_defect (E : Hypergraph V) (A B : Finset V)
    (h : B ⊆ A) :
    (∑ v ∈ A \ B, (10-degree E v)) + (∑ v ∈ B, (10-degree E v)) =
      ∑ v ∈ A, (10-degree E v) := by
  have hd : Disjoint (A \ B) B :=
    Finset.disjoint_left.mpr fun _ hv hb => (Finset.mem_sdiff.mp hv).2 hb
  rw [← Finset.sum_union hd,Finset.sdiff_union_of_subset h]

/-- All positive defect is carried by an isolated twelve-vertex residual. -/
theorem deficit_seven_residual_twelve (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (q : ℕ) (hn : Fintype.card V = 6*q) (hD : totalDefect E = 21) :
    let Z := Finset.univ \ highVertices E
    Z.card = 12 ∧ IsolatedSet E Z ∧
      (∀ v ∈ Z, degree E v ≤ 9) ∧ (∑ v ∈ Z, (10-degree E v)) = 21 := by
  classical
  let H := highVertices E
  let Z := Finset.univ \ H
  have hi : IsolatedSet E Z := residual_isolated_24 E hs q hn (by omega)
  obtain ⟨r,hr⟩ := high_card_multiple_six_24 E hs q hn (by omega)
  change H.card = 6*r at hr
  have hzsum : Z.card + H.card = 6*q := by
    simpa [Z,hn] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
  have hnine (v : V) (hv : v ∈ Z) : degree E v ≤ 9 := by
    have hle := degree_le_ten E hs.1 hs.2.1 v
    have hne : degree E v ≠ 10 := fun heq => (Finset.mem_sdiff.mp hv).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩)
    omega
  have hHsum : (∑ v ∈ H, (10-degree E v)) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    simp [(Finset.mem_filter.mp hv).2]
  have hsum : (∑ v ∈ Z, (10-degree E v)) = 21 := by
    have hh := split_defect E Finset.univ H (Finset.subset_univ _)
    change (∑ v ∈ Z, (10-degree E v)) + (∑ v ∈ H, (10-degree E v)) =
      totalDefect E at hh
    omega
  have hz0 : Z.card ≠ 0 := by
    intro hh
    rw [Finset.card_eq_zero.mp hh] at hsum
    simp at hsum
  have hz6 : Z.card ≠ 6 := by
    intro hh
    have hc := isolated_six_complete E hs Z (by omega) hi
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
    have h10 := isolated_complete_degree_ten E hs.1 hs.2.1 Z hh hc v hv
    have h9 := hnine v hv
    omega
  let W := Z.filter (fun v => degree E v ≤ 8)
  let L := Z.filter (fun v => degree E v ≤ 7)
  let Y := Z.filter (fun v => degree E v = 9)
  have hYeq : Y = Z \ W := by
    ext v
    by_cases hv : v ∈ Z
    · have hh := hnine v hv
      simp only [Y,W,Finset.mem_filter,Finset.mem_sdiff,hv,true_and]
      omega
    · simp [Y,W,hv]
  have hysum : Y.card + W.card = Z.card := by
    rw [hYeq]
    exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hLW : L ⊆ W := by
    intro v hv
    obtain ⟨hvZ,hv7⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvZ,by omega⟩
  have hLWcard := Finset.card_le_card hLW
  have hbudget := residual_degree_budget_five E Z hnine
  change Z.card+W.card+L.card+_+_ ≤ totalDefect E at hbudget
  have hy : Y.card ≤ 4*L.card := residual_nine_le_four_low E hs Z hi
  change Z.card = 12 ∧ IsolatedSet E Z ∧
    (∀ v ∈ Z, degree E v ≤ 9) ∧ (∑ v ∈ Z, (10-degree E v)) = 21
  exact ⟨by omega,hi,hnine,hsum⟩

/-- Two disjoint regular six-blocks exhaust the deficit-seven residual. -/
theorem deficit_seven_two_regular_blocks (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (q : ℕ) (hn : Fintype.card V = 6*q) (hD : totalDefect E = 21) :
    ∃ C P D Q : Finset V, RegularNineBlock E C P ∧ RegularNineBlock E D Q ∧
      Disjoint (C ∪ P) (D ∪ Q) ∧
      (C ∪ P) ∪ (D ∪ Q) = Finset.univ \ highVertices E := by
  classical
  let Z := Finset.univ \ highVertices E
  obtain ⟨hz,hi,hZ,hsum⟩ := deficit_seven_residual_twelve E hs q hn hD
  change Z.card = 12 at hz
  change IsolatedSet E Z at hi
  change ∀ v ∈ Z, degree E v ≤ 9 at hZ
  change (∑ v ∈ Z, (10-degree E v)) = 21 at hsum
  have hnine : ∃ v ∈ Z, degree E v = 9 := by
    by_contra hh
    have hlow : ∀ v ∈ Z, degree E v ≤ 8 := by
      intro v hv
      have hn := hZ v hv
      by_contra h
      exact hh ⟨v,hv,by omega⟩
    have hle : 2*Z.card ≤ ∑ v ∈ Z, (10-degree E v) := by
      calc
        _ = ∑ _v ∈ Z, (2:ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun v hv => by have := hlow v hv; omega)
    omega
  obtain ⟨v,hv,hv9⟩ := hnine
  obtain ⟨C,P,_,hsub,hblock⟩ :=
    degree_nine_regular_block E hs Z hz (by omega) hi hZ v hv hv9
  let R := C ∪ P
  have hR : R.card = 6 := hblock.block_card_six E C P
  have hU : (Z \ R).card = 6 := by
    have hh := Finset.card_sdiff_add_card_eq_card hsub
    change (Z \ R).card + R.card = Z.card at hh
    omega
  have hRsum := (hblock.defect_bounds E C P).1
  change 10 ≤ ∑ v ∈ R, (10-degree E v) at hRsum
  have hsplit := (split_defect E Z R hsub).trans hsum
  have hnine2 : ∃ u ∈ Z \ R, degree E u = 9 := by
    by_contra hh
    have hlow (u : V) (hu : u ∈ Z \ R) : degree E u ≤ 8 := by
      have hn := hZ u (Finset.mem_sdiff.mp hu).1
      by_contra h
      exact hh ⟨u,hu,by omega⟩
    have hle : 2*(Z \ R).card ≤ ∑ u ∈ Z \ R, (10-degree E u) := by
      calc
        _ = ∑ _u ∈ Z \ R, (2:ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun u hu => by have := hlow u hu; omega)
    omega
  obtain ⟨u,hu,hu9⟩ := hnine2
  obtain ⟨D,Q,huD,hsub',hblock'⟩ :=
    degree_nine_regular_block E hs Z hz (by omega) hi hZ u (Finset.mem_sdiff.mp hu).1 hu9
  have hd : Disjoint (C ∪ P) (D ∪ Q) := by
    rcases hblock.disjoint_or_eq E C P D Q hblock' with hh | hh
    · exact hh
    · exfalso
      apply (Finset.mem_sdiff.mp hu).2
      change u ∈ C ∪ P
      rw [hh]
      exact Finset.mem_union_left Q huD
  have hcard : ((C ∪ P) ∪ (D ∪ Q)).card = 12 := by
    rw [Finset.card_union_of_disjoint hd,hblock.block_card_six E C P,
      hblock'.block_card_six E D Q]
  change ∃ C P D Q : Finset V, RegularNineBlock E C P ∧ RegularNineBlock E D Q ∧
    Disjoint (C ∪ P) (D ∪ Q) ∧ (C ∪ P) ∪ (D ∪ Q) = Z
  exact ⟨C,P,D,Q,hblock,hblock',hd,
    Finset.eq_of_subset_of_card_le (Finset.union_subset hsub hsub') (by omega)⟩

/-- A five-witness requires five distinct actual shadow neighbors. -/
theorem fullRankAt_shadow_ge_five (E : Hypergraph V) (v : V)
    (h : FullRankAt E v) : 5 ≤ (shadowNeighbors E v).card := by
  obtain ⟨w,hw⟩ := h
  have hc := Finset.card_le_card_of_injOn w.leaf
    (s := (Finset.univ : Finset (Fin 5))) (t := shadowNeighbors E v)
    (fun i _ => (mem_shadowNeighbors E v (w.leaf i)).mpr
      ⟨w.edge i,(hw.2.2 i).2.1,(hw.2.2 i).2.2.1,(hw.2.2 i).2.2.2,(hw.2.2 i).1⟩)
    (fun i _ j _ h => hw.1 h)
  simpa using hc

/-- A regular port is deficient exactly when its degree is six, and
is wide exactly when its degree is seven. -/
theorem regular_port_rank_and_width (E : Hypergraph V) (hu : ThreeUniform E)
    (C : Finset V) (hC : C.card = 4) (v : V) (h : RegularCorePort E C v) :
    (¬ FullRankAt E v ↔ degree E v = 6) ∧
      (6 ≤ (shadowNeighbors E v).card ↔ degree E v = 7) := by
  rcases h with ⟨h6,hN,_⟩ | ⟨h7,p,hp,hd,hN,_⟩
  · have hcard : (shadowNeighbors E v).card = 4 := by rw [hN,hC]
    have hdef : ¬ FullRankAt E v := fun h =>
      by have := fullRankAt_shadow_ge_five E v h; omega
    simp [h6,hcard,hdef]
  · have hcard : (shadowNeighbors E v).card = 6 := by
      rw [hN,Finset.card_union_of_disjoint hd,hC,hp]
    have hfull := fullRankAt_of_degree_ge_seven E hu v (by omega)
    simp [h7,hcard,hfull]

/-- Exact global degree counts, exact deficiency, and exact wide count.
The remaining vertices (if any) have degree ten. -/
theorem deficit_seven_exact_profile (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (q : ℕ) (hn : Fintype.card V = 6*q) (hD : totalDefect E = 21) :
    (∀ v : V, degree E v = 6 ∨ degree E v = 7 ∨ degree E v = 9 ∨ degree E v = 10) ∧
    (Finset.univ.filter (fun v => degree E v = 6)).card = 1 ∧
    (Finset.univ.filter (fun v => degree E v = 7)).card = 3 ∧
    (Finset.univ.filter (fun v => degree E v = 9)).card = 8 ∧
    deficientCount E = 1 ∧
    (Finset.univ.filter (fun v => 6 ≤ (shadowNeighbors E v).card)).card = 3 := by
  classical
  obtain ⟨C,P,D,Q,h,h',hdis,hZ⟩ := deficit_seven_two_regular_blocks E hs q hn hD
  let Z := Finset.univ \ highVertices E
  let X := C ∪ D
  let T := P ∪ Q
  have hXZ : X ∪ T = Z := by
    change _ = Z at hZ
    rw [← hZ]
    ext v
    simp only [X,T,Finset.mem_union]
    tauto
  have hCD : Disjoint C D := Finset.disjoint_left.mpr fun v hv hv' =>
    (Finset.disjoint_left.mp hdis) (Finset.mem_union_left _ hv) (Finset.mem_union_left _ hv')
  have hPQ : Disjoint P Q := Finset.disjoint_left.mpr fun v hv hv' =>
    (Finset.disjoint_left.mp hdis) (Finset.mem_union_right _ hv) (Finset.mem_union_right _ hv')
  have hXT : Disjoint X T := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    rcases Finset.mem_union.mp hv with hc | hd <;>
      rcases Finset.mem_union.mp hv' with hp | hq
    · exact (Finset.disjoint_left.mp h.disjoint) hc hp
    · exact (Finset.disjoint_left.mp hdis) (Finset.mem_union_left _ hc) (Finset.mem_union_right _ hq)
    · exact (Finset.disjoint_left.mp hdis) (Finset.mem_union_right _ hp) (Finset.mem_union_left _ hd)
    · exact (Finset.disjoint_left.mp h'.disjoint) hd hq
  have hXcard : X.card = 8 := by
    dsimp [X]
    rw [Finset.card_union_of_disjoint hCD,h.core_card,h'.core_card]
  have hTcard : T.card = 4 := by
    dsimp [T]
    rw [Finset.card_union_of_disjoint hPQ,h.ports_card,h'.ports_card]
  have hX9 (v : V) (hv : v ∈ X) : degree E v = 9 := by
    rcases Finset.mem_union.mp hv with hc | hd
    · exact h.core_nine v hc
    · exact h'.core_nine v hd
  have hTcases (v : V) (hv : v ∈ T) : degree E v = 6 ∨ degree E v = 7 := by
    rcases Finset.mem_union.mp hv with hp | hq
    · exact (h.regular_port v hp).degree_cases E C v
    · exact (h'.regular_port v hq).degree_cases E D v
  have hTrank (v : V) (hv : v ∈ T) :
      (¬ FullRankAt E v ↔ degree E v = 6) ∧
        (6 ≤ (shadowNeighbors E v).card ↔ degree E v = 7) := by
    rcases Finset.mem_union.mp hv with hp | hq
    · exact regular_port_rank_and_width E hs.1 C h.core_card v (h.regular_port v hp)
    · exact regular_port_rank_and_width E hs.1 D h'.core_card v (h'.regular_port v hq)
  have hsum := (deficit_seven_residual_twelve E hs q hn hD).2.2.2
  change (∑ v ∈ Z, (10-degree E v)) = 21 at hsum
  have hXsum : (∑ v ∈ X, (10-degree E v)) = 8 := by
    calc
      _ = ∑ _v ∈ X, (1:ℕ) := Finset.sum_congr rfl (fun v hv => by rw [hX9 v hv])
      _ = _ := by simp [hXcard]
  rw [← hXZ,Finset.sum_union hXT,hXsum] at hsum
  let A := T.filter (fun v => degree E v = 6)
  let B := T \ A
  have hA6 (v : V) (hv : v ∈ A) : degree E v = 6 := (Finset.mem_filter.mp hv).2
  have hB7 (v : V) (hv : v ∈ B) : degree E v = 7 := by
    obtain ⟨hvT,hvA⟩ := Finset.mem_sdiff.mp hv
    exact (hTcases v hvT).resolve_left (fun hh => hvA (Finset.mem_filter.mpr ⟨hvT,hh⟩))
  have hAsum : (∑ v ∈ A, (10-degree E v)) = 4*A.card := by
    calc
      _ = ∑ _v ∈ A, (4:ℕ) := Finset.sum_congr rfl (fun v hv => by rw [hA6 v hv])
      _ = _ := by simp [Nat.mul_comm]
  have hBsum : (∑ v ∈ B, (10-degree E v)) = 3*B.card := by
    calc
      _ = ∑ _v ∈ B, (3:ℕ) := Finset.sum_congr rfl (fun v hv => by rw [hB7 v hv])
      _ = _ := by simp [Nat.mul_comm]
  have hAsub : A ⊆ T := Finset.filter_subset _ _
  have hABcard : B.card + A.card = 4 := by
    rw [← hTcard]
    exact Finset.card_sdiff_add_card_eq_card hAsub
  have hABsum := split_defect E T A hAsub
  change (∑ v ∈ B, (10-degree E v)) + (∑ v ∈ A, (10-degree E v)) =
    ∑ v ∈ T, (10-degree E v) at hABsum
  rw [hAsum,hBsum] at hABsum
  have hAcard : A.card = 1 := by omega
  have hBcard : B.card = 3 := by omega
  have houtside (v : V) (hv : v ∉ Z) : degree E v = 10 := by
    by_contra hn
    exact hv (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hh =>
      hn (Finset.mem_filter.mp hh).2⟩)
  have hZcases (v : V) : v ∈ X ∨ v ∈ T ∨ degree E v = 10 := by
    by_cases hv : v ∈ Z
    · rw [← hXZ] at hv
      rcases Finset.mem_union.mp hv with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (houtside v hv))
  have hprofile (v : V) : degree E v = 6 ∨ degree E v = 7 ∨ degree E v = 9 ∨ degree E v = 10 := by
    rcases hZcases v with hv | hv | hv
    · exact Or.inr (Or.inr (Or.inl (hX9 v hv)))
    · rcases hTcases v hv with hh | hh
      · exact Or.inl hh
      · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr (Or.inr hv))
  have hAeq : Finset.univ.filter (fun v => degree E v = 6) = A := by
    ext v
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hv
      refine ⟨?_,hv⟩
      rcases hZcases v with hh | hh | hh
      · have := hX9 v hh; omega
      · exact hh
      · omega
    · exact fun h => h.2
  have hBeq : Finset.univ.filter (fun v => degree E v = 7) = B := by
    ext v
    simp only [B,A,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff]
    constructor
    · intro hv
      refine ⟨?_,fun hh => by omega⟩
      rcases hZcases v with hh | hh | hh
      · have := hX9 v hh; omega
      · exact hh
      · omega
    · intro hh
      rcases hTcases v hh.1 with h6 | h7
      · exact False.elim (hh.2 ⟨hh.1,h6⟩)
      · exact h7
  have hXeq : Finset.univ.filter (fun v => degree E v = 9) = X := by
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hv
      rcases hZcases v with hh | hh | hh
      · exact hh
      · rcases hTcases v hh with h6 | h7 <;> omega
      · omega
    · exact hX9 v
  have hDeq : deficientVertices E = A := by
    rw [← hAeq]
    ext v
    simp only [mem_deficientVertices,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases hZcases v with hv | hv | hv
    · have h9 := hX9 v hv
      have hfull := fullRankAt_of_degree_ge_seven E hs.1 v (by omega)
      simp [h9,hfull]
    · exact (hTrank v hv).1
    · have hfull := fullRankAt_of_degree_ge_seven E hs.1 v (by omega)
      simp [hv,hfull]
  have hWideeq : Finset.univ.filter (fun v => 6 ≤ (shadowNeighbors E v).card) = B := by
    rw [← hBeq]
    ext v
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rcases hZcases v with hv | hv | hv
    · have h9 := hX9 v hv
      rw [h9,high_degree_shadow_five E hs.1 hs.2.1 v (by omega)]
      decide
    · exact (hTrank v hv).2
    · rw [hv,high_degree_shadow_five E hs.1 hs.2.1 v (by omega)]
      decide
  refine ⟨hprofile,?_,?_,?_,?_,?_⟩
  · rw [hAeq,hAcard]
  · rw [hBeq,hBcard]
  · rw [hXeq,hXcard]
  · rw [deficientCount,hDeq,hAcard]
  · rw [hWideeq,hBcard]

/-- The edge-deficit formulation: the unique degree-six vertex is the
only deficient vertex, and three vertices have wide links. -/
theorem edge_deficit_seven_unique_deficient (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (q : ℕ) (hn : Fintype.card V = 6*q)
    (hE : E.card + 7 = 20*q) : deficientCount E = 1 := by
  have hsum := totalDefect_add_edges E hs.1 hs.2.1
  rw [hn] at hsum
  exact (deficit_seven_exact_profile E hs q hn (by omega)).2.2.2.2.1

end CampaignII.Berge.Padding
#print axioms CampaignII.Berge.Padding.deficit_seven_exact_profile
#print axioms CampaignII.Berge.Padding.edge_deficit_seven_unique_deficient
#print axioms CampaignII.Berge.Padding.deficit_seven_residual_twelve
#print axioms CampaignII.Berge.Padding.deficit_seven_two_regular_blocks
#print axioms CampaignII.Berge.Padding.fullRankAt_shadow_ge_five
#print axioms CampaignII.Berge.Padding.regular_port_rank_and_width
