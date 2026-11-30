import CampaignII.BergeEightFinish

/-! Global regular-block obstructions for defect twenty-four. -/
namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem RegularNineBlock.block_card_six (E : Hypergraph V) (C P : Finset V)
    (h : RegularNineBlock E C P) : (C ∪ P).card = 6 := by
  rw [Finset.card_union_of_disjoint h.disjoint,h.core_card,h.ports_card]

theorem RegularNineBlock.port_low (E : Hypergraph V) (C P : Finset V)
    (h : RegularNineBlock E C P) (v : V) (hv : v ∈ P) :
    degree E v ≤ 7 := by
  rcases (h.regular_port v hv).degree_cases E C v with hh | hh <;> omega

/-- Any intersection of two regular blocks forces equality of their
six-vertex closed neighborhoods. -/
theorem RegularNineBlock.disjoint_or_eq (E : Hypergraph V) (C P D Q : Finset V)
    (h : RegularNineBlock E C P) (h' : RegularNineBlock E D Q) :
    Disjoint (C ∪ P) (D ∪ Q) ∨ C ∪ P = D ∪ Q := by
  classical
  by_cases heq : C ∪ P = D ∪ Q
  · exact Or.inr heq
  left
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  rcases Finset.mem_union.mp hv with hc | hp
  · rcases Finset.mem_union.mp hv' with hd | hq
    · exact heq ((h.core_closed v hc).symm.trans (h'.core_closed v hd))
    · have h9 := h.core_nine v hc
      have h7 := h'.port_low E D Q v hq
      omega
  · rcases Finset.mem_union.mp hv' with hd | hq
    · have h7 := h.port_low E C P v hp
      have h9 := h'.core_nine v hd
      omega
    · have hcore : C = D :=
        ((h.regular_port v hp).core_characterized E C h.core_card v).trans
          ((h'.regular_port v hq).core_characterized E D h'.core_card v).symm
      obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < C.card by rw [h.core_card]; decide)
      exact heq ((h.core_closed x hx).symm.trans (h'.core_closed x (hcore ▸ hx)))

theorem RegularNineBlock.defect_bounds (E : Hypergraph V) (C P : Finset V)
    (h : RegularNineBlock E C P) :
    10 ≤ ∑ v ∈ C ∪ P, (10-degree E v) ∧
      (∑ v ∈ C ∪ P, (10-degree E v)) ≤ 11 := by
  classical
  obtain ⟨a,ha,ha7⟩ := h.some_wide
  have hc : (P.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha,h.ports_card]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hc
  have hbm : b ∈ P.erase a := by rw [hb]; simp
  have hbP := (Finset.mem_erase.mp hbm).2
  have hab := (Finset.mem_erase.mp hbm).1
  have hP : P = {a,b} := by rw [← Finset.insert_erase ha,hb]
  have hC : (∑ v ∈ C, (10-degree E v)) = 4 := by
    calc
      _ = ∑ _v ∈ C, (1:ℕ) := Finset.sum_congr rfl (fun v hv => by rw [h.core_nine v hv])
      _ = 4 := by simp [h.core_card]
  rw [Finset.sum_union h.disjoint,hC,hP,Finset.sum_insert (by simp [Ne.symm hab]),
    Finset.sum_singleton,ha7]
  rcases (h.regular_port b hbP).degree_cases E C b with hb6 | hb7 <;> omega

/-- A second disjoint regular block would exhaust the twelve-vertex
residual with defect at most twenty-two, not twenty-four. -/
theorem regular_block_no_outside_nine (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (Z : Finset V) (hz : Z.card = 12)
    (hD : totalDefect E = 24) (hi : IsolatedSet E Z)
    (hZ : ∀ x ∈ Z, degree E x ≤ 9)
    (hsum : (∑ v ∈ Z, (10-degree E v)) = 24)
    (C P : Finset V) (h : RegularNineBlock E C P)
    (hsub : C ∪ P ⊆ Z) :
    ∀ x ∈ Z \ (C ∪ P), degree E x ≤ 8 := by
  classical
  intro x hx
  have hxZ := (Finset.mem_sdiff.mp hx).1
  have hle := hZ x hxZ
  by_cases h9 : degree E x = 9
  · obtain ⟨D,Q,hxD,hsub',h'⟩ :=
      degree_nine_regular_block E hs Z hz (by omega) hi hZ x hxZ h9
    have hd : Disjoint (C ∪ P) (D ∪ Q) := by
      rcases h.disjoint_or_eq E C P D Q h' with hh | hh
      · exact hh
      · exact False.elim ((Finset.mem_sdiff.mp hx).2
          (hh.symm ▸ Finset.mem_union_left Q hxD))
    have hcard : ((C ∪ P) ∪ (D ∪ Q)).card = 12 := by
      rw [Finset.card_union_of_disjoint hd,h.block_card_six E C P,h'.block_card_six E D Q]
    have heq : (C ∪ P) ∪ (D ∪ Q) = Z :=
      Finset.eq_of_subset_of_card_le (Finset.union_subset hsub hsub') (by omega)
    have hsum1 := (h.defect_bounds E C P).2
    have hsum2 := (h'.defect_bounds E D Q).2
    rw [← heq,Finset.sum_union hd] at hsum
    omega
  · omega

/-- High vertices cannot see a regular block from outside. Core vertices
have locked neighborhoods, and port exterior codegrees are one. -/
theorem RegularNineBlock.outside_high_not_adjacent (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬ HasBergeSixStar E)
    (C P : Finset V) (h : RegularNineBlock E C P)
    (x : V) (hx : x ∉ C ∪ P) (h8 : 8 ≤ degree E x)
    (y : V) (hy : y ∈ C ∪ P) :
    y ∉ shadowNeighbors E x := by
  intro hyN
  have hxN := (shadow_symmetric E x y).mp hyN
  rcases Finset.mem_union.mp hy with hyC | hyP
  · exact hx ((h.core_closed y hyC) ▸ Finset.mem_insert_of_mem hxN)
  · have hxC : x ∉ C := fun hh => hx (Finset.mem_union_left _ hh)
    have h1 := (h.regular_port y hyP).outside_codegree_one E C y x hxN hxC
    have h2 := codegree_ge_two_of_degree_ge_eight E hu hf x y h8 hyN
    rw [codegree_symm E x y,h1] at h2
    omega

/-- A degree-eight exterior vertex sees all five other exterior vertices. -/
theorem RegularNineBlock.outside_eight_shadow (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (Z : Finset V) (hi : IsolatedSet E Z)
    (C P : Finset V) (h : RegularNineBlock E C P)
    (U : Finset V) (hU : U = Z \ (C ∪ P)) (hU6 : U.card = 6)
    (x : V) (hx : x ∈ U) (h8 : degree E x = 8) :
    shadowNeighbors E x = U.erase x := by
  have hx' : x ∈ Z \ (C ∪ P) := hU ▸ hx
  have hsub : shadowNeighbors E x ⊆ U.erase x := by
    intro y hy
    have hyZ := shadow_subset_of_incident_closed E Z hi x (Finset.mem_sdiff.mp hx').1 hy
    have hyR : y ∉ C ∪ P := fun hr =>
      h.outside_high_not_adjacent E hs.1 hs.2.1 C P x
        (Finset.mem_sdiff.mp hx').2 (by omega) y hr hy
    exact Finset.mem_erase.mpr ⟨fun he => not_mem_own_shadow E x (he ▸ hy),
      hU.symm ▸ Finset.mem_sdiff.mpr ⟨hyZ,hyR⟩⟩
  apply Finset.eq_of_subset_of_card_le hsub
  rw [Finset.card_erase_of_mem hx,hU6,
    high_degree_shadow_five E hs.1 hs.2.1 x (by omega)]

/-- A wide degree-six or degree-seven link can have at most four
degree-at-least-eight neighbors. -/
theorem wide_high_subset_core (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬ HasBergeSixStar E) (v : V) (h6 : 6 ≤ degree E v)
    (hw : 6 ≤ (shadowNeighbors E v).card) (A : Finset V)
    (hA : A ⊆ shadowNeighbors E v) (hhigh : ∀ x ∈ A, 8 ≤ degree E x) :
    A.card ≤ 4 := by
  obtain ⟨S,p,L,hS,hp,hd,hN,hsub,_,hlink⟩ :=
    wide_link_six_seven E hu hf v h6 hw
  have hAS : A ⊆ S := by
    intro x hx
    have hxN := hA hx
    rcases Finset.mem_union.mp (hN ▸ hxN) with hs | hp'
    · exact hs
    · have h1 := wide_link_pair_codegree_one E v S p L hd hN hsub hlink x hp'
      have h7 := codegree_one_neighbor_low E hu hf v x hxN h1
      have hh := hhigh x hx
      omega
  have hcard := Finset.card_le_card hAS
  omega

/-- If a wide degree-seven vertex sees four high vertices, they are
exactly the complete core of its regular port link. -/
theorem wide_seven_regular_from_four_high (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬ HasBergeSixStar E) (v : V)
    (h7 : degree E v = 7) (hw : 6 ≤ (shadowNeighbors E v).card)
    (A : Finset V) (hA4 : A.card = 4) (hA : A ⊆ shadowNeighbors E v)
    (hhigh : ∀ x ∈ A, 8 ≤ degree E x) : RegularCorePort E A v := by
  obtain ⟨S,p,hS,hp,hd,hN,hlink⟩ :=
    degree_seven_wide_link_structure E hu hf v h7 hw
  have hAS : A ⊆ S := by
    intro x hx
    have hxN := hA hx
    rcases Finset.mem_union.mp (hN ▸ hxN) with hs | hp'
    · exact hs
    · have h1 := wide_link_pair_codegree_one E v S p _ hd hN subset_rfl hlink x hp'
      have h7' := codegree_one_neighbor_low E hu hf v x hxN h1
      have hh := hhigh x hx
      omega
  have heq : A = S := Finset.eq_of_subset_of_card_le hAS (by omega)
  exact Or.inr ⟨h7,p,hp,heq.symm ▸ hd,heq.symm ▸ hN,heq.symm ▸ hlink⟩

#print axioms RegularNineBlock.disjoint_or_eq
#print axioms regular_block_no_outside_nine
#print axioms RegularNineBlock.outside_eight_shadow
#print axioms wide_seven_regular_from_four_high

end CampaignII.Berge
