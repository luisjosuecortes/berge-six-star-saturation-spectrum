import CampaignII.BergeFifteenSingleBlock
import CampaignII.BergeLocalRegularNine

/-! Reductions for the exact order-fifteen defect-thirty obstruction.
The degree-eight endpoint is already ruled out by the literal local
all-eight theorem, without invoking a parity calculation. -/
namespace CampaignII.Berge
open Finset
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem fifteen_maxeight_impossible (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V = 15)
    (hD : totalDefect E ≤ 30) (hmax : ∀ v, degree E v ≤ 8) : False := by
  classical
  have hb := LowDefect.threshold_budget E (fun v => (hmax v).trans (by decide))
  have hw : LowDefect.belowEight E = Finset.univ := by
    ext v
    simp [LowDefect.belowEight,hmax v]
  rw [hw,Finset.card_univ,hn] at hb
  have hlow : (LowDefect.low E).card = 0 := by omega
  have h8 (v : V) : degree E v = 8 := by
    by_contra hh
    have h7 : degree E v ≤ 7 := by have := hmax v; omega
    have hv : v ∈ LowDefect.low E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h7⟩
    have := Finset.card_pos.mpr ⟨v,hv⟩
    omega
  have hne : (Finset.univ : Finset V).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_univ,hn]
    decide
  exact no_isolated_all_eight E hs Finset.univ
    (fun _ _ _ _ _ _ => Finset.mem_univ _) hne (fun v _ => h8 v)

/-- Any regular block in the order-fifteen target forces an exterior
degree-nine vertex without a regular block. -/
theorem fifteen_regular_block_forces_irregular_exterior (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V = 15)
    (hD : totalDefect E ≤ 30) (hmax : ∀ v, degree E v ≤ 9)
    (C P : Finset V) (h : RegularNineBlock E C P) :
    ∃ v, v ∉ C∪P ∧ degree E v=9 ∧
      ¬ ∃ A B : Finset V, v∈A ∧ RegularNineBlock E A B := by
  classical
  by_cases he : ∃ v, v ∉ C∪P ∧ degree E v=9
  · obtain ⟨v,hv,h9⟩ := he
    refine ⟨v,hv,h9,?_⟩
    rintro ⟨A,B,hvA,h'⟩
    have hd : Disjoint (C∪P) (A∪B) := by
      rcases h.disjoint_or_eq E C P A B h' with hd|heq
      · exact hd
      · exact False.elim (hv (heq ▸ Finset.mem_union_left B hvA))
    exact fifteen_two_regular_blocks_impossible E hs hn hD C P A B h h' hd
  · have hext (v : V) (hv : v∉C∪P) : degree E v≤8 := by
      have hh := hmax v
      have hn : degree E v≠9 := fun h9 => he ⟨v,hv,h9⟩
      omega
    exact False.elim (fifteen_regular_block_no_exterior_nine_impossible E hs hn hD C P h hext)

theorem fifteen_maxnine_forces_nine (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (hn : Fintype.card V = 15)
    (hD : totalDefect E ≤ 30) (hmax : ∀ v, degree E v ≤ 9) :
    ∃ v, degree E v=9 := by
  by_contra h
  apply fifteen_maxeight_impossible E hs hn hD
  intro v
  have hh := hmax v
  have hne : degree E v≠9 := fun hv => h ⟨v,hv⟩
  omega

end CampaignII.Berge
#print axioms CampaignII.Berge.fifteen_maxeight_impossible
#print axioms CampaignII.Berge.fifteen_regular_block_forces_irregular_exterior
#print axioms CampaignII.Berge.fifteen_maxnine_forces_nine
