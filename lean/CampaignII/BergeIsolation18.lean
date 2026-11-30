import CampaignII.BergeDegreeNine

/-! Isolation of degree-ten components under total defect at most eighteen.

A crossing neighbor has exactly four internal spokes and one crossing
triple. Any outside vertex of that triple has codegree one with the
crossing neighbor, so its degree is at most seven. Counting this exterior
vertex separately from the five internal neighbors yields defect at
least twenty, without splitting into cases on the number of crossings.
-/

namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

/-- Number of actual hyperedges containing both specified vertices. -/
def codegree (E : Hypergraph V) (v u : V) : ℕ :=
  ((incident E v).filter (fun e => u ∈ e)).card

/-- Each shadow-neighbor of a degree-at-least-eight vertex lies with it
in at least two edges. Deleting that neighbor leaves only four possible
other vertices, hence at most six edges avoiding the neighbor. -/
theorem codegree_ge_two_of_degree_ge_eight (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E)
    (v u : V) (h8 : 8 ≤ degree E v) (huN : u ∈ shadowNeighbors E v) :
    2 ≤ codegree E v u := by
  let L := incident E v
  let T := L.filter (fun e => u ∈ e)
  let S := (shadowNeighbors E v).erase u
  let Q := L \ T
  have hS : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_erase_of_mem huN, high_degree_shadow_five E hu hf v h8]
  have hQ (e : Finset V) (he : e ∈ Q) : e ∈ L :=
    (Finset.mem_sdiff.mp he).1
  have havoid (e : Finset V) (he : e ∈ Q) : u ∉ e := by
    intro hm
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨hQ e he, hm⟩)
  have hp := incident_pair_bound Q v S
    (fun e he => hu e (Finset.mem_filter.mp (hQ e he)).1)
    (fun e he => (Finset.mem_filter.mp (hQ e he)).2)
    (fun e he x hx => Finset.mem_erase.mpr
      ⟨fun h => havoid e he (h ▸ (Finset.mem_erase.mp hx).2),
        Finset.mem_biUnion.mpr ⟨e,hQ e he,hx⟩⟩)
  rw [hS] at hp
  have h6 : Q.card ≤ 6 := hp.trans (by decide)
  have hsum : Q.card + T.card = L.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  change Q.card + codegree E v u = degree E v at hsum
  omega

/-- The unique crossing edge is the only edge containing the crossing
neighbor and a specified exterior vertex. -/
theorem crossing_codegree_one (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v a : V) (h10 : degree E v = 10)
    (ha : a ∈ shadowNeighbors E v) (e : Finset V) (he : e ∈ E)
    (hae : a ∈ e) (u : V) (hue : u ∈ e) (hout : u ∉ closedNeighbors E v) :
    codegree E u a = 1 := by
  have hex := crossing_exact_incident E hu hf v a h10 ha e he hae u hue hout
  have heq : (incident E u).filter (fun g => a ∈ g) = {e} := by
    ext g
    constructor
    · intro hg
      obtain ⟨hgu,hga⟩ := Finset.mem_filter.mp hg
      obtain ⟨hgE,hug⟩ := Finset.mem_filter.mp hgu
      have hgaI : g ∈ incident E a := Finset.mem_filter.mpr ⟨hgE,hga⟩
      rw [hex] at hgaI
      rcases Finset.mem_insert.mp hgaI with h | h
      · exact Finset.mem_singleton.mpr h
      · obtain ⟨b,hb,hbg⟩ := Finset.mem_image.mp h
        have hbN := (Finset.mem_erase.mp hb).2
        have hum : u ∈ ({v,a,b}:Finset V) := by rw [hbg]; exact hug
        exfalso
        apply hout
        simp only [Finset.mem_insert,Finset.mem_singleton] at hum
        rcases hum with rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert.mpr (Or.inr ha)
        · exact Finset.mem_insert.mpr (Or.inr hbN)
    · intro hg
      obtain rfl := Finset.mem_singleton.mp hg
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨he,hue⟩,hae⟩
  unfold codegree
  rw [heq,Finset.card_singleton]

/-- In particular every exterior vertex of a crossing edge has low degree. -/
theorem crossing_exterior_degree_le_seven (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E)
    (v a : V) (h10 : degree E v = 10) (ha : a ∈ shadowNeighbors E v)
    (e : Finset V) (he : e ∈ E) (hae : a ∈ e)
    (u : V) (hue : u ∈ e) (hout : u ∉ closedNeighbors E v) :
    degree E u ≤ 7 := by
  have h1 := crossing_codegree_one E hu hf v a h10 ha e he hae u hue hout
  have hne : a ≠ u := by
    intro h
    exact hout (h ▸ Finset.mem_insert.mpr (Or.inr ha))
  have hN := shadow_of_edge E e he u a hue hae hne
  by_contra h
  have h8 : 8 ≤ degree E u := by omega
  have h2 := codegree_ge_two_of_degree_ge_eight E hu hf u a h8 hN
  omega

section Finite
variable [Fintype V]

/-- The localized cost of a crossing: five neighbors contribute at least
17, and a distinct exterior vertex contributes at least 3. -/
theorem crossing_defect_ge_twenty (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (v a : V) (h10 : degree E v = 10)
    (ha : a ∈ shadowNeighbors E v)
    (hcross : CrossingAt E (closedNeighbors E v) a) :
    20 ≤ totalDefect E := by
  classical
  obtain ⟨e,he,hae,u,hue,hout⟩ := hcross
  have ha5 := crossing_neighbor_degree_le_five E hu hf v a h10 ha e he hae u hue hout
  have hu7 := crossing_exterior_degree_le_seven E hu hf v a h10 ha e he hae u hue hout
  let N := shadowNeighbors E v
  let K := N.erase a
  have hK : K.card = 4 := by
    dsimp [K,N]
    rw [Finset.card_erase_of_mem ha,high_degree_shadow_five E hu hf v (by omega)]
  have h3 : ∀ b ∈ K, 3 ≤ 10-degree E b := by
    intro b hb
    have hbN := (Finset.mem_erase.mp hb).2
    have hab := Ne.symm (Finset.mem_erase.mp hb).1
    by_cases hc : CrossingAt E (closedNeighbors E v) b
    · obtain ⟨g,hg,hbg,z,hzg,hout'⟩ := hc
      have := crossing_neighbor_degree_le_five E hu hf v b h10 hbN g hg hbg z hzg hout'
      omega
    · have := noncrossing_neighbor_degree_le_seven E hu hf v a b h10 ha hbN hab
        ⟨e,he,hae,u,hue,hout⟩ hc
      omega
  have hsum : 12 ≤ ∑ b ∈ K, (10-degree E b) := by
    calc
      _ = ∑ _b ∈ K, (3:ℕ) := by simp [hK]
      _ ≤ _ := Finset.sum_le_sum h3
  have hsumA : 17 ≤ ∑ b ∈ insert a K, (10-degree E b) := by
    rw [Finset.sum_insert (Finset.not_mem_erase a N)]
    change 17 ≤ (10-degree E a) + ∑ b ∈ K, (10-degree E b)
    omega
  have hsumN : 17 ≤ ∑ b ∈ N, (10-degree E b) := by
    have haN : a ∈ N := ha
    change 17 ≤ ∑ b ∈ insert a (N.erase a), (10-degree E b) at hsumA
    rw [Finset.insert_erase haN] at hsumA
    exact hsumA
  have huN : u ∉ N := fun hm => hout (Finset.mem_insert.mpr (Or.inr hm))
  have hsum20 : 20 ≤ ∑ b ∈ insert u N, (10-degree E b) := by
    rw [Finset.sum_insert huN]
    omega
  exact hsum20.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _))

/-- Stronger threshold than required: a crossing requires defect at
least twenty, so all degree-ten closed neighborhoods are isolated
when the total defect is at most nineteen. -/
theorem degree_ten_isolated_defect19 (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E) (hD : totalDefect E ≤ 19)
    (v : V) (h10 : degree E v = 10) : IsolatedSet E (closedNeighbors E v) := by
  intro a ha e he u hue
  rcases Finset.mem_insert.mp ha with h | h
  · subst a
    exact edge_subset_closed E v e (Finset.mem_filter.mp he).1
      (Finset.mem_filter.mp he).2 hue
  · by_contra hout
    have hc : CrossingAt E (closedNeighbors E v) a :=
      ⟨e,(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2,u,hue,hout⟩
    have hd := crossing_defect_ge_twenty E hu hf v a h10 h hc
    omega

theorem degree_ten_isolated_defect18 (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E) (hD : totalDefect E ≤ 18)
    (v : V) (h10 : degree E v = 10) : IsolatedSet E (closedNeighbors E v) :=
  degree_ten_isolated_defect19 E hu hf (by omega) v h10

/-- Saturation fills each isolated six-vertex neighborhood. -/
theorem high_component_18 (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hD : totalDefect E ≤ 18) (v : V) (hv : v ∈ highVertices E) :
    (closedNeighbors E v).card = 6 ∧
      IsolatedSet E (closedNeighbors E v) ∧
      ∀ a ∈ closedNeighbors E v, a ∈ highVertices E ∧
        closedNeighbors E a = closedNeighbors E v := by
  have h10 := (Finset.mem_filter.mp hv).2
  have hcard := closed_card_six E hs.1 hs.2.1 v h10
  have hi := degree_ten_isolated_defect18 E hs.1 hs.2.1 hD v h10
  have hc := isolated_six_complete E hs (closedNeighbors E v) (by omega) hi
  refine ⟨hcard,hi,?_⟩
  intro a ha
  have ha10 := isolated_complete_degree_ten E hs.1 hs.2.1
    (closedNeighbors E v) hcard hc a ha
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha10⟩,
    isolated_closed_eq E hs.1 hs.2.1 (closedNeighbors E v) hcard hi a ha ha10⟩

theorem high_card_multiple_six_18 (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hD : totalDefect E ≤ 18) : ∃ r : ℕ, (highVertices E).card = 6*r := by
  classical
  let H := highVertices E
  let f := closedNeighbors E
  let R := H.image f
  have hfiber : ∀ P ∈ R, (H.filter (fun v => f v = P)).card = 6 := by
    intro P hP
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hcard,_,hcomp⟩ := high_component_18 E hs hD v hv
    have heq : H.filter (fun a => f a = f v) = f v := by
      ext a
      constructor
      · intro ha
        have heq := (Finset.mem_filter.mp ha).2
        rw [← heq]
        exact Finset.mem_insert_self _ _
      · intro ha
        exact Finset.mem_filter.mpr (hcomp a ha)
    rw [heq]
    exact hcard
  refine ⟨R.card,?_⟩
  change H.card = 6*R.card
  rw [Finset.card_eq_sum_card_image (f := f) (s := H)]
  calc
    _ = ∑ _P ∈ R, (6:ℕ) := Finset.sum_congr rfl hfiber
    _ = _ := by simp [Nat.mul_comm]

theorem residual_isolated_18 (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hD : totalDefect E ≤ 18) :
    IsolatedSet E (Finset.univ \ highVertices E) := by
  intro v hv e he u hue
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hu
  obtain ⟨_,hi,hcomp⟩ := high_component_18 E hs hD u hu
  have hvP := hi u (Finset.mem_insert_self _ _) e
    (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,hue⟩)
    (Finset.mem_filter.mp he).2
  exact (Finset.mem_sdiff.mp hv).2 (hcomp v hvP).1

end Finite

#print axioms codegree_ge_two_of_degree_ge_eight
#print axioms crossing_codegree_one
#print axioms crossing_defect_ge_twenty
#print axioms degree_ten_isolated_defect18
#print axioms high_component_18
#print axioms high_card_multiple_six_18
#print axioms residual_isolated_18
end CampaignII.Berge
