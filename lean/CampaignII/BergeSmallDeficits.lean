import CampaignII.BergeResidual

/-! The degree-ten component reduction and the exact exclusion of
positive deficits one, two and three. -/

namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V]

def IsolatedSet (E : Hypergraph V) (P : Finset V) : Prop :=
  ∀ v ∈ P, ∀ e ∈ incident E v, e ⊆ P

theorem isolated_six_complete (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (P : Finset V) (hp : P.card ≤ 6) (hi : IsolatedSet E P) :
    P.powersetCard 3 ⊆ E := by
  classical
  intro e he
  obtain ⟨heP,he3⟩ := Finset.mem_powersetCard.mp he
  by_cases hm : e ∈ E
  · exact hm
  · exfalso
    obtain ⟨w,hl,hed,hw⟩ := hs.2.2 e he3 hm
    have hnew : ∃ i : Fin 6, w.edge i = e := by
      by_contra hn
      apply hs.2.1
      refine ⟨w,hl,hed,?_⟩
      intro i
      obtain ⟨hne,hmem,hc,hu⟩ := hw i
      exact ⟨hne,(Finset.mem_insert.mp hmem).resolve_left
        (fun h => hn ⟨i,h⟩),hc,hu⟩
    obtain ⟨i,hi'⟩ := hnew
    have hcenter : w.center ∈ P := heP (hi' ▸ (hw i).2.2.1)
    have hleaf : ∀ j : Fin 6, w.leaf j ∈ P.erase w.center := by
      intro j
      obtain ⟨hne,hmem,hc,hu⟩ := hw j
      refine Finset.mem_erase.mpr ⟨hne,?_⟩
      rcases Finset.mem_insert.mp hmem with h | h
      · exact heP (h ▸ hu)
      · exact hi w.center hcenter (w.edge j) (Finset.mem_filter.mpr ⟨h,hc⟩) hu
    have hc := Finset.card_le_card_of_injOn w.leaf
      (s := (Finset.univ : Finset (Fin 6))) (t := P.erase w.center)
      (fun j _ => hleaf j) (fun j _ k _ h => hl j k h)
    simp only [Finset.card_univ,Fintype.card_fin,Finset.card_erase_of_mem hcenter] at hc
    omega

theorem isolated_complete_degree_ten (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (P : Finset V) (hp : P.card = 6)
    (hc : P.powersetCard 3 ⊆ E) (v : V) (hv : v ∈ P) :
    degree E v = 10 := by
  let Q := (P.erase v).powersetCard 2
  have hsub : ∀ e ∈ Q, insert v e ∈ incident E v := by
    intro e he
    obtain ⟨heP,he2⟩ := Finset.mem_powersetCard.mp he
    have hvnot : v ∉ e := fun h => Finset.not_mem_erase v P (heP h)
    refine Finset.mem_filter.mpr ⟨?_,Finset.mem_insert_self _ _⟩
    apply hc
    exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hv
      (heP.trans (Finset.erase_subset _ _)), by
      rw [Finset.card_insert_of_not_mem hvnot,he2]⟩
  have hinj : Set.InjOn (insert v) (↑Q : Set (Finset V)) := by
    intro e he f hf' h
    have heP := (Finset.mem_powersetCard.mp (show e ∈ Q from he)).1
    have hfP := (Finset.mem_powersetCard.mp (show f ∈ Q from hf')).1
    have hne : v ∉ e := fun hm => Finset.not_mem_erase v P (heP hm)
    have hnf : v ∉ f := fun hm => Finset.not_mem_erase v P (hfP hm)
    have hh := congrArg (fun s : Finset V => s.erase v) h
    simpa [Finset.erase_insert hne,Finset.erase_insert hnf] using hh
  have h := Finset.card_le_card_of_injOn (insert v) hsub hinj
  have hQ : Q.card = 10 := by
    dsimp [Q]
    rw [Finset.card_powersetCard,Finset.card_erase_of_mem hv,hp]
    decide
  rw [hQ] at h
  have hu10 := degree_le_ten E hu hf v
  change 10 ≤ degree E v at h
  omega

theorem isolated_closed_eq (E : Hypergraph V) (hu : ThreeUniform E)
    (hf : ¬HasBergeSixStar E) (P : Finset V) (hp : P.card = 6)
    (hi : IsolatedSet E P) (v : V) (hv : v ∈ P) (h10 : degree E v = 10) :
    closedNeighbors E v = P := by
  apply Finset.eq_of_subset_of_card_le
  · intro u hu'
    rcases Finset.mem_insert.mp hu' with h | hm
    · exact h ▸ hv
    · obtain ⟨e,he,hve,hue,_⟩ := (mem_shadowNeighbors E v u).mp hm
      exact hi v hv e (Finset.mem_filter.mpr ⟨he,hve⟩) hue
  · rw [hp,closed_card_six E hu hf v h10]

section Finite
variable [Fintype V]

theorem degree_ten_isolated_small_defect (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E) (hD : totalDefect E ≤ 16)
    (v : V) (h10 : degree E v = 10) : IsolatedSet E (closedNeighbors E v) := by
  intro a ha e he u hue
  rcases Finset.mem_insert.mp ha with h | h
  · subst a
    exact edge_subset_closed E v e (Finset.mem_filter.mp he).1
      (Finset.mem_filter.mp he).2 hue
  · by_contra hout
    have hc : CrossingAt E (closedNeighbors E v) a :=
      ⟨e,(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2,u,hue,hout⟩
    have hd := crossing_defect_ge_seventeen E hu hf v a h10 h hc
    omega

def highVertices (E : Hypergraph V) : Finset V :=
  Finset.univ.filter (fun v => degree E v = 10)

theorem high_component (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hD : totalDefect E ≤ 16) (v : V) (hv : v ∈ highVertices E) :
    (closedNeighbors E v).card = 6 ∧
      IsolatedSet E (closedNeighbors E v) ∧
      ∀ a ∈ closedNeighbors E v, a ∈ highVertices E ∧
        closedNeighbors E a = closedNeighbors E v := by
  have h10 := (Finset.mem_filter.mp hv).2
  have hcard := closed_card_six E hs.1 hs.2.1 v h10
  have hi := degree_ten_isolated_small_defect E hs.1 hs.2.1 hD v h10
  have hc := isolated_six_complete E hs (closedNeighbors E v) (by omega) hi
  refine ⟨hcard,hi,?_⟩
  intro a ha
  have ha10 := isolated_complete_degree_ten E hs.1 hs.2.1
    (closedNeighbors E v) hcard hc a ha
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha10⟩,
    isolated_closed_eq E hs.1 hs.2.1 (closedNeighbors E v) hcard hi a ha ha10⟩

theorem high_card_multiple_six (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hD : totalDefect E ≤ 16) : ∃ r : ℕ, (highVertices E).card = 6*r := by
  classical
  let H := highVertices E
  let f := closedNeighbors E
  let R := H.image f
  have hfiber : ∀ P ∈ R, (H.filter (fun v => f v = P)).card = 6 := by
    intro P hP
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hcard,hi,hcomp⟩ := high_component E hs hD v hv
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

theorem low_residual_card_le_defect (E : Hypergraph V)
    (hu : ThreeUniform E) (hf : ¬HasBergeSixStar E) :
    (Finset.univ \ highVertices E).card ≤ totalDefect E := by
  classical
  let Z : Finset V := Finset.univ \ highVertices E
  have h : Z.card ≤ ∑ v ∈ Z, (10-degree E v) := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro v hv
    have hn : degree E v ≠ 10 := fun heq => (Finset.mem_sdiff.mp hv).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq⟩)
    have hle := degree_le_ten E hu hf v
    omega
  exact h.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _))

theorem residual_isolated (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hD : totalDefect E ≤ 16) :
    IsolatedSet E (Finset.univ \ highVertices E) := by
  intro v hv e he u hue
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hu
  obtain ⟨_,hi,hcomp⟩ := high_component E hs hD u hu
  have hvP := hi u (Finset.mem_insert_self _ _) e
    (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,hue⟩)
    (Finset.mem_filter.mp he).2
  exact (Finset.mem_sdiff.mp hv).2 (hcomp v hvP).1

/-- At order 6q, positive deficits 1,2,3 do not occur. -/
theorem small_deficit_zero (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (q : ℕ) (hn : Fintype.card V = 6*q) (hd : 20*q-3 ≤ E.card) :
    E.card = 20*q := by
  classical
  have hsum := totalDefect_add_edges E hs.1 hs.2.1
  rw [hn] at hsum
  have hD : totalDefect E ≤ 9 := by omega
  have hD16 : totalDefect E ≤ 16 := by omega
  let H := highVertices E
  let Z : Finset V := Finset.univ \ H
  obtain ⟨r,hr⟩ := high_card_multiple_six E hs hD16
  change H.card = 6*r at hr
  have hzsum : Z.card + H.card = 6*q := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
    simpa [Z,hn] using h
  have hzle : Z.card ≤ totalDefect E := low_residual_card_le_defect E hs.1 hs.2.1
  have hzcases : Z.card = 0 ∨ Z.card = 6 := by omega
  rcases hzcases with hz | hz
  · have hzempty : Z = ∅ := Finset.card_eq_zero.mp hz
    have hdegrees : ∀ v : V, degree E v = 10 := by
      intro v
      by_contra hne
      have hm : v ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h =>
        hne (Finset.mem_filter.mp h).2⟩
      simpa [hzempty] using hm
    have hzero : totalDefect E = 0 := by simp [totalDefect,hdegrees]
    omega
  · have hi := residual_isolated E hs hD16
    have hc := isolated_six_complete E hs Z (by omega) hi
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
    have h10 := isolated_complete_degree_ten E hs.1 hs.2.1 Z hz hc v hv
    exact False.elim ((Finset.mem_sdiff.mp hv).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h10⟩))

end Finite
#print axioms isolated_six_complete
#print axioms high_component
#print axioms high_card_multiple_six
#print axioms small_deficit_zero
end CampaignII.Berge
