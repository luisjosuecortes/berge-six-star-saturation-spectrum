import CampaignII.BergeCertificate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic

/-! The elementary lower edge bound for literal Berge-six-star saturation.
No external saturation-number theorem is assumed. -/

namespace CampaignII.Berge

open Finset
open scoped BigOperators

variable {V : Type*} [DecidableEq V]

/-- Hyperedges incident to the specified vertex. -/
def incident (E : Hypergraph V) (v : V) : Hypergraph V :=
  E.filter (fun e => v ∈ e)

def degree (E : Hypergraph V) (v : V) : ℕ := (incident E v).card

theorem star_center_degree (E : Hypergraph V) (w : StarWitness V)
    (hw : w.Valid E) : 6 ≤ degree E w.center := by
  obtain ⟨_, hinj, hmem⟩ := hw
  have hc := Finset.card_le_card_of_injOn w.edge
    (s := (Finset.univ : Finset (Fin 6))) (t := incident E w.center)
    (fun i _ => Finset.mem_filter.mpr ⟨(hmem i).2.1, (hmem i).2.2.1⟩)
    (fun i _ j _ h => hinj i j h)
  simpa [degree] using hc

theorem degree_insert_le (E : Hypergraph V) (e : Finset V) (v : V) :
    degree (insert e E) v ≤ degree E v + 1 := by
  have hsub : incident (insert e E) v ⊆ insert e (incident E v) := by
    intro d hd
    obtain ⟨hm, hv⟩ := Finset.mem_filter.mp hd
    rcases Finset.mem_insert.mp hm with he | hE
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨hE,hv⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- A missing triple on vertices of degree at most four is impossible. -/
theorem low_triple_mem (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (e : Finset V) (he : e.card = 3)
    (hlow : ∀ v ∈ e, degree E v ≤ 4) : e ∈ E := by
  classical
  by_contra hm
  obtain ⟨w, hl, hh, hw⟩ := hs.2.2 e he hm
  have hnew : ∃ i : Fin 6, w.edge i = e := by
    by_contra hn
    apply hs.2.1
    refine ⟨w, hl, hh, ?_⟩
    intro i
    obtain ⟨hne, hmem, hc, hu⟩ := hw i
    exact ⟨hne, (Finset.mem_insert.mp hmem).resolve_left
      (fun h => hn ⟨i,h⟩), hc, hu⟩
  obtain ⟨i,hi⟩ := hnew
  have hc : w.center ∈ e := by
    simpa [hi] using (hw i).2.2.1
  have h6 := star_center_degree (insert e E) w ⟨hl,hh,hw⟩
  have h5 := degree_insert_le E e w.center
  have h4 := hlow w.center hc
  omega

section Finite
variable [Fintype V]

def lowVertices (E : Hypergraph V) : Finset V :=
  Finset.univ.filter (fun v => degree E v ≤ 4)

theorem low_complete (E : Hypergraph V) (hs : BergeSixStarSaturated E) :
    (lowVertices E).powersetCard 3 ⊆ E := by
  intro e he
  obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp he
  apply low_triple_mem E hs e hcard
  intro v hv
  exact (Finset.mem_filter.mp (hsub hv)).2

theorem low_card_le_four (E : Hypergraph V) (hs : BergeSixStarSaturated E) :
    (lowVertices E).card ≤ 4 := by
  classical
  let A := lowVertices E
  by_contra hn
  change ¬ A.card ≤ 4 at hn
  have hA : 5 ≤ A.card := by omega
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  let S := (A.erase v).powersetCard 2
  have hsub : ∀ e ∈ S, insert v e ∈ incident E v := by
    intro e he
    obtain ⟨heA,he2⟩ := Finset.mem_powersetCard.mp he
    have hvnot : v ∉ e := fun h => (Finset.not_mem_erase v A) (heA h)
    have hcard : (insert v e).card = 3 := by
      rw [Finset.card_insert_of_not_mem hvnot, he2]
    have hm : insert v e ∈ E := by
      apply low_complete E hs
      apply Finset.mem_powersetCard.mpr
      exact ⟨Finset.insert_subset hv (heA.trans (Finset.erase_subset _ _)), hcard⟩
    exact Finset.mem_filter.mpr ⟨hm, Finset.mem_insert_self _ _⟩
  have hinj : Set.InjOn (insert v) (↑S : Set (Finset V)) := by
    intro e he f hf h
    have heA := (Finset.mem_powersetCard.mp (show e ∈ S from he)).1
    have hfA := (Finset.mem_powersetCard.mp (show f ∈ S from hf)).1
    have hne : v ∉ e := fun hm => (Finset.not_mem_erase v A) (heA hm)
    have hnf : v ∉ f := fun hm => (Finset.not_mem_erase v A) (hfA hm)
    have hh := congrArg (fun s : Finset V => s.erase v) h
    simpa [Finset.erase_insert hne, Finset.erase_insert hnf] using hh
  have hcount := Finset.card_le_card_of_injOn (insert v)
    (s := S) (t := incident E v) hsub hinj
  have hS : S.card = (A.card-1).choose 2 := by
    dsimp [S]
    rw [Finset.card_powersetCard, Finset.card_erase_of_mem hv]
  rw [hS] at hcount
  have hchoose := Nat.choose_le_choose 2 (show 4 ≤ A.card-1 by omega)
  have hdeg : degree E v ≤ 4 := (Finset.mem_filter.mp hv).2
  change _ ≤ degree E v at hcount
  have h42 : Nat.choose 4 2 = 6 := by decide
  rw [h42] at hchoose
  omega

/-- Counting outside incidences yields the lower bound with the low-degree
clique's exact edge count retained. -/
theorem degree_count_lower (E : Hypergraph V) (hs : BergeSixStarSaturated E) :
    5*(Fintype.card V-(lowVertices E).card) +
      3*((lowVertices E).card.choose 3) ≤ 3*E.card := by
  classical
  let A := lowVertices E
  let U : Finset V := Finset.univ \ A
  let I := A.powersetCard 3
  have hIE : I ⊆ E := low_complete E hs
  have hU : U.card = Fintype.card V-A.card := by
    simp [U, Finset.card_sdiff (Finset.subset_univ A)]
  have hhigh : ∀ v ∈ U, 5 ≤ degree E v := by
    intro v hv
    have hn : v ∉ A := (Finset.mem_sdiff.mp hv).2
    have hh : ¬ degree E v ≤ 4 := fun h =>
      hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    omega
  have hsum1 : U.card*5 ≤ ∑ v ∈ U, degree E v := by
    calc
      _ = ∑ _v ∈ U, (5:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum hhigh
  have hsum2 : (∑ v ∈ U, degree E v) = ∑ e ∈ E, (e.filter (fun v => v ∈ U)).card := by
    calc
      _ = ∑ v ∈ U, ∑ e ∈ E, if v ∈ e then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro v _
        rw [degree, incident, Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ e ∈ E, ∑ v ∈ U, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro e _
        have heq : U.filter (fun v => v ∈ e) = e.filter (fun v => v ∈ U) := by
          ext v
          simp only [Finset.mem_filter]
          exact and_comm
        rw [← Finset.sum_filter, heq, ← Finset.card_eq_sum_ones]
  have hsum3 : (∑ e ∈ E, (e.filter (fun v => v ∈ U)).card) ≤ (E \ I).card*3 := by
    calc
      _ ≤ ∑ e ∈ E, if e ∈ I then 0 else 3 := by
        apply Finset.sum_le_sum
        intro e he
        split
        · rename_i hI
          have hsub := (Finset.mem_powersetCard.mp hI).1
          have hempty : e.filter (fun v => v ∈ U) = ∅ := by
            apply Finset.eq_empty_iff_forall_not_mem.mpr
            intro v hv
            obtain ⟨hve,hvU⟩ := Finset.mem_filter.mp hv
            exact (Finset.mem_sdiff.mp hvU).2 (hsub hve)
          simp [hempty]
        · exact (Finset.card_filter_le _ _).trans (le_of_eq (hs.1 e he))
      _ = _ := by
        have hite : (∑ e ∈ E, if e ∈ I then 0 else 3) =
            ∑ e ∈ E, if e ∉ I then 3 else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : e ∈ I <;> simp [he]
        rw [hite, ← Finset.sum_filter]
        have heq : E.filter (fun e => e ∉ I) = E \ I := by
          ext e
          simp
        rw [heq]
        simp
  have hcI : I.card = A.card.choose 3 := Finset.card_powersetCard _ _
  have hsplit := Finset.card_sdiff_add_card_eq_card hIE
  rw [hcI] at hsplit
  have h := hsum1.trans (hsum2.le.trans hsum3)
  rw [hU] at h
  change 5*(Fintype.card V-A.card)+3*(A.card.choose 3) ≤ 3*E.card
  omega

/-- Exact lower endpoint for orders divisible by six, valid at every order
where saturation is possible. -/
theorem six_divisible_lower (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (q : ℕ) (hn : Fintype.card V = 6*q) : 10*q-4 ≤ E.card := by
  have h := degree_count_lower E hs
  have hc := low_card_le_four E hs
  rw [hn] at h
  have hcases : (lowVertices E).card = 0 ∨ (lowVertices E).card = 1 ∨
      (lowVertices E).card = 2 ∨ (lowVertices E).card = 3 ∨
      (lowVertices E).card = 4 := by omega
  rcases hcases with hh | hh | hh | hh | hh <;>
    rw [hh] at h <;> norm_num [Nat.choose] at h <;> omega

end Finite

#print axioms low_triple_mem
#print axioms low_card_le_four
#print axioms degree_count_lower
#print axioms six_divisible_lower

end CampaignII.Berge
