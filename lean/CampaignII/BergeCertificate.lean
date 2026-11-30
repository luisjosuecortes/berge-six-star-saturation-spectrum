import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Explicit incidence certificates for three-uniform Berge six-star saturation.
The witnesses contain six distinct leaves and six distinct hyperedges. The
cover lemma rules out stars by an injection into a finite bipartite vertex cover. -/

namespace CampaignII.Berge

open Finset

variable {V : Type*} [DecidableEq V]

abbrev Hypergraph (V : Type*) := Finset (Finset V)

structure StarWitness (V : Type*) where
  center : V
  leaf : Fin 6 → V
  edge : Fin 6 → Finset V

def StarWitness.Valid (E : Hypergraph V) (w : StarWitness V) : Prop :=
  (∀ i j : Fin 6, w.leaf i = w.leaf j → i = j) ∧
  (∀ i j : Fin 6, w.edge i = w.edge j → i = j) ∧
  (∀ i : Fin 6, w.leaf i ≠ w.center ∧ w.edge i ∈ E ∧
    w.center ∈ w.edge i ∧ w.leaf i ∈ w.edge i)

instance (E : Hypergraph V) (w : StarWitness V) : Decidable (w.Valid E) := by
  unfold StarWitness.Valid
  infer_instance

def HasBergeSixStar (E : Hypergraph V) : Prop := ∃ w : StarWitness V, w.Valid E

/-- The same matching predicate after adding one triple, expressed without
recomputing a finite-set insertion at each incidence check. -/
def StarWitness.ValidAfter (E : Hypergraph V) (e : Finset V) (w : StarWitness V) : Prop :=
  (∀ i j : Fin 6, w.leaf i = w.leaf j → i = j) ∧
  (∀ i j : Fin 6, w.edge i = w.edge j → i = j) ∧
  (∀ i : Fin 6, w.leaf i ≠ w.center ∧ (w.edge i = e ∨ w.edge i ∈ E) ∧
    w.center ∈ w.edge i ∧ w.leaf i ∈ w.edge i)

instance (E : Hypergraph V) (e : Finset V) (w : StarWitness V) : Decidable (w.ValidAfter E e) := by
  unfold StarWitness.ValidAfter
  infer_instance

theorem valid_insert_iff (E : Hypergraph V) (e : Finset V) (w : StarWitness V) :
    w.Valid (insert e E) ↔ w.ValidAfter E e := by
  simp only [StarWitness.Valid, StarWitness.ValidAfter, Finset.mem_insert]

def ThreeUniform (E : Hypergraph V) : Prop := ∀ e ∈ E, e.card = 3

def BergeSixStarSaturated (E : Hypergraph V) : Prop :=
  ThreeUniform E ∧ ¬ HasBergeSixStar E ∧
    ∀ e : Finset V, e.card = 3 → e ∉ E → HasBergeSixStar (insert e E)

/-- A bipartite cover of at most five leaf/edge vertices rules out a Berge six-star. -/
theorem free_of_covers (E : Hypergraph V) (S : V → Finset V)
    (T : V → Hypergraph V)
    (hsize : ∀ v, (S v).card + (T v).card ≤ 5)
    (hcover : ∀ v e, e ∈ E → v ∈ e → ∀ u ∈ e, u ≠ v → u ∈ S v ∨ e ∈ T v) :
    ¬ HasBergeSixStar E := by
  rintro ⟨w, hl, he, hw⟩
  let F : Fin 6 → Sum V (Finset V) := fun i =>
    if w.leaf i ∈ S w.center then Sum.inl (w.leaf i) else Sum.inr (w.edge i)
  have hF : ∀ i : Fin 6, F i ∈ (S w.center).disjSum (T w.center) := by
    intro i
    obtain ⟨hne, hm, hv, hu⟩ := hw i
    by_cases h : w.leaf i ∈ S w.center
    · simp [F, h]
    · have hT : w.edge i ∈ T w.center :=
        (hcover w.center (w.edge i) hm hv (w.leaf i) hu hne).resolve_left h
      simp [F, h, hT]
  have hinj : Function.Injective F := by
    intro i j hij
    by_cases hi : w.leaf i ∈ S w.center <;>
      by_cases hj : w.leaf j ∈ S w.center
    · simp [F, hi, hj] at hij
      exact hl i j hij
    · simp [F, hi, hj] at hij
    · simp [F, hi, hj] at hij
    · simp [F, hi, hj] at hij
      exact he i j hij
  have hcard := Finset.card_le_card_of_injOn F
    (s := (Finset.univ : Finset (Fin 6)))
    (t := (S w.center).disjSum (T w.center))
    (fun i _ => hF i) (fun _ _ _ _ h => hinj h)
  simp only [Finset.card_univ, Fintype.card_fin, Finset.card_disjSum] at hcard
  have := hsize w.center
  omega

/-- Every missing triple covered by a valid explicit witness is a saturation certificate. -/
theorem saturated_of_certificates (E : Hypergraph V) (hall : ThreeUniform E)
    (hfree : ¬ HasBergeSixStar E)
    (hcert : ∀ e : Finset V, e.card = 3 → e ∉ E →
      ∃ w : StarWitness V, w.Valid (insert e E)) : BergeSixStarSaturated E :=
  ⟨hall, hfree, hcert⟩

/-- A finite table may supply an explicit witness for each missing triple.
The table is checked by kernel evaluation of the decidable witness predicate;
the mathematical conclusion follows from coverage of the full powersetCard. -/
theorem saturated_of_table [Fintype V] (E : Hypergraph V)
    (rows : List (Finset V × StarWitness V))
    (hall : ThreeUniform E) (hfree : ¬ HasBergeSixStar E)
    (hcoverage : (Finset.univ.powersetCard 3 \ E) ⊆ (rows.map Prod.fst).toFinset)
    (hvalid : rows.all (fun p => decide (p.2.ValidAfter E p.1)) = true) :
    BergeSixStarSaturated E := by
  refine saturated_of_certificates E hall hfree ?_
  intro e hcard hmissing
  have hm : e ∈ Finset.univ.powersetCard 3 \ E := by
    apply Finset.mem_sdiff.mpr
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩, hmissing⟩
  have hmem := List.mem_toFinset.mp (hcoverage hm)
  obtain ⟨p, hp, heq⟩ := List.mem_map.mp hmem
  have hrow : decide (p.2.ValidAfter E p.1) = true :=
    List.all_eq_true.mp hvalid p hp
  refine ⟨p.2, ?_⟩
  rw [← heq]
  exact (valid_insert_iff E p.1 p.2).mpr (of_decide_eq_true hrow)

#print axioms free_of_covers
#print axioms saturated_of_certificates
#print axioms saturated_of_table

end CampaignII.Berge
