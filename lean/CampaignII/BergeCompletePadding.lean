import CampaignII.BergePadding
import Mathlib.Logic.Equiv.Fin.Basic

/-! Complete six-vertex summands and transport along vertex equivalences.
All padding is on literal finite sets of triples, with no encoded witnesses. -/

namespace CampaignII.Berge.Padding

open Finset

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem mapGraph_mem_of_mem (f : V ↪ W) (E : Hypergraph V)
    (e : Finset V) (he : e ∈ E) : e.map f ∈ mapGraph f E :=
  (mem_mapGraph f E _).mpr ⟨e, he, rfl⟩

theorem mapGraph_equiv_inverse (f : V ≃ W) (E : Hypergraph V) :
    mapGraph f.symm.toEmbedding (mapGraph f.toEmbedding E) = E := by
  change f.symm.finsetCongr.finsetCongr (f.finsetCongr.finsetCongr E) = E
  exact (f.finsetCongr.finsetCongr).symm_apply_apply E

theorem mapGraph_equiv_hasStar_iff (f : V ≃ W) (E : Hypergraph V) :
    HasBergeSixStar (mapGraph f.toEmbedding E) ↔ HasBergeSixStar E := by
  constructor
  · intro h
    apply hasStar_map f.symm.toEmbedding (mapGraph f.toEmbedding E) E
      (fun e he => ?_) h
    rw [← mapGraph_equiv_inverse f E]
    exact mapGraph_mem_of_mem _ _ e he
  · exact hasStar_map f.toEmbedding E _ (mapGraph_mem_of_mem _ _)

theorem mapGraph_equiv_saturated (f : V ≃ W) (E : Hypergraph V)
    (hE : BergeSixStarSaturated E) :
    BergeSixStarSaturated (mapGraph f.toEmbedding E) := by
  refine ⟨mapGraph_uniform _ E hE.1,
    fun h => hE.2.1 ((mapGraph_equiv_hasStar_iff f E).mp h), ?_⟩
  intro e hecard he
  let d := e.map f.symm.toEmbedding
  have hd : d.map f.toEmbedding = e := by
    change (e.map f.symm.toEmbedding).map f.toEmbedding = e
    simp [Finset.map_map]
  have hdc : d.card = 3 := by
    rw [← Finset.card_map f.toEmbedding, hd, hecard]
  have hdm : d ∉ E := by
    intro h
    apply he
    rw [← hd]
    exact mapGraph_mem_of_mem _ E d h
  apply hasStar_map f.toEmbedding (insert d E) _ ?_ (hE.2.2 d hdc hdm)
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl | hg
  · rw [hd]
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mapGraph_mem_of_mem _ E g hg)

theorem mapGraph_equiv_fullRank (f : V ≃ W) (E : Hypergraph V)
    (hE : FullRank E) : FullRank (mapGraph f.toEmbedding E) := by
  intro v
  obtain ⟨w, hw⟩ := hE (f.symm v)
  refine ⟨w.map f.toEmbedding, ?_⟩
  have h := w.valid_map f.toEmbedding E _ (mapGraph_mem_of_mem _ E)
    (f.symm v) hw
  simpa using h

theorem mapGraph_equiv_saturated_iff (f : V ≃ W) (E : Hypergraph V) :
    BergeSixStarSaturated (mapGraph f.toEmbedding E) ↔ BergeSixStarSaturated E := by
  constructor
  · intro h
    rw [← mapGraph_equiv_inverse f E]
    exact mapGraph_equiv_saturated f.symm _ h
  · exact mapGraph_equiv_saturated f E

theorem mapGraph_equiv_fullRank_iff (f : V ≃ W) (E : Hypergraph V) :
    FullRank (mapGraph f.toEmbedding E) ↔ FullRank E := by
  constructor
  · intro h
    rw [← mapGraph_equiv_inverse f E]
    exact mapGraph_equiv_fullRank f.symm _ h
  · exact mapGraph_equiv_fullRank f E

/-- All triples on six vertices. -/
def completeSix : Hypergraph (Fin 6) := Finset.univ.powersetCard 3

theorem completeSix_card : completeSix.card = 20 := by
  decide

theorem completeSix_saturated : BergeSixStarSaturated completeSix := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact (Finset.mem_powersetCard.mp he).2
  · apply free_of_covers completeSix (fun v => Finset.univ.erase v) (fun _ => ∅)
    · intro v
      simp
    · intro v e he hv u hu hne
      exact Or.inl (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  · intro e hc he
    exact False.elim (he (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩))

/-- A five-cycle in the link at v, with leaf i represented by its outgoing edge. -/
def completeSixCycle (v : Fin 6) : FiveWitness (Fin 6) where
  leaf i := ⟨(v.val + i.val + 1) % 6, by omega⟩
  edge i := {v, ⟨(v.val + i.val + 1) % 6, by omega⟩,
    ⟨(v.val + (i.val + 1) % 5 + 1) % 6, by omega⟩}

theorem completeSix_fullRank : FullRank completeSix := by
  have h : ∀ v : Fin 6, (completeSixCycle v).Valid completeSix v := by
    unfold FiveWitness.Valid Function.Injective
    decide
  intro v
  exact ⟨completeSixCycle v, h v⟩

/-- The sum of the old vertices and the next six, relabelled as Fin (6*(q+1)). -/
def sixStepEquiv (q : ℕ) : (Fin (6*q) ⊕ Fin 6) ≃ Fin (6*(q+1)) :=
  finSumFinEquiv.trans (Equiv.cast (congrArg Fin (show 6*q+6 = 6*(q+1) by omega)))

def padOne {q : ℕ} (E : Hypergraph (Fin (6*q))) :
    Hypergraph (Fin (6*(q+1))) :=
  mapGraph (sixStepEquiv q).toEmbedding (disjointUnion E completeSix)

theorem padOne_saturated {q : ℕ} (E : Hypergraph (Fin (6*q)))
    (hE : BergeSixStarSaturated E) : BergeSixStarSaturated (padOne E) :=
  mapGraph_equiv_saturated _ _ (disjointUnion_saturated E completeSix hE
    completeSix_saturated completeSix_fullRank)

theorem padOne_card {q : ℕ} (E : Hypergraph (Fin (6*q)))
    (hE : ThreeUniform E) : (padOne E).card = E.card + 20 := by
  unfold padOne
  rw [mapGraph_card, disjointUnion_card E completeSix hE, completeSix_card]

theorem padOne_fullRank {q : ℕ} (E : Hypergraph (Fin (6*q)))
    (hE : FullRank E) : FullRank (padOne E) :=
  mapGraph_equiv_fullRank _ _ (disjointUnion_fullRank E completeSix hE completeSix_fullRank)

/-- Append k complete six-vertex components by recursion. -/
def padBlocks {q : ℕ} (E : Hypergraph (Fin (6*q))) :
    (k : ℕ) → Hypergraph (Fin (6*(q+k)))
  | 0 => E
  | k+1 => padOne (padBlocks E k)

theorem padBlocks_saturated {q : ℕ} (E : Hypergraph (Fin (6*q)))
    (hE : BergeSixStarSaturated E) (k : ℕ) :
    BergeSixStarSaturated (padBlocks E k) := by
  induction k with
  | zero => exact hE
  | succ k ih => exact padOne_saturated _ ih

theorem padBlocks_card {q : ℕ} (E : Hypergraph (Fin (6*q)))
    (hE : BergeSixStarSaturated E) (k : ℕ) :
    (padBlocks E k).card = E.card + 20*k := by
  induction k with
  | zero => simp [padBlocks]
  | succ k ih =>
    rw [padBlocks, padOne_card _ (padBlocks_saturated E hE k).1, ih]
    omega

theorem padBlocks_fullRank {q : ℕ} (E : Hypergraph (Fin (6*q)))
    (hE : FullRank E) (k : ℕ) : FullRank (padBlocks E k) := by
  induction k with
  | zero => exact hE
  | succ k ih => exact padOne_fullRank _ ih

/-- Padding to an arbitrary larger multiple of six. The order inequality is the
only size hypothesis, and the base may have deficient vertices. -/
def padTo {q0 q : ℕ} (E : Hypergraph (Fin (6*q0))) (h : q0 ≤ q) :
    Hypergraph (Fin (6*q)) :=
  mapGraph (Equiv.cast (congrArg Fin (show 6*(q0+(q-q0)) = 6*q by omega))).toEmbedding
    (padBlocks E (q-q0))

theorem padTo_saturated {q0 q : ℕ} (E : Hypergraph (Fin (6*q0)))
    (h : q0 ≤ q) (hE : BergeSixStarSaturated E) :
    BergeSixStarSaturated (padTo E h) :=
  mapGraph_equiv_saturated _ _ (padBlocks_saturated E hE _)

theorem padTo_card {q0 q : ℕ} (E : Hypergraph (Fin (6*q0)))
    (h : q0 ≤ q) (hE : BergeSixStarSaturated E) :
    (padTo E h).card = E.card + 20*(q-q0) := by
  unfold padTo
  rw [mapGraph_card, padBlocks_card E hE]

theorem padTo_fullRank {q0 q : ℕ} (E : Hypergraph (Fin (6*q0)))
    (h : q0 ≤ q) (hE : FullRank E) : FullRank (padTo E h) :=
  mapGraph_equiv_fullRank _ _ (padBlocks_fullRank E hE _)

theorem exists_saturated_padding {q0 q : ℕ} (E : Hypergraph (Fin (6*q0)))
    (h : q0 ≤ q) (hE : BergeSixStarSaturated E) :
    ∃ F : Hypergraph (Fin (6*q)), BergeSixStarSaturated F ∧
      F.card = E.card + 20*(q-q0) ∧ (FullRank E → FullRank F) :=
  ⟨padTo E h, padTo_saturated E h hE, padTo_card E h hE, padTo_fullRank E h⟩

#print axioms completeSix_card
#print axioms completeSix_saturated
#print axioms completeSix_fullRank
#print axioms mapGraph_equiv_saturated_iff
#print axioms mapGraph_equiv_fullRank_iff
#print axioms exists_saturated_padding

end CampaignII.Berge.Padding
