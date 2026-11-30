import CampaignII.BergePositiveBridge
import CampaignII.BergeBlockCertificate
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange

/-! Linear five-regular active graphs, a sparse full-rank padding summand,
and the bridge from an active graph to a bottom-residue seed. -/

namespace CampaignII.Berge.Positive

open Padding BlockCertificate Finset

section Linear

variable {V : Type*} [DecidableEq V]

def localIncident (E : Hypergraph V) (v : V) : Hypergraph V :=
  E.filter fun e => v ∈ e

/-- The degree-five linear case needs no precomputed five- or six-witness table. -/
theorem fullRank_of_linear_five (E : Hypergraph V) (hu : ThreeUniform E)
    (hU : CrossUnique E (id : V → V))
    (hd : ∀ v, (localIncident E v).card = 5) : FullRank E := by
  classical
  intro v
  let I := localIncident E v
  let f : Fin 5 ≃ I := (Finset.equivFinOfCardEq (hd v)).symm
  let edge : Fin 5 → Finset V := fun i => (f i).val
  have hei (i : Fin 5) : edge i ∈ E ∧ v ∈ edge i := by
    exact Finset.mem_filter.mp (f i).property
  have hleaf (i : Fin 5) : ∃ u ∈ edge i, u ≠ v := by
    have hc := hu _ (hei i).1
    have hp : 0 < ((edge i).erase v).card := by
      rw [Finset.card_erase_of_mem (hei i).2, hc]
      decide
    obtain ⟨u, hu'⟩ := Finset.card_pos.mp hp
    exact ⟨u, (Finset.mem_erase.mp hu').2, (Finset.mem_erase.mp hu').1⟩
  let leaf : Fin 5 → V := fun i => Classical.choose (hleaf i)
  have hli (i : Fin 5) : leaf i ∈ edge i ∧ leaf i ≠ v :=
    Classical.choose_spec (hleaf i)
  have hE : Function.Injective edge := by
    intro i j h
    exact f.injective (Subtype.ext h)
  refine ⟨⟨leaf,edge⟩, ?_, hE, ?_⟩
  · intro i j hij
    change leaf i = leaf j at hij
    apply hE
    apply hU v (leaf i) (Ne.symm (hli i).2) (edge i)
      (hei i).1 (hei i).2 (hli i).1 (edge j) (hei j).1 (hei j).2
    rw [hij]
    exact (hli j).1
  · intro i
    exact ⟨(hli i).2, (hei i).1, (hei i).2, (hli i).1⟩

theorem saturated_fullRank_of_linear_five (E : Hypergraph V)
    (hu : ThreeUniform E) (hU : CrossUnique E (id : V → V))
    (hd : ∀ v, (localIncident E v).card = 5) :
    BergeSixStarSaturated E ∧ FullRank E := by
  have hR := fullRank_of_linear_five E hu hU hd
  have hf : ¬ HasBergeSixStar E := by
    apply free_of_covers E (fun _ => ∅) (localIncident E)
    · intro v
      simp [hd v]
    · intro v e he hv u hu' hne
      exact Or.inr (Finset.mem_filter.mpr ⟨he,hv⟩)
  exact ⟨saturated_linear_fullRank E hu hf hR hU,hR⟩

/-- Small finite lists are checked by bounded list traversals rather than
enumeration of all potential hyperedges or six-star witnesses. -/
def listUniform (L : List (Finset V)) : Bool :=
  L.all fun e => decide (e.card = 3)

def listLinear (L : List (Finset V)) : Bool :=
  L.all fun e => L.all fun f => decide (e = f ∨ (e ∩ f).card ≤ 1)

theorem listUniform_sound (L : List (Finset V))
    (h : listUniform L = true) : ThreeUniform L.toFinset := by
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp h e (List.mem_toFinset.mp he))

theorem listLinear_sound (L : List (Finset V))
    (h : listLinear L = true) : CrossUnique L.toFinset (id : V → V) := by
  intro v u hvu e he hv he' f hf hv' hf'
  have hc : e = f ∨ (e ∩ f).card ≤ 1 := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h e (List.mem_toFinset.mp he))
      f (List.mem_toFinset.mp hf))
  rcases hc with hc | hc
  · exact hc
  · have hsub : ({v,u} : Finset V) ⊆ e ∩ f := by
      intro w hw
      rcases Finset.mem_insert.mp hw with h | h
      · subst w
        exact Finset.mem_inter.mpr ⟨hv,hv'⟩
      · have hh := Finset.mem_singleton.mp h
        subst w
        exact Finset.mem_inter.mpr ⟨he',hf'⟩
    have hh := Finset.card_le_card hsub
    have hne : v ≠ u := hvu
    simp [hne] at hh
    omega

end Linear

def listFive {n : ℕ} (L : List (Finset (Fin n))) : Bool :=
  (List.finRange n).all fun v => decide ((localIncident L.toFinset v).card = 5)

theorem listFive_sound {n : ℕ} (L : List (Finset (Fin n)))
    (h : listFive L = true) : ∀ v, (localIncident L.toFinset v).card = 5 := by
  intro v
  exact of_decide_eq_true (List.all_eq_true.mp h v (List.mem_finRange v))

theorem checked_linear_five {n : ℕ} (L : List (Finset (Fin n)))
    (hu : listUniform L = true) (hl : listLinear L = true)
    (hf : listFive L = true) :
    BergeSixStarSaturated L.toFinset ∧ FullRank L.toFinset :=
  saturated_fullRank_of_linear_five L.toFinset (listUniform_sound L hu)
    (listLinear_sound L hl) (listFive_sound L hf)

/-- The isolated complete three-vertex graph supplies the bottom deficit
of four from the degree-five baseline. -/
def completeThree : Hypergraph (Fin 3) := Finset.univ.powersetCard 3

theorem completeThree_card : completeThree.card = 1 := by decide

theorem completeThree_saturated : BergeSixStarSaturated completeThree := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact (Finset.mem_powersetCard.mp he).2
  · apply free_of_covers completeThree (fun v => Finset.univ.erase v) (fun _ => ∅)
    · intro v
      simp
    · intro v e he hv u hu hne
      exact Or.inl (Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩)
  · intro e hc he
    exact False.elim (he (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hc⟩))

/-- Every saturated full-rank active graph of the indicated edge count
becomes a bottom seed by adjoining the isolated triple. -/
theorem bottom_from_active {q b : ℕ} (hq : 1 ≤ q)
    (E : Hypergraph (Fin (6*q-3))) (hs : BergeSixStarSaturated E)
    (hR : FullRank E) (hc : E.card = 10*q-5+b) : Bottom q b := by
  let f : (Fin 3 ⊕ Fin (6*q-3)) ≃ Fin (6*q) :=
    finSumFinEquiv.trans (Equiv.cast (congrArg Fin (show 3+(6*q-3)=6*q by omega)))
  refine ⟨mapGraph f.toEmbedding (disjointUnion completeThree E), ?_, ?_⟩
  · exact mapGraph_equiv_saturated f _ (disjointUnion_saturated
      completeThree E completeThree_saturated hs hR)
  · rw [mapGraph_card, disjointUnion_card completeThree E completeThree_saturated.1,
      completeThree_card, hc]
    omega

set_option maxRecDepth 10000

/-- Cyclic STS(13) with point zero removed, relabelled on Fin 12. -/
def sparseTwelve : List (Finset (Fin 12)) := [{0, 1, 4}, {0, 2, 7}, {0, 5, 11}, {0, 6, 8}, {0, 9, 10}, {1, 2, 5}, {1, 3, 8}, {1, 7, 9}, {1, 10, 11}, {2, 3, 6}, {2, 4, 9}, {2, 8, 10}, {3, 4, 7}, {3, 5, 10}, {3, 9, 11}, {4, 5, 8}, {4, 6, 11}, {5, 6, 9}, {6, 7, 10}, {7, 8, 11}]

theorem sparseTwelve_verified : BergeSixStarSaturated sparseTwelve.toFinset ∧
    FullRank sparseTwelve.toFinset :=
  checked_linear_five sparseTwelve (by decide) (by decide) (by decide)

theorem sparsePadSeed : SparsePadSeed :=
  ⟨sparseTwelve.toFinset, sparseTwelve_verified.1, sparseTwelve_verified.2, by decide⟩

/-- The two degree-five tripartite shift constructions for residue zero. -/
def active15 : List (Finset (Fin 15)) := [{0, 5, 10}, {0, 6, 12}, {0, 7, 14}, {0, 8, 11}, {0, 9, 13}, {1, 6, 11}, {1, 7, 13}, {1, 8, 10}, {1, 9, 12}, {1, 5, 14}, {2, 7, 12}, {2, 8, 14}, {2, 9, 11}, {2, 5, 13}, {2, 6, 10}, {3, 8, 13}, {3, 9, 10}, {3, 5, 12}, {3, 6, 14}, {3, 7, 11}, {4, 9, 14}, {4, 5, 11}, {4, 6, 13}, {4, 7, 10}, {4, 8, 12}]

def active21 : List (Finset (Fin 21)) := [{0, 7, 14}, {0, 8, 16}, {0, 9, 18}, {0, 10, 20}, {0, 11, 15}, {1, 8, 15}, {1, 9, 17}, {1, 10, 19}, {1, 11, 14}, {1, 12, 16}, {2, 9, 16}, {2, 10, 18}, {2, 11, 20}, {2, 12, 15}, {2, 13, 17}, {3, 10, 17}, {3, 11, 19}, {3, 12, 14}, {3, 13, 16}, {3, 7, 18}, {4, 11, 18}, {4, 12, 20}, {4, 13, 15}, {4, 7, 17}, {4, 8, 19}, {5, 12, 19}, {5, 13, 14}, {5, 7, 16}, {5, 8, 18}, {5, 9, 20}, {6, 13, 20}, {6, 7, 15}, {6, 8, 17}, {6, 9, 19}, {6, 10, 14}]

theorem active15_verified : BergeSixStarSaturated active15.toFinset ∧
    FullRank active15.toFinset :=
  checked_linear_five active15 (by decide) (by decide) (by decide)

theorem active21_verified : BergeSixStarSaturated active21.toFinset ∧
    FullRank active21.toFinset :=
  checked_linear_five active21 (by decide) (by decide) (by decide)

theorem bottom_zero_three : Bottom 3 0 :=
  bottom_from_active (q:=3) (b:=0) (by decide) active15.toFinset
    active15_verified.1 active15_verified.2 (by decide)

theorem bottom_zero_four : Bottom 4 0 :=
  bottom_from_active (q:=4) (b:=0) (by decide) active21.toFinset
    active21_verified.1 active21_verified.2 (by decide)

theorem bottom_zero_all {q : ℕ} (hq : 3 ≤ q) : Bottom q 0 := by
  have hstep (k : ℕ) : Bottom (3+k) 0 ∧ Bottom (3+k+1) 0 := by
    induction k with
    | zero => exact ⟨bottom_zero_three, bottom_zero_four⟩
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using ih.2
      · have hp := bottom_add_sparse (q:=3+k) (b:=0) (by omega) ih.1 sparsePadSeed
        rw [show 3+k+2=3+(k+1)+1 by omega] at hp
        exact hp
  have h := (hstep (q-3)).1
  rw [show 3+(q-3)=q by omega] at h
  exact h

#print axioms saturated_fullRank_of_linear_five
#print axioms checked_linear_five
#print axioms bottom_from_active
#print axioms sparsePadSeed
#print axioms bottom_zero_all

end CampaignII.Berge.Positive
