import CampaignII.BergeSmallTargetBlockReduction
import Mathlib.Data.Fintype.Sum

/-! Extend partial vertex labelings to actual finite permutations. -/
namespace CampaignII.Berge.LocalObstruction
open Finset

/-- Any injective prefix of a labeling extends to an equivalence onto
a finset of the required cardinality. -/
theorem extend_prefix_labels {V : Type*} [DecidableEq V] {k l : ℕ}
    (hkl : k ≤ l) (P : Finset V) (hP : P.card = l)
    (fallback : V) (f : Fin k → V) (hf : Function.Injective f)
    (hm : ∀ i, f i ∈ P) :
    ∃ g : Fin l ≃ ↥P, ∀ i : Fin k, (g (Fin.castLE hkl i) : V) = f i := by
  classical
  let S : Finset (Fin l) := Finset.univ.filter (fun x => x.val < k)
  let F : Fin l → V := fun x => if h : x.val < k then f ⟨x.val,h⟩ else fallback
  have hcard : Fintype.card (Fin l) = P.card := by simpa using hP.symm
  have him : S.image F ⊆ P := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have h : x.val < k := (Finset.mem_filter.mp hx).2
    simp only [F, dif_pos h]
    exact hm _
  have hinj : Set.InjOn F (↑S : Set (Fin l)) := by
    intro x hx y hy he
    have hx' : x.val < k := (Finset.mem_filter.mp (show x ∈ S from hx)).2
    have hy' : y.val < k := (Finset.mem_filter.mp (show y ∈ S from hy)).2
    simp only [F,dif_pos hx',dif_pos hy'] at he
    exact Fin.ext (congrArg (fun i : Fin k => i.val) (hf he))
  obtain ⟨g,hg⟩ := Finset.exists_equiv_extend_of_card_eq hcard him hinj
  refine ⟨g,fun i => ?_⟩
  have hi : Fin.castLE hkl i ∈ S := by
    simp [S, i.isLt]
  rw [hg _ hi]
  change (if h : i.val < k then f ⟨i.val,h⟩ else fallback) = f i
  rw [dif_pos i.isLt]

/-- The first six labels can be assigned to any given six distinct
vertices by an actual ambient permutation. -/
theorem extend_six_labels {n : ℕ} (hn : 6 ≤ n) (P : Finset (Fin n))
    (g : Fin 6 ≃ ↥P) :
    ∃ f : Equiv.Perm (Fin n), ∀ i : Fin 6, f (Fin.castLE hn i) = (g i : Fin n) := by
  classical
  let F : Fin 6 → Fin n := fun i => g i
  have hF : Function.Injective F := fun i j h => g.injective (Subtype.ext h)
  obtain ⟨e,he⟩ := extend_prefix_labels hn (Finset.univ : Finset (Fin n))
    (by simp) (Fin.castLE hn 0) F hF (fun _ => Finset.mem_univ _)
  refine ⟨e.trans (Equiv.subtypeUnivEquiv (fun x => Finset.mem_univ x)),?_⟩
  exact he

/-- Extend an explicitly named prefix within a six-set and then to all
vertices. The image of the canonical six-set is exactly P. -/
theorem extend_named_root {n k : ℕ} (hn : 6 ≤ n) (hk : k ≤ 6)
    (P : Finset (Fin n)) (hP : P.card = 6) (v : Fin n)
    (F : Fin k → Fin n) (hF : Function.Injective F)
    (hm : ∀ i, F i ∈ P) :
    ∃ f : Equiv.Perm (Fin n),
      (∀ i : Fin k, f (Fin.castLE (hk.trans hn) i) = F i) ∧
      ((Finset.univ : Finset (Fin 6)).map (Fin.castLEEmb hn)).map f.toEmbedding = P := by
  classical
  obtain ⟨g,hg⟩ := extend_prefix_labels hk P hP v F hF hm
  obtain ⟨f,hf⟩ := extend_six_labels hn P g
  refine ⟨f,fun i => ?_,?_⟩
  · have h := hf (Fin.castLE hk i)
    rw [hg] at h
    exact h
  · ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
      change f (Fin.castLE hn i) ∈ P
      rw [hf]
      exact (g i).2
    · intro hx
      obtain ⟨i,hi⟩ := g.surjective ⟨x,hx⟩
      apply Finset.mem_map.mpr
      refine ⟨Fin.castLE hn i,Finset.mem_map_of_mem _ (Finset.mem_univ _),?_⟩
      change f (Fin.castLE hn i) = x
      rw [hf,hi]

end CampaignII.Berge.LocalObstruction
#print axioms CampaignII.Berge.LocalObstruction.extend_prefix_labels
#print axioms CampaignII.Berge.LocalObstruction.extend_six_labels
#print axioms CampaignII.Berge.LocalObstruction.extend_named_root
