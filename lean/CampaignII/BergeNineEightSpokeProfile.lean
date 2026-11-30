import CampaignII.BergeNineEightCharges

/-! Finite arithmetic on the two canonical eight-edge spokes, not an
enumeration of nine-vertex hypergraphs. -/
namespace CampaignII.Berge
open Finset LocalObstruction
namespace NineEight
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

def profileN : Finset (Fin 9) := rootNeighbors (by decide : 6≤9)
def profileSpokes (t : Fin 3) : Hypergraph (Fin 9) := rootSpokes (by decide : 6≤9) t
def profileCode (t : Fin 3) (x : Fin 9) : ℕ :=
  ((profileSpokes t).filter (fun e => x∈e)).card
def profileInner (t : Fin 3) (x : Fin 9) : Finset (Fin 9) :=
  shadowNeighbors (profileSpokes t) x

theorem profile_data :
    ∀ t : Fin 3, t≠0 →
    (∀ x∈profileN, 2≤profileCode t x ∧ profileCode t x≤4) ∧
    (∀ x∈profileN, (profileInner t x).card=profileCode t x+1) ∧
    (∀ w∈profileN, profileCode t w=2 →
      ∀ x∈profileN, profileCode t x=3 → w∉profileInner t x) ∧
    (((profileN.filter (fun x => profileCode t x=2)).card=0 ∧
      (profileN.filter (fun x => profileCode t x=3)).card=4) ∨
      ((profileN.filter (fun x => profileCode t x=2)).card=1 ∧
      (profileN.filter (fun x => profileCode t x=3 )).card=2)) := by
  intro t ht
  fin_cases t
  · exact False.elim (ht rfl)
  all_goals
    refine ⟨?_,?_,?_,?_⟩
    · intro x; fin_cases x <;> decide
    · intro x; fin_cases x <;> decide
    · intro w; fin_cases w <;> decide
    · decide

theorem normalized_profile (E : Hypergraph (Fin 9)) (t : Fin 3) (ht : t≠0)
    (hN : shadowNeighbors E 0=profileN)
    (hinc : incident E 0=profileSpokes t) :
    (∀ x∈shadowNeighbors E 0, 2≤codegree E 0 x ∧ codegree E 0 x≤4) ∧
    (∀ x∈shadowNeighbors E 0, (innerShadow E 0 x).card=codegree E 0 x+1) ∧
    (∀ w∈shadowNeighbors E 0, codegree E 0 w=2 →
      ∀ x∈shadowNeighbors E 0, codegree E 0 x=3 → w∉innerShadow E 0 x) ∧
    ((((shadowNeighbors E 0).filter (fun x => codegree E 0 x=2)).card=0 ∧
      ((shadowNeighbors E 0).filter (fun x => codegree E 0 x=3)).card=4) ∨
      (((shadowNeighbors E 0).filter (fun x => codegree E 0 x=2)).card=1 ∧
      ((shadowNeighbors E 0).filter (fun x => codegree E 0 x=3)).card=2)) := by
  have hc (x : Fin 9) : codegree E 0 x=profileCode t x := by
    unfold codegree profileCode
    rw [hinc]
  have hi (x : Fin 9) : innerShadow E 0 x=profileInner t x := by
    unfold innerShadow profileInner
    rw [hinc]
  simpa only [hN,hc,hi] using profile_data t ht

end NineEight
end CampaignII.Berge
#print axioms CampaignII.Berge.NineEight.profile_data
#print axioms CampaignII.Berge.NineEight.normalized_profile
