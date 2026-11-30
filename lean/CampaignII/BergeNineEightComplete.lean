import CampaignII.BergeNineEightSpokeProfile
import CampaignII.BergeNineEightCover

/-! The maximum-degree-eight case at order nine has at most nineteen
edges. All crossing estimates are on literal incidence families. -/
namespace CampaignII.Berge
open Finset LocalObstruction Padding
open scoped BigOperators
namespace NineEight
open NineAnalytic
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem charge_three_partition (E : Hypergraph V) (v : V) :
    ((chargeA E v).filter (fun x => codegree E v x=3)).card+(chargeL E v).card=
      ((shadowNeighbors E v).filter (fun x => codegree E v x=3)).card := by
  classical
  have he : (chargeA E v).filter (fun x => codegree E v x=3) ∪ chargeL E v =
      (shadowNeighbors E v).filter (fun x => codegree E v x=3) := by
    ext x
    simp only [chargeA,chargeL,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨⟨hx,_⟩,h3⟩ | ⟨hx,h3,_,_⟩) <;> exact ⟨hx,h3⟩
    · rintro ⟨hx,h3⟩
      by_cases hd : degree E x≤5
      · exact Or.inl ⟨⟨hx,by omega,Or.inl hd⟩,h3⟩
      · by_cases hw : 6≤(shadowNeighbors E x).card
        · exact Or.inl ⟨⟨hx,by omega,Or.inr hw⟩,h3⟩
        · exact Or.inr ⟨hx,h3,by omega,by omega⟩
  have hd : Disjoint ((chargeA E v).filter (fun x => codegree E v x=3)) (chargeL E v) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [chargeA,chargeL,Finset.mem_filter] at hx hy
    omega
  rw [←he,Finset.card_union_of_disjoint hd]

theorem neighbor_charge_budget (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (v : V) (hN : (shadowNeighbors E v).card=5) (hmax : ∀ x,degree E x≤8)
    (hinner : ∀ x∈shadowNeighbors E v,(innerShadow E v x).card=codegree E v x+1) :
    (∑ x∈shadowNeighbors E v,degree E x)+
      2*(∑ x∈chargeA E v,crossingCount E (closedNeighbors E v) x)+
      2*(∑ x∈chargeB E v,oneCount E (univ \ closedNeighbors E v) x) ≤
      40+((chargeA E v).filter (fun x => codegree E v x=3)).card+3*(chargeB E v).card := by
  classical
  let N := shadowNeighbors E v
  let A := chargeA E v
  let B := chargeB E v
  let P := closedNeighbors E v
  let Q := univ \ P
  have hAN : A⊆N := Finset.filter_subset _ _
  have hBN : B⊆N := Finset.filter_subset _ _
  have hab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    change x∈chargeA E v at hx
    change x∈chargeB E v at hy
    simp only [chargeA,chargeB,Finset.mem_filter] at hx hy
    omega
  have hterm (x : V) (hx : x∈N) :
      degree E x+(if x∈A then 2*crossingCount E P x else 0)+
        (if x∈B then 2*oneCount E Q x else 0) ≤
      8+(if x∈A ∧ codegree E v x=3 then 1 else 0)+(if x∈B then 3 else 0) := by
    by_cases ha : x∈A
    · have hb : x∉B := fun h => (Finset.disjoint_left.mp hab) ha h
      have h := (Finset.mem_filter.mp ha).2
      have hc := charge_full_bound E hs v x hx h.1 (hinner x hx) h.2
      simp only [ha,hb,if_true,if_false, true_and, Nat.add_zero]
      exact hc
    · by_cases hb : x∈B
      · have h := (Finset.mem_filter.mp hb).2
        have hc := charge_special_bound E hs v x hx h (hinner x hx) (hmax x)
        simp only [ha,hb,if_true,if_false,false_and,Nat.add_zero]
        exact hc
      · simp only [ha,hb,if_true,if_false,false_and,Nat.add_zero]
        exact hmax x
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,
    ← Finset.sum_filter,← Finset.sum_filter,← Finset.sum_filter] at hsum
  have hAf : N.filter (fun x => x∈A)=A := by
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hAN]
  have hBf : N.filter (fun x => x∈B)=B := by
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hBN]
  have hA3 : N.filter (fun x => x∈A ∧ codegree E v x=3)=
      A.filter (fun x => codegree E v x=3) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hAN h.1,h⟩⟩
  rw [hAf,hBf,hA3,← Finset.mul_sum,← Finset.mul_sum] at hsum
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at hsum
  have hN' : N.card=5 := hN
  rw [hN'] at hsum
  change (∑ x∈N,degree E x)+2*(∑ x∈A,crossingCount E P x)+
      2*(∑ x∈B,oneCount E Q x)≤40+(A.filter (fun x => codegree E v x=3)).card+3*B.card
  omega

theorem profile_extra_budget (a b l : ℕ)
    (h : (b=0 ∧ a+l=4) ∨ (b=1 ∧ a+l=2)) :
    a+3*b+l.choose 2≤6 := by
  have hl : l≤4 := by omega
  have hc : l=0 ∨ l=1 ∨ l=2 ∨ l=3 ∨ l=4 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl <;> norm_num [Nat.choose] <;> omega

theorem normalized_degree_sum_bound (E : Hypergraph (Fin 9))
    (hs : BergeSixStarSaturated E) (t : Fin 3) (ht : t≠0)
    (hN : shadowNeighbors E 0=profileN) (hinc : incident E 0=profileSpokes t)
    (hmax : ∀ x,degree E x≤8) :
    (∑ x : Fin 9,degree E x)≤57 := by
  classical
  let v : Fin 9 := 0
  let N := shadowNeighbors E v
  let P := closedNeighbors E v
  let Q := univ \ P
  let A := chargeA E v
  let B := chargeB E v
  let L := chargeL E v
  obtain ⟨hcd,hinner,hmissing,hprofile⟩ := normalized_profile E t ht hN hinc
  have hN5 : N.card=5 := by change (shadowNeighbors E 0).card=5; rw [hN]; decide
  have hQ3 : Q.card=3 := by
    dsimp [Q,P,closedNeighbors]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_insert_of_not_mem (not_mem_own_shadow E v),hN5]
  have hp : (B.card=0 ∧ (N.filter (fun x => codegree E v x=3)).card=4) ∨
      (B.card=1 ∧ (N.filter (fun x => codegree E v x=3)).card=2) := hprofile
  have hB : B.card≤1 := by omega
  have hmissing' : ∀ w∈B,∀ x∈N,codegree E v x=3→w∉innerShadow E v x := by
    intro w hw x hx h3
    exact hmissing w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2 x hx h3
  obtain ⟨hL,hcover⟩ := crossing_cover E hs v hN5 hcd hinner hB hmissing'
  have hQ := exterior_budget E hs.1 P Q A B L rfl hQ3 hL hcover
  have hNbound := neighbor_charge_budget E hs v hN5 hmax hinner
  have hpart := charge_three_partition E v
  change (A.filter (fun x => codegree E v x=3)).card+L.card =
    (N.filter (fun x => codegree E v x=3)).card at hpart
  have hextra := profile_extra_budget (A.filter (fun x => codegree E v x=3)).card B.card L.card
    (by omega)
  change (∑ x∈N,degree E x)+2*(∑ x∈A,crossingCount E P x)+
      2*(∑ x∈B,oneCount E Q x) ≤
      40+(A.filter (fun x => codegree E v x=3)).card+3*B.card at hNbound
  have hsum : (∑ x∈N,degree E x)+degree E v+(∑ x∈Q,degree E x)=
      ∑ x : Fin 9,degree E x := by
    rw [add_comm (∑ x∈N,degree E x) (degree E v),← Finset.sum_insert (not_mem_own_shadow E v)]
    change (∑ x∈P,degree E x)+(∑ x∈Q,degree E x)=_
    rw [← Finset.sum_union (Finset.disjoint_sdiff : Disjoint P (univ \ P)),
      Finset.union_comm,Finset.sdiff_union_of_subset (Finset.subset_univ _)]
  have hv := hmax v
  omega

theorem degree_eight_impossible (E : Hypergraph (Fin 9))
    (hs : BergeSixStarSaturated E) (hm : 20≤E.card)
    (hmax : ∀ x,degree E x≤8) : ∀ x,degree E x≤7 := by
  intro v
  by_contra h
  have hv : degree E v=8 := by have := hmax v; omega
  obtain ⟨t,f,hfv,hg,hcard,hsh,hinc,hd,hcap,_,_⟩ :=
    high_center_root_normalized (by decide : 6≤9) E hs v (Or.inl hv)
      (fun x => by rw [hv]; exact hmax x)
  let G := mapGraph f.symm.toEmbedding E
  have h0 : degree G (rootVertex (by decide : 6≤9) 0)=8 := by
    have hf : f.symm v=rootVertex (by decide : 6≤9) 0 := by
      rw [←hfv,Equiv.symm_apply_apply]
    have hh := root_degree_map f.symm.toEmbedding E v
    change degree G (f.symm v)=degree E v at hh
    rwa [hf,hv] at hh
  have ht : t≠0 := by
    intro he
    rw [he] at hd
    change degree G (rootVertex (by decide : 6≤9) 0)=9 at hd
    omega
  have hGmax : ∀ x,degree G x≤8 := fun x => (hcap x).trans (by simp [rootCap,ht])
  have hsum := normalized_degree_sum_bound G hg t ht hsh hinc hGmax
  rw [degree_sum_eq_three_mul G hg.1,hcard] at hsum
  omega

end NineEight
end CampaignII.Berge
#print axioms CampaignII.Berge.NineEight.neighbor_charge_budget
#print axioms CampaignII.Berge.NineEight.normalized_degree_sum_bound
#print axioms CampaignII.Berge.NineEight.degree_eight_impossible
