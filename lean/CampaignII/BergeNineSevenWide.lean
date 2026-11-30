import CampaignII.BergeNineAnalyticHigh

/-! The order-nine, maximum-seven obstruction: a wide seven-center
would create a five-vertex block whose exterior incidence budget is too
small. The proof below counts crossing edges symbolically. -/
namespace CampaignII.Berge
open Finset
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

namespace NineSeven
open NineAnalytic

def cost (E : Hypergraph V) (x : V) : ℕ := 7-degree E x

theorem cost_sum (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=9) (hm : E.card=20)
    (hmax : ∀ x,degree E x≤7) :
    (∑ x : V,cost E x)=3 := by
  have h : (∑ x : V, (degree E x+cost E x))=∑ _x : V,(7:ℕ) :=
    Finset.sum_congr rfl (fun x _ => by unfold cost; have := hmax x; omega)
  rw [Finset.sum_add_distrib,degree_sum_eq_three_mul E hs.1,hm] at h
  simp [hn] at h
  omega

theorem regional_cost_identity (E : Hypergraph V) (F : Finset V)
    (hmax : ∀ x,degree E x≤7) :
    (∑ x∈F,degree E x)+(∑ x∈F,cost E x)=7*F.card := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _x∈F,(7:ℕ) := Finset.sum_congr rfl (fun x _ => by unfold cost; have := hmax x; omega)
    _ = _ := by simp [Nat.mul_comm]

theorem weak_card_le_one (E : Hypergraph V) (F : Finset V)
    (hc : (∑ x : V,cost E x)=3) :
    (F.filter (fun x => degree E x≤5)).card≤1 := by
  let J := F.filter (fun x => degree E x≤5)
  have h : 2*J.card≤∑ x∈J,cost E x := by
    calc
      _ = ∑ _x∈J,(2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun x hx => by
        have hh := (Finset.mem_filter.mp hx).2
        unfold cost
        omega)
  have hh := h.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ J) (fun _ _ _ => Nat.zero_le _))
  change J.card≤1
  omega

/-- A five-set containing a wide-seven core has all internal shadow
pairs. A narrow member therefore has at most one exterior neighbor. -/
theorem narrow_exterior_shadow (E : Hypergraph V) (F : Finset V)
    (hF : F.card=5) (x : V) (hx : x∈F)
    (hcore : F.erase x⊆shadowNeighbors E x)
    (hnarrow : (shadowNeighbors E x).card≤5) :
    (shadowNeighbors E x\F).card≤1 := by
  have hd : Disjoint (F.erase x) (shadowNeighbors E x\F) := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    exact (Finset.mem_sdiff.mp hy').2 (Finset.mem_erase.mp hy).2
  have h := Finset.card_le_card (Finset.union_subset hcore
    Finset.sdiff_subset : F.erase x∪(shadowNeighbors E x\F)⊆shadowNeighbors E x)
  rw [Finset.card_union_of_disjoint hd,Finset.card_erase_of_mem hx,hF] at h
  omega

/-- All three spokes to a member of the four-core are internal. -/
theorem wide_seven_core_spokes (E : Hypergraph V) (v : V)
    (S p : Finset V) (hlink : ((incident E v).image fun e => e.erase v)=S.powersetCard 2∪{p})
    (x z : V) (hx : x∈S) (hz : z∈S) (hne : x≠z) :
    ({v,x,z}:Finset V)∈E := by
  apply link_pair_lifts E v
  rw [hlink]
  exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr
    ⟨Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hz),
      Finset.card_eq_two.mpr ⟨x,z,hne,rfl⟩⟩)

/-- A strong-wide member of the five-set can leave it only through
a single exceptional triple with two exterior endpoints. -/
theorem wide_five_member_crossing (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (v : V) (S p : Finset V) (hS : S.card=4) (hd : Disjoint S p)
    (hN : shadowNeighbors E v=S∪p)
    (hlink : ((incident E v).image fun e => e.erase v)=S.powersetCard 2∪{p})
    (x : V) (hxF : x∈insert v S) (hx6 : 6≤degree E x)
    (hxwide : 6≤(shadowNeighbors E x).card) :
    crossingCount E (insert v S) x≤1 ∧
    ∀ e∈incident E x, ¬e⊆insert v S → Disjoint (e.erase x) (insert v S) := by
  classical
  let F := insert v S
  have hvS : v∉S := fun hv => not_mem_own_shadow E v (hN.symm ▸ Finset.mem_union_left p hv)
  have hF : F.card=5 := by dsimp [F]; rw [Finset.card_insert_of_not_mem hvS,hS]
  have finish (T q : Finset V) (L : Finset (Finset V))
      (hT : T=F.erase x) (hTd : Disjoint T q)
      (hLsub : L⊆T.powersetCard 2)
      (hL : ((incident E x).image fun e => e.erase x)=L∪{q}) :
      crossingCount E F x≤1 ∧ ∀ e∈incident E x,¬e⊆F→Disjoint (e.erase x) F := by
    have hsub : T⊆F := hT.symm ▸ Finset.erase_subset x F
    refine ⟨strong_wide_crossing_bound E F x hxF T q L hsub hLsub hL,?_⟩
    intro e he hout
    have hm := edge_erased_mem_link E x e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
    rw [hL] at hm
    rcases Finset.mem_union.mp hm with hm|hm
    · exfalso
      apply hout
      intro z hz
      by_cases hzx : z=x
      · exact hzx.symm ▸ hxF
      · exact hsub ((Finset.mem_powersetCard.mp (hLsub hm)).1 (Finset.mem_erase.mpr ⟨hzx,hz⟩))
    · have heq := Finset.mem_singleton.mp hm
      apply Finset.disjoint_left.mpr
      intro z hz hzF
      have hzT : z∈T := by
        rw [hT]
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hz).1,hzF⟩
      exact (Finset.disjoint_left.mp hTd) hzT (heq ▸ hz)
  by_cases hxv : x=v
  · subst x
    have heq : S=F.erase v := by simp [F,hvS]
    exact finish S p (S.powersetCard 2) heq hd subset_rfl hlink
  have hxS := (Finset.mem_insert.mp hxF).resolve_left hxv
  obtain ⟨T,q,L,hT4,hq2,hTq,hxN,hLsub,_,hL⟩ :=
    wide_link_six_seven E hs.1 hs.2.1 x hx6 hxwide
  have h3 : 3≤codegree E v x := by
    have h := codegree_ge_of_thirds E v x (Ne.symm hxv) (S.erase x)
      (fun hv => hvS (Finset.mem_erase.mp hv).2) (Finset.not_mem_erase x S)
      (fun z hz => wide_seven_core_spokes E v S p hlink x z hxS
        (Finset.mem_erase.mp hz).2 (Ne.symm (Finset.mem_erase.mp hz).1))
    rw [Finset.card_erase_of_mem hxS,hS] at h
    exact h
  have hvT : v∈T := by
    have hxsh : x∈shadowNeighbors E v := hN.symm ▸ Finset.mem_union_left p hxS
    have hvsh := (shadow_symmetric E v x).mp hxsh
    rcases Finset.mem_union.mp (hxN ▸ hvsh) with hh|hh
    · exact hh
    · have h1 := wide_link_pair_codegree_one E x T q L hTq hxN hLsub hL v hh
      rw [codegree_symm] at h1
      omega
  have hsub : F.erase x⊆T := by
    intro z hz
    obtain ⟨hne,hzF⟩ := Finset.mem_erase.mp hz
    rcases Finset.mem_insert.mp hzF with he|hzS
    · exact he.symm ▸ hvT
    · have he := wide_seven_core_spokes E v S p hlink x z hxS hzS (Ne.symm hne)
      have hm := edge_erased_mem_link E x _ he (by simp)
      rw [hL] at hm
      have hzM : z∈({v,x,z}:Finset V).erase x := Finset.mem_erase.mpr ⟨hne,by simp⟩
      have hvM : v∈({v,x,z}:Finset V).erase x := Finset.mem_erase.mpr ⟨Ne.symm hxv,by simp⟩
      rcases Finset.mem_union.mp hm with ha|ha
      · exact (Finset.mem_powersetCard.mp (hLsub ha)).1 hzM
      · exact False.elim ((Finset.disjoint_left.mp hTq) hvT ((Finset.mem_singleton.mp ha) ▸ hvM))
  have heq : F.erase x=T := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_erase_of_mem hxF,hF,hT4])
  exact finish T q L heq.symm hTq hLsub hL

/-- Each weak member has at most two crossing edges, since three
distinct spokes to the wide center are internal. -/
theorem weak_five_member_crossing (E : Hypergraph V) (v : V)
    (S p : Finset V) (hS : S.card=4) (hd : Disjoint S p)
    (hN : shadowNeighbors E v=S∪p)
    (hlink : ((incident E v).image fun e => e.erase v)=S.powersetCard 2∪{p})
    (x : V) (hx : x∈S) (hx5 : degree E x≤5) :
    crossingCount E (insert v S) x≤2 := by
  classical
  let F := insert v S
  have hvS : v∉S := fun hv => not_mem_own_shadow E v (hN.symm ▸ Finset.mem_union_left p hv)
  have hxv : x≠v := fun he => hvS (he ▸ hx)
  have h3 : 3≤codegree E v x := by
    have h := codegree_ge_of_thirds E v x (Ne.symm hxv) (S.erase x)
      (fun hv => hvS (Finset.mem_erase.mp hv).2) (Finset.not_mem_erase x S)
      (fun z hz => wide_seven_core_spokes E v S p hlink x z hx
        (Finset.mem_erase.mp hz).2 (Ne.symm (Finset.mem_erase.mp hz).1))
    rw [Finset.card_erase_of_mem hx,hS] at h
    exact h
  let A := (incident E x).filter (fun e => ¬e⊆F)
  let B := (incident E x).filter (fun e => v∈e)
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e heA heB
    obtain ⟨heI,hve⟩ := Finset.mem_filter.mp heB
    obtain ⟨he,hxe⟩ := Finset.mem_filter.mp heI
    have hm := edge_erased_mem_link E v e he hve
    rw [hlink] at hm
    rcases Finset.mem_union.mp hm with hm|hm
    · apply (Finset.mem_filter.mp heA).2
      intro z hz
      by_cases h : z=v
      · exact Finset.mem_insert.mpr (Or.inl h)
      · exact Finset.mem_insert_of_mem ((Finset.mem_powersetCard.mp hm).1
          (Finset.mem_erase.mpr ⟨h,hz⟩))
    · exact (Finset.disjoint_left.mp hd) hx
        ((Finset.mem_singleton.mp hm) ▸ Finset.mem_erase.mpr ⟨hxv,hxe⟩)
  have hc := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) : A∪B⊆incident E x)
  rw [Finset.card_union_of_disjoint hAB] at hc
  change crossingCount E F x+codegree E x v≤degree E x at hc
  rw [codegree_symm] at hc
  change crossingCount E F x≤2
  omega

/-- The literal degree-seven wide-center branch is impossible at
order nine, twenty edges, and maximum degree seven. -/
theorem wide_seven_impossible (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : Fintype.card V=9) (hm : E.card=20) (hmax : ∀ x,degree E x≤7)
    (v : V) (hv7 : degree E v=7) (hvwide : 6≤(shadowNeighbors E v).card) :
    False := by
  classical
  obtain ⟨S,p,hS,hp,hd,hN,hlink⟩ := degree_seven_wide_link_structure E hs.1 hs.2.1 v hv7 hvwide
  let F := insert v S
  let Q := univ \ F
  have hvS : v∉S := fun hv => not_mem_own_shadow E v (hN.symm ▸ Finset.mem_union_left p hv)
  have hF : F.card=5 := by dsimp [F]; rw [Finset.card_insert_of_not_mem hvS,hS]
  have hQ : Q.card=4 := by
    dsimp [Q]
    rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ,hn,hF]
  have hcore (x : V) (hx : x∈F) : F.erase x⊆shadowNeighbors E x := by
    intro z hz
    obtain ⟨hzx,hzF⟩ := Finset.mem_erase.mp hz
    rcases Finset.mem_insert.mp hx with h|hxS
    · subst x
      have hzS := (Finset.mem_insert.mp hzF).resolve_left hzx
      exact hN.symm ▸ Finset.mem_union_left p hzS
    · rcases Finset.mem_insert.mp hzF with h|hzS
      · subst z
        exact (shadow_symmetric E v x).mp (hN.symm ▸ Finset.mem_union_left p hxS)
      · exact shadow_of_edge E _ (wide_seven_core_spokes E v S p hlink x z hxS hzS (Ne.symm hzx))
          x z (by simp) (by simp) hzx
  let W := F.filter (fun x => 6≤degree E x ∧ 6≤(shadowNeighbors E x).card)
  let J := F.filter (fun x => degree E x≤5)
  have hWpos : 0<W.card := Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self _ _,by omega,hvwide⟩⟩
  have hWJ : Disjoint W J := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have h1 := (Finset.mem_filter.mp hx).2.1
    have h2 := (Finset.mem_filter.mp hy).2
    omega
  have hWJcard : W.card+J.card≤5 := by
    have hc := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) : W∪J⊆F)
    rw [Finset.card_union_of_disjoint hWJ,hF] at hc
    exact hc
  have hcost := cost_sum E hs hn hm hmax
  have hJ : J.card≤1 := weak_card_le_one E F hcost
  have hWcross (x : V) (hx : x∈W) : crossingCount E F x≤1 ∧
      ∀ e∈incident E x,¬e⊆F→Disjoint (e.erase x) F := by
    obtain ⟨hxF,hx6,hxw⟩ := Finset.mem_filter.mp hx
    exact wide_five_member_crossing E hs v S p hS hd hN hlink x hxF hx6 hxw
  have hJcross (x : V) (hx : x∈J) : crossingCount E F x≤2 := by
    obtain ⟨hxF,hx5⟩ := Finset.mem_filter.mp hx
    have hxS := (Finset.mem_insert.mp hxF).resolve_left (fun he => by rw [he,hv7] at hx5; omega)
    exact weak_five_member_crossing E v S p hS hd hN hlink x hxS hx5
  have hnar (x : V) (hx : x∈F) (hxW : x∉W) (hxJ : x∉J) :
      (shadowNeighbors E x\F).card≤1 := by
    have hx6 : 6≤degree E x := by
      by_contra h
      exact hxJ (Finset.mem_filter.mpr ⟨hx,by omega⟩)
    have hn : (shadowNeighbors E x).card≤5 := by
      by_contra h
      exact hxW (Finset.mem_filter.mpr ⟨hx,hx6,by omega⟩)
    exact narrow_exterior_shadow E F hF x hx (hcore x hx) hn
  have hsplit (e : Finset V) : (e∩F)∪(e∩Q)=e := by
    ext x
    by_cases hx : x∈F <;> simp [Q,hx]
  have hdis (e : Finset V) : Disjoint (e∩F) (e∩Q) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).2 (Finset.mem_inter.mp hx).2
  have hcards (e : Finset V) (he : e∈E) : (e∩F).card+(e∩Q).card=3 := by
    rw [← Finset.card_union_of_disjoint (hdis e),hsplit,hs.1 e he]
  let X1 := E.filter (fun e => (e∩Q).card=2)
  let X2 := E.filter (fun e => (e∩Q).card=1)
  let T := E.filter (fun e => e⊆Q)
  have hT : T.card≤4 := by
    have hc := Finset.card_le_card (show T⊆Q.powersetCard 3 from fun e he =>
      Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp he).2,hs.1 e (Finset.mem_filter.mp he).1⟩)
    rw [Finset.card_powersetCard,hQ] at hc
    exact hc
  have hout (e : Finset V) (he : (e∩Q).card>0) : ¬e⊆F := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp he
    exact fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2 (h (Finset.mem_inter.mp hx).1)
  have hX1cover : X1⊆(W∪J).biUnion (fun x => (incident E x).filter (fun e => ¬e⊆F)) := by
    intro e he
    obtain ⟨heE,hc⟩ := Finset.mem_filter.mp he
    have hh := hcards e heE
    have hpos : 0<(e∩F).card := by omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos
    obtain ⟨hxe,hxF⟩ := Finset.mem_inter.mp hx
    have hxWJ : x∈W∪J := by
      by_contra h
      have hnar' := hnar x hxF (fun hw => h (Finset.mem_union_left _ hw))
        (fun hj => h (Finset.mem_union_right _ hj))
      have hsub : e∩Q⊆shadowNeighbors E x\F := by
        intro y hy
        obtain ⟨hye,hyQ⟩ := Finset.mem_inter.mp hy
        have hyF := (Finset.mem_sdiff.mp hyQ).2
        have hyne : y≠x := fun h => hyF (h.symm ▸ hxF)
        exact Finset.mem_sdiff.mpr ⟨shadow_of_edge E e heE x y hxe hye hyne,hyF⟩
      have hle := Finset.card_le_card hsub
      omega
    exact Finset.mem_biUnion.mpr ⟨x,hxWJ,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨heE,hxe⟩,hout e (by omega)⟩⟩
  have hX1 : X1.card≤W.card+2*J.card := by
    calc
      _ ≤ ((W∪J).biUnion (fun x => (incident E x).filter (fun e => ¬e⊆F))).card :=
        Finset.card_le_card hX1cover
      _ ≤ ∑ x∈W∪J,crossingCount E F x := Finset.card_biUnion_le
      _ = (∑ x∈W,crossingCount E F x)+(∑ x∈J,crossingCount E F x) := Finset.sum_union hWJ
      _ ≤ (∑ _x∈W,(1:ℕ))+(∑ _x∈J,(2:ℕ)) := Nat.add_le_add
        (Finset.sum_le_sum (fun x hx => (hWcross x hx).1)) (Finset.sum_le_sum hJcross)
      _ = _ := by simp [Nat.mul_comm]
  have hpair (e : Finset V) (he : e∈X2) : e∩F⊆F\W := by
    obtain ⟨heE,hc⟩ := Finset.mem_filter.mp he
    have h2 := hcards e heE
    intro x hx
    obtain ⟨hxe,hxF⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_sdiff.mpr ⟨hxF,?_⟩
    intro hxW
    have hno := (hWcross x hxW).2 e (Finset.mem_filter.mpr ⟨heE,hxe⟩) (hout e (by omega))
    have hsub : e∩F⊆{x} := by
      intro z hz
      by_cases h : z=x
      · exact Finset.mem_singleton.mpr h
      · exact False.elim ((Finset.disjoint_left.mp hno)
          (Finset.mem_erase.mpr ⟨h,(Finset.mem_inter.mp hz).1⟩) (Finset.mem_inter.mp hz).2)
    have hl := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hl
    omega
  have hinj : Set.InjOn (fun e : Finset V => e∩F) (↑X2 : Set (Finset V)) := by
    intro e he f hf heq
    change e∩F=f∩F at heq
    have he' : e∈X2 := he
    have hf' : f∈X2 := hf
    obtain ⟨heE,hec⟩ := Finset.mem_filter.mp he'
    obtain ⟨hfE,hfc⟩ := Finset.mem_filter.mp hf'
    have h2 := hcards e heE
    have hnsub : ¬e∩F⊆J := by
      intro hh
      have hc := Finset.card_le_card hh
      omega
    obtain ⟨x,hxe,hxJ⟩ := Finset.not_subset.mp hnsub
    have hxF := (Finset.mem_inter.mp hxe).2
    have hxW := (Finset.mem_sdiff.mp (hpair e he' hxe)).2
    have hxnar := hnar x hxF hxW hxJ
    have hsub (g : Finset V) (hg : g∈E) (hxg : x∈g) :
        g∩Q⊆shadowNeighbors E x\F := by
      intro y hy
      obtain ⟨hyg,hyQ⟩ := Finset.mem_inter.mp hy
      have hyF := (Finset.mem_sdiff.mp hyQ).2
      have hne : y≠x := fun he => hyF (he.symm ▸ hxF)
      exact Finset.mem_sdiff.mpr ⟨shadow_of_edge E g hg x y hxg hyg hne,hyF⟩
    have heq1 : e∩Q=shadowNeighbors E x\F :=
      Finset.eq_of_subset_of_card_le (hsub e heE (Finset.mem_inter.mp hxe).1) (by omega)
    have hxf : x∈f∩F := heq ▸ hxe
    have heq2 : f∩Q=shadowNeighbors E x\F :=
      Finset.eq_of_subset_of_card_le (hsub f hfE (Finset.mem_inter.mp hxf).1) (by omega)
    calc
      e = (e∩F)∪(e∩Q) := (hsplit e).symm
      _ = (f∩F)∪(f∩Q) := by rw [heq,heq1,heq2]
      _ = f := hsplit f
  have hX2 : X2.card≤(5-W.card).choose 2 := by
    have hsub : X2.image (fun e => e∩F)⊆(F\W).powersetCard 2 := by
      intro r hr
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
      have h := hcards e (Finset.mem_filter.mp he).1
      have hc := (Finset.mem_filter.mp he).2
      exact Finset.mem_powersetCard.mpr ⟨hpair e he,by omega⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj,Finset.card_powersetCard,
      Finset.card_sdiff (Finset.filter_subset _ _),hF] at hc
    exact hc
  have hupper : (∑ x∈Q,degree E x)≤12+(5-W.card).choose 2+2*W.card+4*J.card := by
    have hterm (e : Finset V) (he : e∈E) :
        (e∩Q).card≤(if e⊆Q then 3 else 0)+(if (e∩Q).card=2 then 2 else 0)+
          (if (e∩Q).card=1 then 1 else 0) := by
      have h := hcards e he
      by_cases hq3 : (e∩Q).card=3
      · have heq : e∩Q=e := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hq3,hs.1 e he])
        have hsub : e⊆Q := by rw [← heq]; exact Finset.inter_subset_right
        simp [hsub,hq3]
      · split <;> split <;> split <;> omega
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
      ← Finset.sum_filter] at h
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,mul_one] at h
    change (∑ e∈E,(e∩Q).card)≤T.card*3+X1.card*2+X2.card at h
    rw [regional_degree_sum]
    omega
  have hlow : 25+2*J.card≤∑ x∈Q,degree E x := by
    have hJsum : 2*J.card≤∑ x∈J,cost E x := by
      calc
        _ = ∑ _x∈J,(2:ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := Finset.sum_le_sum (fun x hx => by
          have := (Finset.mem_filter.mp hx).2
          unfold cost
          omega)
    have hJQ : Disjoint J Q := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mp hx).1
    have hsum := TenAnalytic.disjoint_region_sum_le (cost E) J Q hJQ
    have hident := regional_cost_identity E Q hmax
    rw [hQ] at hident
    omega
  have hwcases : W.card=1 ∨ W.card=2 ∨ W.card=3 ∨ W.card=4 ∨ W.card=5 := by omega
  rcases hwcases with hw|hw|hw|hw|hw <;> rw [hw] at hupper hWJcard <;>
    norm_num [Nat.choose] at hupper <;> omega

end NineSeven
end CampaignII.Berge
#print axioms CampaignII.Berge.NineSeven.wide_five_member_crossing
#print axioms CampaignII.Berge.NineSeven.weak_five_member_crossing
#print axioms CampaignII.Berge.NineSeven.wide_seven_impossible
