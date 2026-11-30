import CampaignII.BergeDeficitSevenEdges
import CampaignII.BergePadding
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-! Explicit vertex relabeling for the literal deficit-seven residual.
The label hypergraph has cores 0–3 and 6–9, ports 4,5 and 10,11,
and its sole port triple is {4,10,11}. -/
namespace CampaignII.Berge.Padding
open Finset CampaignII.Berge

private theorem partition_embedding {A B I : Type*}
    [DecidableEq A] [DecidableEq B] (S : I → Finset A) (T : I → Finset B)
    (hcover : ∀ x : A, ∃ i, x ∈ S i)
    (hS : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (hc : ∀ i, (S i).card = (T i).card) :
    ∃ f : A ↪ B, ∀ i, (S i).map f = T i := by
  classical
  let idx (x : A) : I := Classical.choose (hcover x)
  have hx (x : A) : x ∈ S (idx x) := Classical.choose_spec (hcover x)
  let e (i : I) : ↥(S i) ≃ ↥(T i) := Finset.equivOfCardEq (hc i)
  let f (x : A) : B := (e (idx x) ⟨x,hx x⟩).val
  have hf (x : A) : f x ∈ T (idx x) := (e (idx x) ⟨x,hx x⟩).property
  have hi (x : A) (i : I) (hm : x ∈ S i) : idx x = i := by
    by_contra hh
    exact (Finset.disjoint_left.mp (hS _ _ hh)) (hx x) hm
  have hfe (x : A) (i : I) (hm : x ∈ S i) : f x = (e i ⟨x,hm⟩).val := by
    have heq := hi x i hm
    subst i
    rfl
  have hinj : Function.Injective f := by
    intro x y hxy
    have hij : idx x = idx y := by
      by_cases hne : idx x = idx y
      · exact hne
      · exfalso
        have hmem : f x ∈ T (idx y) := by rw [hxy]; exact hf y
        exact (Finset.disjoint_left.mp (hT _ _ hne)) (hf x) hmem
    have hy : y ∈ S (idx x) := hij.symm ▸ hx y
    have h1 := hfe x (idx x) (hx x)
    have h2 := hfe y (idx x) hy
    have heq : e (idx x) ⟨x,hx x⟩ = e (idx x) ⟨y,hy⟩ :=
      Subtype.ext (h1.symm.trans (hxy.trans h2))
    exact congrArg Subtype.val ((e (idx x)).injective heq)
  let F : A ↪ B := ⟨f,hinj⟩
  refine ⟨F,fun i => ?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨x,hxm,heq⟩ := Finset.mem_map.mp hy
    change f x = y at heq
    rw [← heq,hfe x i hxm]
    exact (e i ⟨x,hxm⟩).property
  · intro hy
    let x := (e i).symm ⟨y,hy⟩
    apply Finset.mem_map.mpr
    refine ⟨x.val,x.property,?_⟩
    change f x.val = y
    rw [hfe x.val i x.property]
    exact congrArg Subtype.val ((e i).apply_symm_apply ⟨y,hy⟩)

private theorem mapGraph_union_labels {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A ↪ B) (E F : Hypergraph A) :
    mapGraph f (E ∪ F) = mapGraph f E ∪ mapGraph f F := by
  exact Finset.map_union E F

private theorem mapGraph_singleton_labels {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A ↪ B) (e : Finset A) : mapGraph f {e} = {e.map f} := by
  exact Finset.map_singleton _ _

/-- The block edge construction commutes with every injective relabeling. -/
theorem mapGraph_regularBlockEdges {A B : Type*} [DecidableEq A] [DecidableEq B]
    (f : A ↪ B) (C P : Finset A) :
    mapGraph f (regularBlockEdges C P) = regularBlockEdges (C.map f) (P.map f) := by
  classical
  have hp (r : Finset A) (n : ℕ) (hr : r ∈ C.powersetCard n) :
      r.map f ∈ (C.map f).powersetCard n := by
    rw [Finset.powersetCard_map]
    exact Finset.mem_map.mpr ⟨r,hr,rfl⟩
  have hp' (r : Finset B) (n : ℕ) (hr : r ∈ (C.map f).powersetCard n) :
      ∃ s ∈ C.powersetCard n, s.map f = r := by
    rw [Finset.powersetCard_map] at hr
    exact Finset.mem_map.mp hr
  ext e
  constructor
  · intro he
    obtain ⟨d,hd,rfl⟩ := (mem_mapGraph f _ _).mp he
    rcases Finset.mem_union.mp hd with hC | hP
    · exact Finset.mem_union_left _ (hp d 3 hC)
    · obtain ⟨a,ha,hpair⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hpair
      apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      refine ⟨f a,Finset.mem_map_of_mem _ ha,?_⟩
      exact Finset.mem_image.mpr ⟨r.map f,hp r 2 hr,(Finset.map_insert f a r).symm⟩
  · intro he
    apply (mem_mapGraph f _ _).mpr
    rcases Finset.mem_union.mp he with hC | hP
    · obtain ⟨r,hr,heq⟩ := hp' e 3 hC
      exact ⟨r,Finset.mem_union_left _ hr,heq⟩
    · obtain ⟨a,ha,hpair⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hpair
      obtain ⟨s,hs,rfl⟩ := hp' r 2 hr
      exact ⟨insert b s,Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨b,hb,Finset.mem_image.mpr ⟨s,hs,rfl⟩⟩),Finset.map_insert f b s⟩

/-- Named, fixed labels for the two cores and their ports. -/
def sevenCoreA : Finset (Fin 12) := {0,1,2,3}
def sevenPortsA : Finset (Fin 12) := {4,5}
def sevenCoreB : Finset (Fin 12) := {6,7,8,9}
def sevenPortsB : Finset (Fin 12) := {10,11}
def sevenWide : Finset (Fin 12) := {4,10,11}

/-- The canonical residual hypergraph on twelve labeled vertices. -/
def sevenResidualModel : Hypergraph (Fin 12) :=
  regularBlockEdges sevenCoreA sevenPortsA ∪
  regularBlockEdges sevenCoreB sevenPortsB ∪ {sevenWide}

private def labelParts : Fin 5 → Finset (Fin 12) :=
  ![sevenCoreA,{4},{5},sevenCoreB,sevenPortsB]

private theorem labelParts_cover : ∀ x : Fin 12, ∃ i, x ∈ labelParts i := by decide
private theorem labelParts_disjoint : ∀ i j : Fin 5, i ≠ j →
    Disjoint (labelParts i) (labelParts j) := by decide

private theorem five_disjoint {V : Type*} [DecidableEq V]
    (A B C D F : Finset V) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hAF : Disjoint A F) (hBC : Disjoint B C)
    (hBD : Disjoint B D) (hBF : Disjoint B F) (hCD : Disjoint C D)
    (hCF : Disjoint C F) (hDF : Disjoint D F) :
    ∀ i j : Fin 5, i ≠ j →
      Disjoint (![A,B,C,D,F] i) (![A,B,C,D,F] j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | contradiction | exact hAB | exact hAC | exact hAD | exact hAF |
      exact hBC | exact hBD | exact hBF | exact hCD | exact hCF | exact hDF |
      exact hAB.symm | exact hAC.symm | exact hAD.symm | exact hAF.symm |
      exact hBC.symm | exact hBD.symm | exact hBF.symm | exact hCD.symm |
      exact hCF.symm | exact hDF.symm

/-- Label the residual when the first block contains its narrow port. -/
private theorem label_oriented_residual {V : Type*} [DecidableEq V]
    (C P D Q W : Finset V) (hC : C.card = 4) (hP : P.card = 2)
    (hD : D.card = 4) (hQ : Q.card = 2)
    (hCP : Disjoint C P) (hDQ : Disjoint D Q)
    (hd : Disjoint (C ∪ P) (D ∪ Q))
    (hW : W.card = 3) (hWsub : W ⊆ P ∪ Q)
    (b : V) (hb : b ∈ P) (hbW : b ∉ W) :
    ∃ f : Fin 12 ↪ V,
      Finset.univ.map f = (C ∪ P) ∪ (D ∪ Q) ∧
      mapGraph f sevenResidualModel =
        regularBlockEdges C P ∪ regularBlockEdges D Q ∪ {W} := by
  classical
  have hp1 : (P.erase b).card = 1 := by rw [Finset.card_erase_of_mem hb,hP]
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hp1
  have ham : a ∈ P.erase b := by rw [ha]; simp
  have hab := (Finset.mem_erase.mp ham).1
  have haP := (Finset.mem_erase.mp ham).2
  have hPab : P = {a,b} := by
    rw [← Finset.insert_erase hb,ha]
    ext x
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hPQ : Disjoint P Q := Finset.disjoint_of_subset_left Finset.subset_union_right
    (Finset.disjoint_of_subset_right Finset.subset_union_right hd)
  have haQ : a ∉ Q := fun h => (Finset.disjoint_left.mp hPQ) haP h
  have hWexact : W = {a} ∪ Q := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_union.mp (hWsub hx) with hp | hq
      · rw [hPab] at hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · simp
        · have heq := Finset.mem_singleton.mp hp
          exact False.elim (hbW (heq ▸ hx))
      · exact Finset.mem_union_right _ hq
    · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_left.mpr haQ),
        Finset.card_singleton,hQ,hW]
  let T : Fin 5 → Finset V := ![C,{a},{b},D,Q]
  have hCa : Disjoint C ({a}:Finset V) :=
    Finset.disjoint_of_subset_right (Finset.singleton_subset_iff.mpr haP) hCP
  have hCb : Disjoint C ({b}:Finset V) :=
    Finset.disjoint_of_subset_right (Finset.singleton_subset_iff.mpr hb) hCP
  have hCD : Disjoint C D := Finset.disjoint_of_subset_left Finset.subset_union_left
    (Finset.disjoint_of_subset_right Finset.subset_union_left hd)
  have hCQ : Disjoint C Q := Finset.disjoint_of_subset_left Finset.subset_union_left
    (Finset.disjoint_of_subset_right Finset.subset_union_right hd)
  have hPD : Disjoint P D := Finset.disjoint_of_subset_left Finset.subset_union_right
    (Finset.disjoint_of_subset_right Finset.subset_union_left hd)
  have hTd : ∀ i j : Fin 5, i ≠ j → Disjoint (T i) (T j) :=
    five_disjoint C {a} {b} D Q hCa hCb hCD hCQ (Finset.disjoint_singleton.mpr hab)
      (Finset.disjoint_of_subset_left (Finset.singleton_subset_iff.mpr haP) hPD)
      (Finset.disjoint_of_subset_left (Finset.singleton_subset_iff.mpr haP) hPQ)
      (Finset.disjoint_of_subset_left (Finset.singleton_subset_iff.mpr hb) hPD)
      (Finset.disjoint_of_subset_left (Finset.singleton_subset_iff.mpr hb) hPQ) hDQ
  have hcards : ∀ i : Fin 5, (labelParts i).card = (T i).card := by
    intro i
    fin_cases i
    · change sevenCoreA.card = C.card
      rw [hC]; decide
    · change ({4}:Finset (Fin 12)).card = ({a}:Finset V).card
      simp
    · change ({5}:Finset (Fin 12)).card = ({b}:Finset V).card
      simp
    · change sevenCoreB.card = D.card
      rw [hD]; decide
    · change sevenPortsB.card = Q.card
      rw [hQ]; decide
  obtain ⟨f,hf⟩ := partition_embedding labelParts T labelParts_cover labelParts_disjoint hTd hcards
  have hCmap : sevenCoreA.map f = C := hf 0
  have hamap : ({4}:Finset (Fin 12)).map f = {a} := hf 1
  have hbmap : ({5}:Finset (Fin 12)).map f = {b} := hf 2
  have hDmap : sevenCoreB.map f = D := hf 3
  have hQmap : sevenPortsB.map f = Q := hf 4
  have hPmap : sevenPortsA.map f = P := by
    have hp : sevenPortsA = {4} ∪ {5} := by decide
    rw [hp,Finset.map_union,hamap,hbmap,hPab]
    ext x; simp
  have hWmap : sevenWide.map f = W := by
    have hw : sevenWide = {4} ∪ sevenPortsB := by decide
    rw [hw,Finset.map_union,hamap,hQmap,hWexact]
  refine ⟨f,?_,?_⟩
  · have hall : (Finset.univ : Finset (Fin 12)) =
        (sevenCoreA ∪ sevenPortsA) ∪ (sevenCoreB ∪ sevenPortsB) := by decide
    rw [hall,Finset.map_union,Finset.map_union,Finset.map_union,hCmap,hPmap,hDmap,hQmap]
  · rw [sevenResidualModel,mapGraph_union_labels,mapGraph_union_labels,mapGraph_singleton_labels,
      mapGraph_regularBlockEdges,mapGraph_regularBlockEdges,hCmap,hPmap,hDmap,hQmap,hWmap]

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Exact isomorphism with one fixed labeled residual: the embedding is
bijective onto the residual, and maps the entire literal edge family
onto the induced edge family. -/
theorem deficit_seven_residual_iso_fin12 (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (q : ℕ) (hn : Fintype.card V = 6*q) (hE : E.card + 7 = 20*q) :
    ∃ f : Fin 12 ↪ V,
      Finset.univ.map f = Finset.univ \ highVertices E ∧
      mapGraph f sevenResidualModel = E.filter (fun e => e ⊆ Finset.univ \ highVertices E) := by
  classical
  obtain ⟨C,P,D,Q,h,h',hd,hZ,hW,hWsub,he⟩ :=
    edge_deficit_seven_exact_residual_edges E hs q hn hE
  let W := Finset.univ.filter (fun v => degree E v = 7)
  change W.card = 3 at hW
  change W ⊆ P ∪ Q at hWsub
  change E.filter (fun e => e ⊆ Finset.univ \ highVertices E) =
    regularBlockEdges C P ∪ regularBlockEdges D Q ∪ {W} at he
  have hPQ : Disjoint P Q := Finset.disjoint_of_subset_left Finset.subset_union_right
    (Finset.disjoint_of_subset_right Finset.subset_union_right hd)
  have hcard : (P ∪ Q).card = 4 := by
    rw [Finset.card_union_of_disjoint hPQ,h.ports_card,h'.ports_card]
  have hmissing : ∃ b ∈ P ∪ Q, b ∉ W := by
    by_contra hh
    have hsub : P ∪ Q ⊆ W := by
      intro b hb
      by_contra hbw
      exact hh ⟨b,hb,hbw⟩
    have := Finset.card_le_card hsub
    omega
  obtain ⟨b,hb,hbw⟩ := hmissing
  rcases Finset.mem_union.mp hb with hbP | hbQ
  · obtain ⟨f,hf,hg⟩ := label_oriented_residual C P D Q W h.core_card h.ports_card
      h'.core_card h'.ports_card h.disjoint h'.disjoint hd hW hWsub b hbP hbw
    exact ⟨f,hf.trans hZ,hg.trans he.symm⟩
  · have hsub : W ⊆ Q ∪ P := by simpa [Finset.union_comm Q P] using hWsub
    obtain ⟨f,hf,hg⟩ := label_oriented_residual D Q C P W h'.core_card h'.ports_card
      h.core_card h.ports_card h'.disjoint h.disjoint hd.symm hW hsub b hbQ hbw
    rw [Finset.union_comm (D ∪ Q) (C ∪ P)] at hf
    rw [Finset.union_comm (regularBlockEdges D Q) (regularBlockEdges C P)] at hg
    exact ⟨f,hf.trans hZ,hg.trans he.symm⟩

#print axioms mapGraph_regularBlockEdges
#print axioms deficit_seven_residual_iso_fin12
#check deficit_seven_residual_iso_fin12
end CampaignII.Berge.Padding
