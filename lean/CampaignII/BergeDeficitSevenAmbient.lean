import CampaignII.BergeDeficitSevenIso
import CampaignII.BergeCompletePadding

/-! Full canonical isomorphism at edge deficit seven, with every
degree-ten component explicitly labeled as a complete six-vertex block. -/
namespace CampaignII.Berge.Padding
open Finset CampaignII.Berge

/-- The first summand is the twelve-vertex residual. Each right-hand
fiber is an independent six-vertex complete triple system. -/
abbrev SevenAmbient (q : ℕ) := Fin 12 ⊕ (Fin (q-2) × Fin 6)

def sevenAmbientBlock (q : ℕ) (i : Fin (q-2)) : Fin 6 ↪ SevenAmbient q :=
  ⟨fun x => Sum.inr (i,x),fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2⟩

def sevenAmbientModel (q : ℕ) : Hypergraph (SevenAmbient q) :=
  mapGraph Function.Embedding.inl sevenResidualModel ∪
  Finset.univ.biUnion (fun i => mapGraph (sevenAmbientBlock q i) completeSix)

private theorem mapGraph_comp_ambient {A B C : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (f : A ↪ B) (g : B ↪ C) (E : Hypergraph A) :
    mapGraph g (mapGraph f E) = mapGraph (f.trans g) E := by
  ext e
  constructor
  · intro he
    obtain ⟨d,hd,heq⟩ := (mem_mapGraph g _ _).mp he
    obtain ⟨c,hc,hdeq⟩ := (mem_mapGraph f _ _).mp hd
    exact (mem_mapGraph _ _ _).mpr ⟨c,hc,by rw [← Finset.map_map,hdeq,heq]⟩
  · intro he
    obtain ⟨d,hd,heq⟩ := (mem_mapGraph _ _ _).mp he
    exact (mem_mapGraph _ _ _).mpr ⟨d.map f,
      (mem_mapGraph _ _ _).mpr ⟨d,hd,rfl⟩,by rw [Finset.map_map,heq]⟩

private theorem mapGraph_completeSix_range {V : Type*} [DecidableEq V]
    (f : Fin 6 ↪ V) :
    mapGraph f completeSix = (Finset.univ.map f).powersetCard 3 := by
  exact (Finset.powersetCard_map f 3 Finset.univ).symm

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The degree-ten blocks have a literal finite index set consisting of
their distinct closed neighborhoods; its cardinality is q-2. -/
theorem deficit_seven_high_block_count (E : Hypergraph V)
    (hs : BergeSixStarSaturated E) (q : ℕ)
    (hn : Fintype.card V = 6*q) (hD : totalDefect E = 21) :
    2 ≤ q ∧ ((highVertices E).image (closedNeighbors E)).card = q-2 := by
  classical
  let H := highVertices E
  let R := H.image (closedNeighbors E)
  have hZ := (deficit_seven_residual_twelve E hs q hn hD).1
  have hsum : 12 + H.card = 6*q := by
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)
    rw [show (Finset.univ \ H).card = 12 from hZ,Finset.card_univ,hn] at hh
    exact hh
  have hfiber : ∀ P ∈ R, (H.filter (fun v => closedNeighbors E v = P)).card = 6 := by
    intro P hP
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hc,_,hcomp⟩ := high_component_24 E hs q hn (by omega) v hv
    have heq : H.filter (fun a => closedNeighbors E a = closedNeighbors E v) =
        closedNeighbors E v := by
      ext a
      constructor
      · intro ha
        rw [← (Finset.mem_filter.mp ha).2]
        exact Finset.mem_insert_self _ _
      · intro ha
        exact Finset.mem_filter.mpr (hcomp a ha)
    rw [heq,hc]
  have hcount : H.card = 6*R.card := by
    rw [Finset.card_eq_sum_card_image (f := closedNeighbors E) (s := H)]
    calc
      _ = ∑ _P ∈ R, (6:ℕ) := Finset.sum_congr rfl hfiber
      _ = _ := by simp [Nat.mul_comm]
  change 2 ≤ q ∧ R.card = q-2
  omega

/-- Full isomorphism: the entire edge set is the image of the fixed
twelve-vertex model and exactly q-2 labeled complete six-vertex blocks.
The vertex map is an equivalence, including the case q=2. -/
theorem deficit_seven_ambient_iso (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (q : ℕ) (hn : Fintype.card V = 6*q) (hE : E.card + 7 = 20*q) :
    2 ≤ q ∧ ∃ f : SevenAmbient q ≃ V, mapGraph f.toEmbedding (sevenAmbientModel q) = E := by
  classical
  have hsum := totalDefect_add_edges E hs.1 hs.2.1
  rw [hn] at hsum
  have hD : totalDefect E = 21 := by omega
  obtain ⟨hq,hRcard⟩ := deficit_seven_high_block_count E hs q hn hD
  obtain ⟨fz,hfz,hgz⟩ := deficit_seven_residual_iso_fin12 E hs q hn hE
  let H := highVertices E
  let Z := Finset.univ \ H
  let R := H.image (closedNeighbors E)
  change R.card = q-2 at hRcard
  change Finset.univ.map fz = Z at hfz
  change mapGraph fz sevenResidualModel = E.filter (fun e => e ⊆ Z) at hgz
  let idx : Fin (q-2) ≃ ↥R := (Finset.equivFinOfCardEq hRcard).symm
  let P (i : Fin (q-2)) : Finset V := (idx i).val
  have hPmem (i : Fin (q-2)) : P i ∈ R := (idx i).property
  have hP (i : Fin (q-2)) : (P i).card = 6 ∧ IsolatedSet E (P i) ∧
      ∀ a ∈ P i, a ∈ H ∧ closedNeighbors E a = P i := by
    obtain ⟨v,hv,heq⟩ := Finset.mem_image.mp (hPmem i)
    rw [← heq]
    exact high_component_24 E hs q hn (by omega) v hv
  have hPinj : Function.Injective P := by
    intro i j hij
    exact idx.injective (Subtype.ext hij)
  let block (i : Fin (q-2)) : Fin 6 ≃ ↥(P i) :=
    (Finset.equivFinOfCardEq (hP i).1).symm
  let g : SevenAmbient q → V := fun x => Sum.elim fz (fun p => (block p.1 p.2).val) x
  have hginj : Function.Injective g := by
    intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        exact congrArg Sum.inl (fz.injective hxy)
      | inr b =>
        have hz : fz a ∈ Z := by
          rw [← hfz]
          exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
        have hh : (block b.1 b.2).val ∈ H :=
          ((hP b.1).2.2 _ (block b.1 b.2).property).1
        change fz a = (block b.1 b.2).val at hxy
        exact False.elim ((Finset.mem_sdiff.mp hz).2 (hxy.symm ▸ hh))
    | inr a =>
      cases y with
      | inl b =>
        have hz : fz b ∈ Z := by
          rw [← hfz]
          exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
        have hh : (block a.1 a.2).val ∈ H :=
          ((hP a.1).2.2 _ (block a.1 a.2).property).1
        change (block a.1 a.2).val = fz b at hxy
        exact False.elim ((Finset.mem_sdiff.mp hz).2 (hxy ▸ hh))
      | inr b =>
        change (block a.1 a.2).val = (block b.1 b.2).val at hxy
        have ha := ((hP a.1).2.2 _ (block a.1 a.2).property).2
        have hb := ((hP b.1).2.2 _ (block b.1 b.2).property).2
        have hij : a.1 = b.1 := hPinj (ha.symm.trans ((congrArg (closedNeighbors E) hxy).trans hb))
        obtain ⟨i,x⟩ := a
        obtain ⟨j,y⟩ := b
        change i = j at hij
        subst j
        have hxy' : x = y := (block i).injective (Subtype.ext hxy)
        subst y
        rfl
  have hgsurj : Function.Surjective g := by
    intro v
    by_cases hv : v ∈ H
    · have hvR : closedNeighbors E v ∈ R := Finset.mem_image.mpr ⟨v,hv,rfl⟩
      let i := idx.symm ⟨closedNeighbors E v,hvR⟩
      have heq : P i = closedNeighbors E v :=
        congrArg Subtype.val (idx.apply_symm_apply ⟨closedNeighbors E v,hvR⟩)
      have hvP : v ∈ P i := by rw [heq]; exact Finset.mem_insert_self _ _
      refine ⟨Sum.inr (i,(block i).symm ⟨v,hvP⟩),?_⟩
      exact congrArg Subtype.val ((block i).apply_symm_apply ⟨v,hvP⟩)
    · have hvZ : v ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hv⟩
      rw [← hfz] at hvZ
      obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hvZ
      exact ⟨Sum.inl a,ha⟩
  let f : SevenAmbient q ≃ V := Equiv.ofBijective g ⟨hginj,hgsurj⟩
  have hleft : (Function.Embedding.inl : Fin 12 ↪ SevenAmbient q).trans f.toEmbedding = fz := by
    ext a
    rfl
  have hright (i : Fin (q-2)) :
      Finset.univ.map ((sevenAmbientBlock q i).trans f.toEmbedding) = P i := by
    ext v
    constructor
    · intro hv
      obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hv
      change (block i a).val = v at ha
      rw [← ha]
      exact (block i a).property
    · intro hv
      apply Finset.mem_map.mpr
      exact ⟨(block i).symm ⟨v,hv⟩,Finset.mem_univ _,
        congrArg Subtype.val ((block i).apply_symm_apply ⟨v,hv⟩)⟩
  have hBlockGraph (i : Fin (q-2)) :
      mapGraph f.toEmbedding (mapGraph (sevenAmbientBlock q i) completeSix) =
        (P i).powersetCard 3 := by
    rw [mapGraph_comp_ambient,mapGraph_completeSix_range,hright i]
  have hResGraph :
      mapGraph f.toEmbedding (mapGraph Function.Embedding.inl sevenResidualModel) =
        E.filter (fun e => e ⊆ Z) := by
    rw [mapGraph_comp_ambient,hleft,hgz]
  refine ⟨hq,f,?_⟩
  ext e
  constructor
  · intro he
    obtain ⟨d,hd,heq⟩ := (mem_mapGraph _ _ _).mp he
    rcases Finset.mem_union.mp hd with hd | hd
    · have hm : e ∈ mapGraph f.toEmbedding (mapGraph Function.Embedding.inl sevenResidualModel) :=
        (mem_mapGraph _ _ _).mpr ⟨d,hd,heq⟩
      rw [hResGraph] at hm
      exact (Finset.mem_filter.mp hm).1
    · obtain ⟨i,_,hd'⟩ := Finset.mem_biUnion.mp hd
      have hm : e ∈ mapGraph f.toEmbedding (mapGraph (sevenAmbientBlock q i) completeSix) :=
        (mem_mapGraph _ _ _).mpr ⟨d,hd',heq⟩
      rw [hBlockGraph] at hm
      exact isolated_six_complete E hs (P i) (by rw [(hP i).1]) (hP i).2.1 hm
  · intro he
    have he3 := hs.1 e he
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.card by omega)
    by_cases hvH : v ∈ H
    · have hvR : closedNeighbors E v ∈ R := Finset.mem_image.mpr ⟨v,hvH,rfl⟩
      let i := idx.symm ⟨closedNeighbors E v,hvR⟩
      have hi : P i = closedNeighbors E v :=
        congrArg Subtype.val (idx.apply_symm_apply ⟨closedNeighbors E v,hvR⟩)
      have hm : e ∈ (P i).powersetCard 3 := by
        rw [hi]
        exact Finset.mem_powersetCard.mpr ⟨edge_subset_closed E v e he hv,he3⟩
      rw [← hBlockGraph] at hm
      obtain ⟨d,hd,heq⟩ := (mem_mapGraph _ _ _).mp hm
      exact (mem_mapGraph _ _ _).mpr ⟨d,Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hd⟩),heq⟩
    · have hvZ : v ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hvH⟩
      have heZ : e ⊆ Z := (deficit_seven_residual_twelve E hs q hn hD).2.1 v hvZ e
        (Finset.mem_filter.mpr ⟨he,hv⟩)
      have hm : e ∈ E.filter (fun d => d ⊆ Z) := Finset.mem_filter.mpr ⟨he,heZ⟩
      rw [← hResGraph] at hm
      obtain ⟨d,hd,heq⟩ := (mem_mapGraph _ _ _).mp hm
      exact (mem_mapGraph _ _ _).mpr ⟨d,Finset.mem_union_left _ hd,heq⟩

#print axioms deficit_seven_high_block_count
#print axioms deficit_seven_ambient_iso
#check deficit_seven_ambient_iso

end CampaignII.Berge.Padding
