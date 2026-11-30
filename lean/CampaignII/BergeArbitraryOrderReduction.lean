import CampaignII.BergeEightDeficit
import CampaignII.BergeCompletePadding
import CampaignII.BergeSparsePadding

/-! Arbitrary-order positive padding and bounded-defect residual reduction.
No assumption that the ambient order is divisible by six is used. -/
namespace CampaignII.Berge
open Finset Padding

noncomputable section

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The low-degree counting argument gives the sharp candidate lower
endpoint at every order at least three. -/
theorem arbitrary_order_lower (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (hn : 3 ≤ Fintype.card V) :
    (5*(Fintype.card V-3)+2)/3+1 ≤ E.card := by
  have h := degree_count_lower E hs
  have hc := low_card_le_four E hs
  have hcn := Finset.card_le_univ (lowVertices E)
  have hcases : (lowVertices E).card=0 ∨ (lowVertices E).card=1 ∨
      (lowVertices E).card=2 ∨ (lowVertices E).card=3 ∨
      (lowVertices E).card=4 := by omega
  rcases hcases with he | he | he | he | he <;>
    rw [he] at h hcn <;> norm_num [Nat.choose] at h <;> omega

/-- Saturated existence on an arbitrary number of vertices. -/
def ArbitraryRealized (n m : ℕ) : Prop :=
  ∃ E : Hypergraph (Fin n), BergeSixStarSaturated E ∧ E.card=m

theorem arbitrary_realized_add_full {n r m k : ℕ}
    (hE : ArbitraryRealized n m)
    (hF : ∃ F : Hypergraph (Fin r), BergeSixStarSaturated F ∧ FullRank F ∧ F.card=k) :
    ArbitraryRealized (n+r) (m+k) := by
  obtain ⟨E,hs,hc⟩ := hE
  obtain ⟨F,ht,hr,hk⟩ := hF
  refine ⟨mapGraph finSumFinEquiv.toEmbedding (disjointUnion E F), ?_, ?_⟩
  · exact mapGraph_equiv_saturated _ _ (disjointUnion_saturated E F hs ht hr)
  · rw [mapGraph_card,disjointUnion_card E F hs.1,hc,hk]

theorem arbitrary_realized_pad_six {n m : ℕ} (hE : ArbitraryRealized n m) (c : ℕ) :
    ArbitraryRealized (n+6*c) (m+20*c) := by
  induction c with
  | zero => simpa using hE
  | succ c ih =>
    have h := arbitrary_realized_add_full ih
      ⟨completeSix,completeSix_saturated,completeSix_fullRank,completeSix_card⟩
    rw [show n+6*(c+1)=n+6*c+6 by omega,
      show m+20*(c+1)=m+20*c+20 by omega]
    exact h

theorem arbitrary_realized_pad_twelve {n m : ℕ} (hE : ArbitraryRealized n m) (c : ℕ) :
    ArbitraryRealized (n+12*c) (m+20*c) := by
  induction c with
  | zero => simpa using hE
  | succ c ih =>
    have h := arbitrary_realized_add_full ih Positive.sparsePadSeed
    rw [show n+12*(c+1)=n+12*c+12 by omega,
      show m+20*(c+1)=m+20*c+20 by omega]
    exact h

/-- Literal isolated degree-ten vertices, and the complementary high
vertices with crossings. -/
def isolatedHighVertices (E : Hypergraph V) : Finset V := by
  classical
  exact (highVertices E).filter (fun v => IsolatedSet E (closedNeighbors E v))

def crossingHighVertices (E : Hypergraph V) : Finset V :=
  highVertices E \ isolatedHighVertices E

def boundedDefectResidual (E : Hypergraph V) : Finset V :=
  Finset.univ \ isolatedHighVertices E

private theorem mem_isolatedHigh (E : Hypergraph V) (v : V) :
    v ∈ isolatedHighVertices E ↔ degree E v=10 ∧ IsolatedSet E (closedNeighbors E v) := by
  classical
  simp [isolatedHighVertices,highVertices]

private theorem mem_crossingHigh (E : Hypergraph V) (v : V) :
    v ∈ crossingHighVertices E ↔ degree E v=10 ∧ ¬ IsolatedSet E (closedNeighbors E v) := by
  classical
  rw [crossingHighVertices,Finset.mem_sdiff,mem_isolatedHigh]
  simp only [highVertices,Finset.mem_filter,Finset.mem_univ,true_and]
  tauto

theorem arbitrary_isolated_high_components (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (v : V) (hv : v ∈ isolatedHighVertices E) :
    (closedNeighbors E v).card=6 ∧ ∀ x ∈ closedNeighbors E v,
      x ∈ isolatedHighVertices E ∧ closedNeighbors E x=closedNeighbors E v := by
  obtain ⟨h10,hi⟩ := (mem_isolatedHigh E v).mp hv
  obtain ⟨hc,hp⟩ := isolated_high_component E hs v h10 hi
  refine ⟨hc,?_⟩
  intro x hx
  obtain ⟨hxd,heq⟩ := hp x hx
  exact ⟨(mem_isolatedHigh E x).mpr ⟨hxd,heq.symm ▸ hi⟩,heq⟩

theorem arbitrary_isolated_high_multiple_six (E : Hypergraph V) (hs : BergeSixStarSaturated E) :
    ∃ c : ℕ, (isolatedHighVertices E).card=6*c :=
  closed_fibers_card_multiple_six E (isolatedHighVertices E)
    (arbitrary_isolated_high_components E hs)

theorem arbitrary_residual_isolated (E : Hypergraph V) (hs : BergeSixStarSaturated E) :
    IsolatedSet E (boundedDefectResidual E) := by
  intro v hv e he u hu
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hI
  obtain ⟨h10,hi⟩ := (mem_isolatedHigh E u).mp hI
  have hvN := edge_subset_closed E u e (Finset.mem_filter.mp he).1 hu (Finset.mem_filter.mp he).2
  have hvI := (arbitrary_isolated_high_components E hs u hI).2 v hvN
  exact (Finset.mem_sdiff.mp hv).2 hvI.1

private theorem crossing_closed_low (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (v : V) (hv : v ∈ crossingHighVertices E) :
    ∀ x ∈ shadowNeighbors E v, degree E x ≤ 7 := by
  obtain ⟨h10,hi⟩ := (mem_crossingHigh E v).mp hv
  obtain ⟨a,ha,hc⟩ := degree_ten_nonisolated_cross E v hi
  exact crossing_all_neighbors_low E hs.1 hs.2.1 v a h10 ha hc

theorem crossing_closed_pairwise_disjoint (E : Hypergraph V) (hs : BergeSixStarSaturated E) :
    (↑(crossingHighVertices E) : Set V).PairwiseDisjoint (closedNeighbors E) := by
  intro v hv w hw hne
  have hv10 := ((mem_crossingHigh E v).mp hv).1
  have hw10 := ((mem_crossingHigh E w).mp hw).1
  have hout : w ∉ closedNeighbors E v := by
    intro hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact hne h.symm
    · have hl := crossing_closed_low E hs v hv w h
      omega
  exact high_outside_disjoint_closed E hs.1 hs.2.1 v w hv10 hw10 hout

private theorem crossing_closed_subset_residual (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (v : V) (hv : v ∈ crossingHighVertices E) : closedNeighbors E v ⊆ boundedDefectResidual E := by
  intro x hx
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hI
  rcases Finset.mem_insert.mp hx with he | hn
  · subst x
    exact (Finset.mem_sdiff.mp hv).2 hI
  · have hl := crossing_closed_low E hs v hv x hn
    have h10 := ((mem_isolatedHigh E x).mp hI).1
    omega

/-- The entire residual after deleting isolated complete six-blocks has
at most D vertices, with an additional saving of eleven per crossing
degree-ten vertex. This bound is independent of the ambient order. -/
theorem arbitrary_residual_defect_bound (E : Hypergraph V) (hs : BergeSixStarSaturated E) :
    (boundedDefectResidual E).card+11*(crossingHighVertices E).card ≤ totalDefect E := by
  classical
  let H := crossingHighVertices E
  let Z := boundedDefectResidual E
  let R := H.biUnion (closedNeighbors E)
  have hdis := crossing_closed_pairwise_disjoint E hs
  have hRsub : R ⊆ Z := by
    intro x hx
    obtain ⟨v,hv,hxv⟩ := Finset.mem_biUnion.mp hx
    exact crossing_closed_subset_residual E hs v hv hxv
  have hRcard : R.card=6*H.card := by
    dsimp [R]
    rw [Finset.card_biUnion hdis]
    calc
      _ = ∑ _v ∈ H, (6:ℕ) := Finset.sum_congr rfl (fun v hv =>
        closed_card_six E hs.1 hs.2.1 v ((mem_crossingHigh E v).mp hv).1)
      _ = _ := by simp [Nat.mul_comm]
  have hRdef : 17*H.card ≤ ∑ x ∈ R, (10-degree E x) := by
    dsimp [R]
    rw [Finset.sum_biUnion hdis]
    calc
      _ = ∑ _v ∈ H, (17:ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨hv10,hcross⟩ := (mem_crossingHigh E v).mp hv
        obtain ⟨a,ha,hc⟩ := degree_ten_nonisolated_cross E v hcross
        exact crossing_local_defect_seventeen E hs.1 hs.2.1 v a hv10 ha hc
  have hlow : ∀ x ∈ Z \ R, 1 ≤ 10-degree E x := by
    intro x hx
    have h10le := degree_le_ten E hs.1 hs.2.1 x
    by_contra hh
    have h10 : degree E x=10 := by omega
    have hH : x ∈ H := by
      apply Finset.mem_sdiff.mpr
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h10⟩,
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).2⟩
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr
      ⟨x,hH,Finset.mem_insert_self _ _⟩)
  have hrest : (Z \ R).card ≤ ∑ x ∈ Z \ R, (10-degree E x) := by
    calc
      _ = ∑ _x ∈ Z \ R, (1:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum hlow
  have hsum : (∑ x ∈ R, (10-degree E x)) + (∑ x ∈ Z \ R, (10-degree E x)) ≤ totalDefect E := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff : Disjoint R (Z \ R))]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hcard := Finset.card_sdiff_add_card_eq_card hRsub
  change Z.card+11*H.card ≤ totalDefect E
  omega

/-- The restriction to a finite vertex subtype keeps precisely the
edges contained in it. -/
def isolatedRestriction (E : Hypergraph V) (Z : Finset V) : Hypergraph ↥Z :=
  (E.filter (fun e => e ⊆ Z)).image (fun e => e.subtype (fun v => v ∈ Z))

omit [Fintype V] in
theorem isolatedRestriction_map (E : Hypergraph V) (Z : Finset V) :
    mapGraph (Function.Embedding.subtype (fun v => v ∈ Z)) (isolatedRestriction E Z) =
      E.filter (fun e => e ⊆ Z) := by
  ext e
  constructor
  · intro he
    obtain ⟨d,hd,rfl⟩ := (mem_mapGraph _ _ _).mp he
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hd
    rwa [Finset.subtype_map_of_mem (Finset.mem_filter.mp hg).2]
  · intro he
    exact (mem_mapGraph _ _ _).mpr ⟨e.subtype (fun v => v ∈ Z),
      Finset.mem_image.mpr ⟨e,he,rfl⟩,Finset.subtype_map_of_mem (Finset.mem_filter.mp he).2⟩

omit [Fintype V] in
/-- Removing an isolated vertex set's complement preserves literal
saturation on the retained vertex type, including tiny or empty sets. -/
theorem isolatedRestriction_saturated (E : Hypergraph V) (hs : BergeSixStarSaturated E)
    (Z : Finset V) (hi : IsolatedSet E Z) : BergeSixStarSaturated (isolatedRestriction E Z) := by
  classical
  let G := isolatedRestriction E Z
  let f : ↥Z ↪ V := Function.Embedding.subtype (fun v => v ∈ Z)
  have hmap : mapGraph f G = E.filter (fun e => e ⊆ Z) := isolatedRestriction_map E Z
  have hmem (d : Finset ↥Z) (hd : d ∈ G) : d.map f ∈ E := by
    have h := (mem_mapGraph f G _).mpr ⟨d,hd,rfl⟩
    rw [hmap] at h
    exact (Finset.mem_filter.mp h).1
  refine ⟨?_,?_,?_⟩
  · intro e he
    rw [← Finset.card_map f]
    exact hs.1 _ (hmem _ he)
  · intro h
    exact hs.2.1 (hasStar_map f G E hmem h)
  · intro e he3 he
    let d := e.map f
    have hdZ : d ⊆ Z := fun x hx => Finset.property_of_mem_map_subtype e hx
    have hdE : d ∉ E := by
      intro hd
      have h : d ∈ mapGraph f G := by rw [hmap]; exact Finset.mem_filter.mpr ⟨hd,hdZ⟩
      obtain ⟨g,hg,hgd⟩ := (mem_mapGraph f G d).mp h
      exact he (Finset.map_injective f hgd ▸ hg)
    have hd3 : d.card=3 := (Finset.card_map f).trans he3
    obtain ⟨w,hl,hed,hw⟩ := hs.2.2 d hd3 hdE
    have hnew : ∃ i : Fin 6, w.edge i=d := by
      by_contra hn
      apply hs.2.1
      refine ⟨w,hl,hed,fun i => ⟨(hw i).1,?_,(hw i).2.2⟩⟩
      exact (Finset.mem_insert.mp (hw i).2.1).resolve_left (fun h => hn ⟨i,h⟩)
    obtain ⟨i,hi'⟩ := hnew
    have hcenter : w.center ∈ Z := hdZ (hi' ▸ (hw i).2.2.1)
    have hsub (j : Fin 6) : w.edge j ⊆ Z := by
      rcases Finset.mem_insert.mp (hw j).2.1 with h | h
      · rw [h]; exact hdZ
      · exact hi w.center hcenter _ (Finset.mem_filter.mpr ⟨h,(hw j).2.2.1⟩)
    let ww : StarWitness ↥Z :=
      ⟨⟨w.center,hcenter⟩,fun j => ⟨w.leaf j,hsub j (hw j).2.2.2⟩,
        fun j => (w.edge j).subtype (fun x => x ∈ Z)⟩
    refine ⟨ww,?_,?_,?_⟩
    · intro j k hjk
      exact hl j k (congrArg Subtype.val hjk)
    · intro j k hjk
      apply hed j k
      have h := congrArg (Finset.map f) hjk
      change ((w.edge j).subtype _).map f = ((w.edge k).subtype _).map f at h
      rwa [Finset.subtype_map_of_mem (hsub j),Finset.subtype_map_of_mem (hsub k)] at h
    · intro j
      refine ⟨fun h => (hw j).1 (congrArg Subtype.val h),?_,?_,?_⟩
      · rcases Finset.mem_insert.mp (hw j).2.1 with h | h
        · apply Finset.mem_insert.mpr
          left
          apply Finset.map_injective f
          change ((w.edge j).subtype _).map f=e.map f
          rw [Finset.subtype_map_of_mem (hsub j),h]
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨w.edge j,Finset.mem_filter.mpr ⟨h,hsub j⟩,rfl⟩)
      · exact Finset.mem_subtype.mpr (hw j).2.2.1
      · exact Finset.mem_subtype.mpr (hw j).2.2.2

omit [Fintype V] in
theorem isolatedRestriction_degree (E : Hypergraph V) (Z : Finset V)
    (hi : IsolatedSet E Z) (v : ↥Z) : degree (isolatedRestriction E Z) v=degree E v.val := by
  classical
  let f : ↥Z ↪ V := Function.Embedding.subtype (fun v => v ∈ Z)
  have heq : mapGraph f (incident (isolatedRestriction E Z) v) = incident E v.val := by
    ext e
    constructor
    · intro he
      obtain ⟨d,hd,rfl⟩ := (mem_mapGraph f _ _).mp he
      obtain ⟨hdG,hdv⟩ := Finset.mem_filter.mp hd
      have hm := (mem_mapGraph f _ _).mpr ⟨d,hdG,rfl⟩
      rw [isolatedRestriction_map] at hm
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,Finset.mem_map_of_mem f hdv⟩
    · intro he
      have hsub := hi v.val v.property e he
      refine (mem_mapGraph f _ _).mpr ⟨e.subtype (fun v => v ∈ Z),?_,Finset.subtype_map_of_mem hsub⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1,hsub⟩,rfl⟩,
        Finset.mem_subtype.mpr (Finset.mem_filter.mp he).2⟩
  unfold degree
  rw [← heq,mapGraph_card]

theorem arbitrary_residual_defect_eq (E : Hypergraph V) (hs : BergeSixStarSaturated E) :
    totalDefect (isolatedRestriction E (boundedDefectResidual E))=totalDefect E := by
  classical
  let Z := boundedDefectResidual E
  let I := isolatedHighVertices E
  have hi := arbitrary_residual_isolated E hs
  have hzero : ∑ v ∈ I, (10-degree E v)=0 := by
    apply Finset.sum_eq_zero
    intro v hv
    rw [((mem_isolatedHigh E v).mp hv).1,Nat.sub_self]
  have hsum : (∑ v ∈ Z, (10-degree E v))+(∑ v ∈ I, (10-degree E v)) = totalDefect E := by
    have hdis : Disjoint Z I := (Finset.disjoint_sdiff : Disjoint I (Finset.univ \ I)).symm
    rw [← Finset.sum_union hdis]
    unfold totalDefect
    rw [show Z ∪ I = (Finset.univ : Finset V) from Finset.sdiff_union_of_subset (Finset.subset_univ I)]
  change (∑ v : ↥Z, (10-degree (isolatedRestriction E Z) v))=totalDefect E
  simp_rw [isolatedRestriction_degree E Z hi]
  rw [← hsum,hzero,add_zero]
  change (∑ v ∈ Z.attach, (10-degree E v.val)) = ∑ v ∈ Z, (10-degree E v)
  exact Finset.sum_attach Z (fun v : V => 10-degree E v)

/-- Every literal saturated system has a residual of at most its total
degree defect, with exactly six vertices and twenty edges per removed
isolated complete block. The residual is itself saturated. -/
theorem arbitrary_residual_realized (E : Hypergraph V) (hs : BergeSixStarSaturated E) :
    ∃ n0 m0 c : ℕ, ArbitraryRealized n0 m0 ∧
      n0 ≤ totalDefect E ∧ Fintype.card V=n0+6*c ∧ E.card=m0+20*c ∧
      totalDefect E+3*m0=10*n0 := by
  classical
  let Z := boundedDefectResidual E
  let G := isolatedRestriction E Z
  have hg := isolatedRestriction_saturated E hs Z (arbitrary_residual_isolated E hs)
  obtain ⟨c,hc⟩ := arbitrary_isolated_high_multiple_six E hs
  have hn := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (isolatedHighVertices E))
  change Z.card+(isolatedHighVertices E).card=Finset.univ.card at hn
  rw [hc,Finset.card_univ] at hn
  have hd := arbitrary_residual_defect_eq E hs
  have hG := totalDefect_add_edges G hg.1 hg.2.1
  rw [Fintype.card_coe] at hG
  change totalDefect G=totalDefect E at hd
  rw [hd] at hG
  have hE := totalDefect_add_edges E hs.1 hs.2.1
  let f : ↥Z ≃ Fin Z.card := Finset.equivFinOfCardEq rfl
  refine ⟨Z.card,G.card,c,⟨mapGraph f.toEmbedding G,mapGraph_equiv_saturated f G hg,
    mapGraph_card f.toEmbedding G⟩,?_,hn.symm,?_,hG⟩
  · have h := arbitrary_residual_defect_bound E hs
    change (boundedDefectResidual E).card ≤ totalDefect E
    exact (Nat.le_add_right _ _).trans h
  · change E.card=G.card+20*c
    change totalDefect E+3*G.card=10*Z.card at hG
    omega

/-- Exact finite reduction for a fixed defect. No bound on the original
order is needed: only orders at most D can occur as residual seeds. -/
theorem arbitrary_defect_reduction (n m D : ℕ) (hD : D+3*m=10*n) :
    ArbitraryRealized n m ↔ ∃ n0 m0 c : ℕ, ArbitraryRealized n0 m0 ∧
      n0 ≤ D ∧ n=n0+6*c ∧ m=m0+20*c ∧ D+3*m0=10*n0 := by
  constructor
  · rintro ⟨E,hs,rfl⟩
    have h := totalDefect_add_edges E hs.1 hs.2.1
    rw [Fintype.card_fin] at h
    have he : D=totalDefect E := by omega
    rw [he]
    simpa only [Fintype.card_fin] using arbitrary_residual_realized E hs
  · rintro ⟨n0,m0,c,hE,_,hn,hm,_⟩
    rw [hn,hm]
    exact arbitrary_realized_pad_six hE c

end
end CampaignII.Berge

#print axioms CampaignII.Berge.arbitrary_order_lower
#print axioms CampaignII.Berge.arbitrary_realized_add_full
#print axioms CampaignII.Berge.arbitrary_realized_pad_six
#print axioms CampaignII.Berge.arbitrary_realized_pad_twelve
#print axioms CampaignII.Berge.arbitrary_isolated_high_components
#print axioms CampaignII.Berge.arbitrary_isolated_high_multiple_six
#print axioms CampaignII.Berge.arbitrary_residual_isolated
#print axioms CampaignII.Berge.crossing_closed_pairwise_disjoint
#print axioms CampaignII.Berge.arbitrary_residual_defect_bound
#print axioms CampaignII.Berge.isolatedRestriction_map
#print axioms CampaignII.Berge.isolatedRestriction_saturated
#print axioms CampaignII.Berge.isolatedRestriction_degree
#print axioms CampaignII.Berge.arbitrary_residual_defect_eq
#print axioms CampaignII.Berge.arbitrary_residual_realized
#print axioms CampaignII.Berge.arbitrary_defect_reduction
#check CampaignII.Berge.arbitrary_defect_reduction
