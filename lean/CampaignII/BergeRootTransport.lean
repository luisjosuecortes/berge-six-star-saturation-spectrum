import CampaignII.BergeRootNormalization

/-! Literal transport of a high center to its canonical root. -/
namespace CampaignII.Berge.LocalObstruction
open Finset Padding
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem root_incident_map (f : V ↪ W) (E : Hypergraph V) (v : V) :
    incident (mapGraph f E) (f v) = mapGraph f (incident E v) := by
  ext e
  constructor
  · intro he
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp he
    obtain ⟨d,hd,rfl⟩ := (mem_mapGraph f E e).mp hm
    exact (mem_mapGraph _ _ _).mpr
      ⟨d,Finset.mem_filter.mpr ⟨hd,(Finset.mem_map' f).mp hv⟩,rfl⟩
  · intro he
    obtain ⟨d,hd,rfl⟩ := (mem_mapGraph _ _ _).mp he
    obtain ⟨hm,hv⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr
      ⟨mapGraph_mem_of_mem _ _ _ hm,Finset.mem_map_of_mem _ hv⟩

theorem root_degree_map (f : V ↪ W) (E : Hypergraph V) (v : V) :
    degree (mapGraph f E) (f v) = degree E v := by
  unfold degree
  rw [root_incident_map,mapGraph_card]

theorem root_shadow_map (f : V ↪ W) (E : Hypergraph V) (v : V) :
    shadowNeighbors (mapGraph f E) (f v) = (shadowNeighbors E v).map f := by
  ext u
  constructor
  · intro hu
    obtain ⟨e,he,hv,hu',hne⟩ := (mem_shadowNeighbors _ _ _).mp hu
    obtain ⟨d,hd,rfl⟩ := (mem_mapGraph _ _ _).mp he
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hu'
    exact Finset.mem_map_of_mem _
      ((mem_shadowNeighbors E v w).mpr
        ⟨d,hd,(Finset.mem_map' f).mp hv,hw,fun h => hne (congrArg f h)⟩)
  · intro hu
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨e,he,hv,hw',hne⟩ := (mem_shadowNeighbors E v w).mp hw
    exact (mem_shadowNeighbors _ _ _).mpr
      ⟨e.map f,mapGraph_mem_of_mem _ _ _ he,Finset.mem_map_of_mem _ hv,
        Finset.mem_map_of_mem _ hw',fun h => hne (f.injective h)⟩

theorem root_mapGraph_sdiff (f : V ↪ W) (A B : Hypergraph V) :
    mapGraph f (A \ B) = mapGraph f A \ mapGraph f B := by
  unfold mapGraph
  simp only [Finset.map_eq_image]
  exact Finset.image_sdiff _ _ (Finset.mapEmbedding f).toEmbedding.injective

theorem root_mapGraph_insert_image (f : V ↪ W) (A : Hypergraph V) (v : V) :
    mapGraph f (A.image (insert v)) = (mapGraph f A).image (insert (f v)) := by
  ext e
  constructor
  · intro he
    obtain ⟨d,hd,rfl⟩ := (mem_mapGraph _ _ _).mp he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image.mpr
      ⟨p.map f,mapGraph_mem_of_mem _ _ _ hp,(Finset.map_insert f v p).symm⟩
  · intro he
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d,hd,rfl⟩ := (mem_mapGraph _ _ _).mp hp
    exact (mem_mapGraph _ _ _).mpr
      ⟨insert v d,Finset.mem_image_of_mem _ hd,Finset.map_insert f v d⟩

theorem root_spokes_transport {n : ℕ} (hn : 6≤n) (t : Fin 3)
    (f : Equiv.Perm (Fin n)) (v : Fin n) (N : Finset (Fin n))
    (M : Hypergraph (Fin n))
    (h0 : f (rootVertex hn 0)=v)
    (hN : (rootNeighbors hn).map f.toEmbedding=N)
    (hM : mapGraph f.toEmbedding (rootMissing hn t)=M) :
    mapGraph f.toEmbedding (rootSpokes hn t) =
      (N.powersetCard 2 \ M).image (insert v) := by
  have hpair : mapGraph f.toEmbedding ((rootNeighbors hn).powersetCard 2) =
      N.powersetCard 2 := by
    rw [← hN, Finset.powersetCard_map]
    rfl
  unfold rootSpokes
  rw [root_mapGraph_insert_image,root_mapGraph_sdiff,hpair,hM]
  change (N.powersetCard 2 \ M).image (insert (f (rootVertex hn 0))) = _
  rw [h0]

/-- For an actual maximal degree-eight or degree-nine vertex, an ambient
permutation maps the canonical zero to the center and its canonical
five-neighbor set onto its shadow. The inverse permutation transports
the entire hypergraph, retaining saturation, size and the exact cap. -/
theorem high_center_root_normalized {n : ℕ} (hn : 6≤n)
    (E : Hypergraph (Fin n)) (hs : BergeSixStarSaturated E)
    (v : Fin n) (hv : degree E v=8 ∨ degree E v=9)
    (hmax : ∀ u,degree E u≤degree E v) :
    ∃ t : Fin 3, ∃ f : Equiv.Perm (Fin n),
      let G := mapGraph f.symm.toEmbedding E
      f (rootVertex hn 0)=v ∧
      BergeSixStarSaturated G ∧ G.card=E.card ∧
      shadowNeighbors G (rootVertex hn 0)=rootNeighbors hn ∧
      incident G (rootVertex hn 0)=rootSpokes hn t ∧
      degree G (rootVertex hn 0)=rootCap t ∧
      (∀ u,degree G u≤rootCap t) ∧
      rootSpokes hn t ⊆ G ∧ G⊆rootSpokes hn t ∪ rootOptional hn := by
  classical
  obtain ⟨M,hN,hsub,hM,hinc⟩ := high_center_exact_spokes E hs.1 hs.2.1 v hv
  let N := shadowNeighbors E v
  change N.card=5 at hN
  change M⊆N.powersetCard 2 at hsub
  change incident E v=(N.powersetCard 2 \ M).image (insert v) at hinc
  obtain ⟨t,f,h0,hnmap,hmmap,ht⟩ := missing_pairs_canonical_labels hn v N M
    (not_mem_own_shadow E v) hN hsub (by omega)
  let G := mapGraph f.symm.toEmbedding E
  have hg : BergeSixStarSaturated G := mapGraph_equiv_saturated f.symm E hs
  have hback : mapGraph f.toEmbedding G=E := mapGraph_equiv_inverse f.symm E
  have hcap : degree E v=rootCap t := by
    rcases ht with ⟨ht,hcard⟩ | ⟨ht,hcard⟩
    · simp [rootCap,ht]
      omega
    · simp [rootCap,ht]
      omega
  have hi := root_incident_map f.toEmbedding G (rootVertex hn 0)
  change incident (mapGraph f.toEmbedding G) (f (rootVertex hn 0)) =
      mapGraph f.toEmbedding (incident G (rootVertex hn 0)) at hi
  rw [hback,h0,hinc,← root_spokes_transport hn t f v N M h0 hnmap hmmap] at hi
  have hi' : incident G (rootVertex hn 0)=rootSpokes hn t := by
    have h := congrArg (mapGraph f.symm.toEmbedding) hi.symm
    simpa only [mapGraph_equiv_inverse] using h
  have hsh := root_shadow_map f.toEmbedding G (rootVertex hn 0)
  change shadowNeighbors (mapGraph f.toEmbedding G) (f (rootVertex hn 0)) =
      (shadowNeighbors G (rootVertex hn 0)).map f.toEmbedding at hsh
  rw [hback,h0] at hsh
  change N = (shadowNeighbors G (rootVertex hn 0)).map f.toEmbedding at hsh
  rw [← hnmap] at hsh
  have hsh' := Finset.map_injective f.toEmbedding hsh.symm
  have hd : ∀ u, degree G u=degree E (f u) := by
    intro u
    have h := root_degree_map f.toEmbedding G u
    rw [hback] at h
    exact h.symm
  have hdc : degree G (rootVertex hn 0)=rootCap t := by rw [hd,h0,hcap]
  refine ⟨t,f,h0,hg,mapGraph_card _ _,hsh',hi',hdc,
    fun u => (hd u).trans_le (hcap ▸ hmax (f u)),?_,?_⟩
  · rw [← hi']
    exact Finset.filter_subset _ _
  · intro e he
    by_cases h : rootVertex hn 0∈e
    · apply Finset.mem_union_left
      rw [← hi']
      exact Finset.mem_filter.mpr ⟨he,h⟩
    · apply Finset.mem_union_right
      exact Finset.mem_powersetCard.mpr ⟨fun u hu =>
        Finset.mem_erase.mpr ⟨fun hh => h (hh ▸ hu),Finset.mem_univ _⟩,hg.1 e he⟩

/-- Both target orders reduce to an actual normalized saturated graph
of one of the three canonical root types. -/
theorem small_target_root_normalized {n : ℕ} (hn : 6≤n)
    (E : Hypergraph (Fin n)) (hs : BergeSixStarSaturated E)
    (ht : SmallTarget E) :
    ∃ t : Fin 3, ∃ G : Hypergraph (Fin n),
      BergeSixStarSaturated G ∧ G.card=E.card ∧
      shadowNeighbors G (rootVertex hn 0)=rootNeighbors hn ∧
      incident G (rootVertex hn 0)=rootSpokes hn t ∧
      (∀ u,degree G u≤rootCap t) ∧
      rootSpokes hn t⊆G ∧ G⊆rootSpokes hn t ∪ rootOptional hn := by
  obtain ⟨v,hv,hmax⟩ := small_target_max_high E hs ht
  obtain ⟨t,f,_,hg,hcard,hshadow,hinc,_,hcap,hI,hA⟩ :=
    high_center_root_normalized hn E hs v hv hmax
  exact ⟨t,mapGraph f.symm.toEmbedding E,hg,hcard,hshadow,hinc,hcap,hI,hA⟩

end CampaignII.Berge.LocalObstruction
#print axioms CampaignII.Berge.LocalObstruction.high_center_root_normalized
#print axioms CampaignII.Berge.LocalObstruction.small_target_root_normalized
