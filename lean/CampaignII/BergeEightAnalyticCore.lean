import CampaignII.BergeEightAnalyticCut

/-! Local incidence bounds around the four-core of a strong wide vertex. -/
namespace CampaignII.Berge.EightAnalytic
open Finset TenAnalytic
open scoped BigOperators
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- Edges with exactly one vertex in S, namely x, and avoiding w. -/
def singleCoreEdges (E : Hypergraph V) (w : V) (S : Finset V) (x : V) : Hypergraph V :=
  (incident E x).filter (fun e => (e∩S).card=1 ∧ w∉e)

def singleCoreCount (E : Hypergraph V) (w : V) (S : Finset V) (x : V) : ℕ :=
  (singleCoreEdges E w S x).card

/-- Any edge through w and a core vertex stays in the core plus w. -/
theorem core_spoke_inside (E : Hypergraph V) (w : V) (S p : Finset V)
    (L : Hypergraph V) (hd : Disjoint S p) (hLsub : L⊆S.powersetCard 2)
    (hlink : ((incident E w).image fun e => e.erase w)=L∪{p})
    (x : V) (hx : x∈S) (hxw : x≠w)
    (e : Finset V) (he : e∈E) (hwe : w∈e) (hxe : x∈e) :
    e.erase w⊆S := by
  have h := edge_erased_mem_link E w e he hwe
  rw [hlink] at h
  rcases Finset.mem_union.mp h with h|h
  · exact (Finset.mem_powersetCard.mp (hLsub h)).1
  · have hp : x∈p := (Finset.mem_singleton.mp h) ▸ Finset.mem_erase.mpr ⟨hxw,hxe⟩
    exact False.elim ((Finset.disjoint_left.mp hd) hx hp)

theorem core_codegree_filter (E : Hypergraph V) (w : V) (S p : Finset V)
    (L : Hypergraph V) (hd : Disjoint S p)
    (hlink : ((incident E w).image fun e => e.erase w)=L∪{p})
    (x : V) (hx : x∈S) (hxw : x≠w) :
    codegree E w x=(L.filter (fun r => x∈r)).card := by
  rw [codegree_eq_link_filter E w x hxw,hlink,Finset.filter_union]
  have h : ({p}:Hypergraph V).filter (fun r => x∈r)=∅ := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_singleton,Finset.not_mem_empty,iff_false]
    rintro ⟨rfl,hr⟩
    exact (Finset.disjoint_left.mp hd) hx hr
  rw [h,Finset.union_empty]

theorem core_codegree_bounds (E : Hypergraph V) (w : V) (S p : Finset V)
    (L : Hypergraph V) (hS : S.card=4) (hd : Disjoint S p)
    (hLsub : L⊆S.powersetCard 2) (hLc : 5≤L.card)
    (hlink : ((incident E w).image fun e => e.erase w)=L∪{p})
    (x : V) (hx : x∈S) (hxw : x≠w) :
    2≤codegree E w x ∧ codegree E w x≤3 := by
  classical
  let P := S.powersetCard 2
  let F := P.filter (fun r => x∈r)
  let G := L.filter (fun r => x∈r)
  have hP : P.card=6 := by simp [P,Finset.card_powersetCard,hS,Nat.choose]
  have hF : F.card=3 := by
    dsimp [F,P]
    rw [complete_pairs_filter_card S x hx,hS]
  have hG : G⊆F := by
    intro r hr
    obtain ⟨hrL,hrx⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hLsub hrL,hrx⟩
  have hInt : L∩F=G := by
    ext r
    constructor
    · intro hr
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp hr).1,
        (Finset.mem_filter.mp (Finset.mem_inter.mp hr).2).2⟩
    · intro hr
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hr).1,hG hr⟩
  have hUnion : (L∪F).card≤P.card :=
    Finset.card_le_card (Finset.union_subset hLsub (Finset.filter_subset _ _))
  have hc := Finset.card_union_add_card_inter L F
  rw [hInt,hF] at hc
  rw [hP] at hUnion
  have hg := Finset.card_le_card hG
  rw [hF] at hg
  rw [core_codegree_filter E w S p L hd hlink x hx hxw]
  change 2≤G.card ∧ G.card≤3
  omega

/-- If all common incident edges have their third vertex in T, then the
codegree is bounded by the number of vertices of T. -/
theorem codegree_le_third_set (E : Hypergraph V) (v u : V) (huv : u≠v)
    (T : Finset V) (huT : u∉T) (hunif : ThreeUniform E)
    (hT : ∀ e∈E, v∈e → u∈e → e.erase v⊆insert u T) :
    codegree E v u≤T.card := by
  rw [codegree_eq_link_filter E v u huv]
  have hsub : (((incident E v).image fun e => e.erase v).filter fun r => u∈r)⊆
      (((insert u T).powersetCard 2).filter fun r => u∈r) := by
    intro r hr
    obtain ⟨hr,hur⟩ := Finset.mem_filter.mp hr
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨heE,hve⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨hT e heE hve (Finset.mem_erase.mp hur).2,by
        rw [Finset.card_erase_of_mem hve,hunif e heE]⟩,hur⟩
  have hc := Finset.card_le_card hsub
  rw [complete_pairs_filter_card _ u (Finset.mem_insert_self _ _),
    Finset.card_insert_of_not_mem huT] at hc
  simpa using hc

theorem core_internal_shadow (E : Hypergraph V) (hu : ThreeUniform E)
    (w : V) (S p : Finset V) (L : Hypergraph V) (hd : Disjoint S p)
    (hLsub : L⊆S.powersetCard 2)
    (hlink : ((incident E w).image fun e => e.erase w)=L∪{p})
    (x : V) (hx : x∈S) (hxw : x≠w) :
    codegree E w x≤(shadowNeighbors E x∩S).card := by
  apply codegree_le_third_set E w x hxw _ (fun h => not_mem_own_shadow E x
    (Finset.mem_inter.mp h).1) hu
  intro e he hw heX y hy
  by_cases hyx : y=x
  · exact Finset.mem_insert.mpr (Or.inl hyx)
  · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
      ⟨shadow_of_edge E e he x y heX (Finset.mem_erase.mp hy).2 hyx,
        core_spoke_inside E w S p L hd hLsub hlink x hx hxw e he hw heX hy⟩)

theorem singleCore_edge_outside (E : Hypergraph V) (w : V) (S : Finset V)
    (x : V) (hx : x∈S) (e : Finset V) (he : e∈singleCoreEdges E w S x) :
    e.erase x⊆univ\insert w S := by
  obtain ⟨heI,hcard,hw⟩ := Finset.mem_filter.mp he
  have hxe := (Finset.mem_filter.mp heI).2
  have heq : e∩S={x} := Finset.eq_of_subset_of_card_le
    (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hxe,hx⟩)) (by simp [hcard]) |>.symm
  intro y hy
  obtain ⟨hyx,hye⟩ := Finset.mem_erase.mp hy
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro h
  rcases Finset.mem_insert.mp h with h|h
  · exact hw (h ▸ hye)
  · have hxy : y∈({x}:Finset V) := heq ▸ Finset.mem_inter.mpr ⟨hye,h⟩
    exact hyx (Finset.mem_singleton.mp hxy)

theorem singleCore_pair_bound (E : Hypergraph V) (hu : ThreeUniform E)
    (w : V) (S : Finset V) (x : V) (hx : x∈S) :
    singleCoreCount E w S x≤
      (shadowNeighbors E x∩(univ\insert w S)).card.choose 2 := by
  apply incident_pair_bound (singleCoreEdges E w S x) x _
  · intro e he
    exact hu e (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
  · intro e he
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  · intro e he y hy
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨e,(Finset.mem_filter.mp he).1,hy⟩,singleCore_edge_outside E w S x hx e he hy⟩

theorem singleCore_add_codegree (E : Hypergraph V) (w : V) (S : Finset V)
    (x : V) : singleCoreCount E w S x+codegree E w x≤degree E x := by
  classical
  let A := singleCoreEdges E w S x
  let B := (incident E x).filter (fun e => w∈e)
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e heA heB
    exact (Finset.mem_filter.mp heA).2.2 (Finset.mem_filter.mp heB).2
  have hc := Finset.card_le_card (show A∪B⊆incident E x from
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint hd] at hc
  change singleCoreCount E w S x+codegree E x w≤degree E x at hc
  rwa [codegree_symm] at hc

/-- At a narrow core vertex, all two-exterior edges share a single
pair, and there is no such edge at codegree three. -/
theorem narrow_singleCore_bound (E : Hypergraph V) (hu : ThreeUniform E)
    (w : V) (S : Finset V) (hwS : w∉S) (x : V) (hx : x∈S)
    (hwx : w∈shadowNeighbors E x) (hnar : sdeg E x≤5)
    (hc : 2≤codegree E w x) (hC : codegree E w x≤(shadowNeighbors E x∩S).card) :
    singleCoreCount E w S x≤1 ∧
      (codegree E w x=3 → singleCoreCount E w S x=0) := by
  classical
  let U := shadowNeighbors E x∩S
  let T := shadowNeighbors E x∩(univ\insert w S)
  have hdis : Disjoint U T := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy').2).2
      (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2)
  have hnot : w∉U∪T := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · exact hwS (Finset.mem_inter.mp h).2
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (Finset.mem_insert_self _ _)
  have hsub : insert w (U∪T)⊆shadowNeighbors E x :=
    Finset.insert_subset hwx (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_not_mem hnot,Finset.card_union_of_disjoint hdis] at hcard
  change U.card+T.card+1≤sdeg E x at hcard
  change codegree E w x≤U.card at hC
  have hb := singleCore_pair_bound E hu w S x hx
  change singleCoreCount E w S x≤T.card.choose 2 at hb
  have hcases : T.card=0 ∨ T.card=1 ∨ T.card=2 := by omega
  rcases hcases with h|h|h <;> rw [h] at hb <;> norm_num [Nat.choose] at hb <;> omega

end CampaignII.Berge.EightAnalytic
#print axioms CampaignII.Berge.EightAnalytic.core_codegree_bounds
#print axioms CampaignII.Berge.EightAnalytic.core_internal_shadow
#print axioms CampaignII.Berge.EightAnalytic.narrow_singleCore_bound
