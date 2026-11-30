import CampaignII.BergeRootLabeling
import Mathlib.Tactic.FinCases

/-! Canonical root patterns for the three possible missing-pair families. -/
namespace CampaignII.Berge.LocalObstruction
open Finset Padding

def rootVertex {n : ℕ} (hn : 6 ≤ n) (i : Fin 6) : Fin n := Fin.castLE hn i

def rootNeighbors {n : ℕ} (hn : 6 ≤ n) : Finset (Fin n) :=
  (Finset.univ.erase (0 : Fin 6)).map (Fin.castLEEmb hn)

def rootMissing {n : ℕ} (hn : 6 ≤ n) (t : Fin 3) : Hypergraph (Fin n) :=
  if t = 0 then {{rootVertex hn 1,rootVertex hn 2}}
  else if t = 1 then {{rootVertex hn 1,rootVertex hn 2},{rootVertex hn 1,rootVertex hn 3}}
  else {{rootVertex hn 1,rootVertex hn 2},{rootVertex hn 3,rootVertex hn 4}}

def rootSpokes {n : ℕ} (hn : 6 ≤ n) (t : Fin 3) : Hypergraph (Fin n) :=
  ((rootNeighbors hn).powersetCard 2 \ rootMissing hn t).image (insert (rootVertex hn 0))

def rootOptional {n : ℕ} (hn : 6 ≤ n) : Hypergraph (Fin n) :=
  (Finset.univ.erase (rootVertex hn 0)).powersetCard 3

def rootCap (t : Fin 3) : ℕ := if t = 0 then 9 else 8

private theorem root_map_pair {n : ℕ} (f : Equiv.Perm (Fin n)) (x y : Fin n) :
    (Finset.mapEmbedding f.toEmbedding) {x,y} = {f x,f y} := by
  change ({x,y}:Finset (Fin n)).map f.toEmbedding = _
  simp

private theorem root_neighbors_image {n : ℕ} (hn : 6 ≤ n)
    (N : Finset (Fin n)) (v : Fin n) (hv : v ∉ N) (f : Equiv.Perm (Fin n))
    (h0 : f (rootVertex hn 0) = v)
    (hP : ((Finset.univ : Finset (Fin 6)).map (Fin.castLEEmb hn)).map f.toEmbedding = insert v N) :
    (rootNeighbors hn).map f.toEmbedding = N := by
  unfold rootNeighbors
  rw [Finset.map_erase,Finset.map_erase,hP]
  change (insert v N).erase (f (rootVertex hn 0)) = N
  rw [h0,Finset.erase_insert hv]

private theorem pair_named {V : Type*} [DecidableEq V] (p : Finset V)
    (hp : p.card=2) (a : V) (ha : a∈p) :
    ∃ b : V, b≠a ∧ b∈p ∧ p={a,b} := by
  have hcard : (p.erase a).card=1 := by rw [Finset.card_erase_of_mem ha,hp]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hcard
  have hbm : b∈p.erase a := by rw [hb]; simp
  obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hbm
  exact ⟨b,hne,hm,by rw [← Finset.insert_erase ha,hb]⟩

/-- A canonical labeling sends the five first shadow labels bijectively
onto the shadow, and sends the prescribed missing pair(s) to the actual
missing pair family. The permutation is in the canonical-to-original
direction. -/
theorem missing_pairs_canonical_labels {n : ℕ} (hn : 6 ≤ n)
    (v : Fin n) (N : Finset (Fin n)) (M : Hypergraph (Fin n))
    (hv : v∉N) (hN : N.card=5) (hsub : M⊆N.powersetCard 2)
    (hM : M.card=1 ∨ M.card=2) :
    ∃ t : Fin 3, ∃ f : Equiv.Perm (Fin n),
      f (rootVertex hn 0)=v ∧
      (rootNeighbors hn).map f.toEmbedding=N ∧
      mapGraph f.toEmbedding (rootMissing hn t)=M ∧
      (t=0 ∧ M.card=1 ∨ t≠0 ∧ M.card=2) := by
  classical
  let P := insert v N
  have hP : P.card=6 := by dsimp [P]; rw [Finset.card_insert_of_not_mem hv,hN]
  have hvP : v∈P := by simp [P]
  have hnP : N⊆P := by intro x hx; exact Finset.mem_insert_of_mem hx
  rcases high_missing_types N M hsub hM with ⟨p,hp,hpN,hMp⟩ |
    ⟨p,q,hp,hq,hpN,hqN,hpq,hMp,hint⟩
  · obtain ⟨a,b,hab,hp'⟩ := Finset.card_eq_two.mp hp
    have ha : a∈N := hpN (by rw [hp']; simp)
    have hb : b∈N := hpN (by rw [hp']; simp)
    have hav : a≠v := fun h => hv (h ▸ ha)
    have hbv : b≠v := fun h => hv (h ▸ hb)
    let F : Fin 3 → Fin n := ![v,a,b]
    have hF : Function.Injective F := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact (hab hij).elim | exact (hab hij.symm).elim |
          exact (hav hij).elim | exact (hav hij.symm).elim |
          exact (hbv hij).elim | exact (hbv hij.symm).elim
    have hFP : ∀ i, F i∈P := by
      intro i
      fin_cases i <;> first | exact hvP | exact hnP ha | exact hnP hb
    obtain ⟨f,hf,hfP⟩ := extend_named_root hn (by decide : 3≤6) P hP v F hF hFP
    have hf0 : f (rootVertex hn 0)=v := hf (0:Fin 3)
    have hf1 : f (rootVertex hn 1)=a := hf (1:Fin 3)
    have hf2 : f (rootVertex hn 2)=b := hf (2:Fin 3)
    refine ⟨0,f,hf0,root_neighbors_image hn N v hv f hf0 hfP,?_,?_⟩
    · rw [hMp,hp']
      simp [rootMissing,mapGraph]
      change ({rootVertex hn 1,rootVertex hn 2} : Finset (Fin n)).map f.toEmbedding = {a,b}
      simp [hf1,hf2]
    · left
      exact ⟨rfl,by simp [hMp]⟩
  · rcases hint with hi|hd
    · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hi
      have haI : a∈p∩q := by rw [ha]; simp
      obtain ⟨hap,haq⟩ := Finset.mem_inter.mp haI
      obtain ⟨b,hba,hbp,hp'⟩ := pair_named p hp a hap
      obtain ⟨c,hca,hcq,hq'⟩ := pair_named q hq a haq
      have hbc : b≠c := by intro he; apply hpq; rw [hp',hq',he]
      have haN := hpN hap
      have hbN := hpN hbp
      have hcN := hqN hcq
      have hav : a≠v := fun h => hv (h ▸ haN)
      have hbv : b≠v := fun h => hv (h ▸ hbN)
      have hcv : c≠v := fun h => hv (h ▸ hcN)
      let F : Fin 4 → Fin n := ![v,a,b,c]
      have hF : Function.Injective F := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first | rfl | exact (hba hij).elim | exact (hba hij.symm).elim |
            exact (hca hij).elim | exact (hca hij.symm).elim |
            exact (hbc hij).elim | exact (hbc hij.symm).elim |
            exact (hav hij).elim | exact (hav hij.symm).elim |
            exact (hbv hij).elim | exact (hbv hij.symm).elim |
            exact (hcv hij).elim | exact (hcv hij.symm).elim
      have hFP : ∀ i,F i∈P := by
        intro i
        fin_cases i <;> first | exact hvP | exact hnP haN | exact hnP hbN | exact hnP hcN
      obtain ⟨f,hf,hfP⟩ := extend_named_root hn (by decide : 4≤6) P hP v F hF hFP
      have hf0 : f (rootVertex hn 0)=v := hf (0:Fin 4)
      have hf1 : f (rootVertex hn 1)=a := hf (1:Fin 4)
      have hf2 : f (rootVertex hn 2)=b := hf (2:Fin 4)
      have hf3 : f (rootVertex hn 3)=c := hf (3:Fin 4)
      refine ⟨1,f,hf0,root_neighbors_image hn N v hv f hf0 hfP,?_,?_⟩
      · rw [hMp,hp',hq']
        simp [rootMissing,mapGraph]
        change {({rootVertex hn 1,rootVertex hn 2} : Finset (Fin n)).map f.toEmbedding,
          ({rootVertex hn 1,rootVertex hn 3} : Finset (Fin n)).map f.toEmbedding} = {{a,b},{a,c}}
        simp [hf1,hf2,hf3]
      · right
        exact ⟨by decide,by rw [hMp]; exact Finset.card_eq_two.mpr ⟨p,q,hpq,rfl⟩⟩
    · obtain ⟨a,b,hab,hp'⟩ := Finset.card_eq_two.mp hp
      obtain ⟨c,d,hcd,hq'⟩ := Finset.card_eq_two.mp hq
      have hap : a∈p := by rw [hp']; simp
      have hbp : b∈p := by rw [hp']; simp
      have hcq : c∈q := by rw [hq']; simp
      have hdq : d∈q := by rw [hq']; simp
      have hdj := Finset.disjoint_left.mp hd
      have hac : a≠c := fun h => hdj hap (h ▸ hcq)
      have had : a≠d := fun h => hdj hap (h ▸ hdq)
      have hbc : b≠c := fun h => hdj hbp (h ▸ hcq)
      have hbd : b≠d := fun h => hdj hbp (h ▸ hdq)
      have haN := hpN hap
      have hbN := hpN hbp
      have hcN := hqN hcq
      have hdN := hqN hdq
      have hav : a≠v := fun h => hv (h ▸ haN)
      have hbv : b≠v := fun h => hv (h ▸ hbN)
      have hcv : c≠v := fun h => hv (h ▸ hcN)
      have hdv : d≠v := fun h => hv (h ▸ hdN)
      let F : Fin 5 → Fin n := ![v,a,b,c,d]
      have hF : Function.Injective F := by
        intro i j hij
        fin_cases i <;> fin_cases j <;>
          first | rfl | exact (hab hij).elim | exact (hab hij.symm).elim |
            exact (hac hij).elim | exact (hac hij.symm).elim |
            exact (had hij).elim | exact (had hij.symm).elim |
            exact (hbc hij).elim | exact (hbc hij.symm).elim |
            exact (hbd hij).elim | exact (hbd hij.symm).elim |
            exact (hcd hij).elim | exact (hcd hij.symm).elim |
            exact (hav hij).elim | exact (hav hij.symm).elim |
            exact (hbv hij).elim | exact (hbv hij.symm).elim |
            exact (hcv hij).elim | exact (hcv hij.symm).elim |
            exact (hdv hij).elim | exact (hdv hij.symm).elim
      have hFP : ∀ i,F i∈P := by
        intro i
        fin_cases i <;> first | exact hvP | exact hnP haN | exact hnP hbN | exact hnP hcN | exact hnP hdN
      obtain ⟨f,hf,hfP⟩ := extend_named_root hn (by decide : 5≤6) P hP v F hF hFP
      have hf0 : f (rootVertex hn 0)=v := hf (0:Fin 5)
      have hf1 : f (rootVertex hn 1)=a := hf (1:Fin 5)
      have hf2 : f (rootVertex hn 2)=b := hf (2:Fin 5)
      have hf3 : f (rootVertex hn 3)=c := hf (3:Fin 5)
      have hf4 : f (rootVertex hn 4)=d := hf (4:Fin 5)
      refine ⟨2,f,hf0,root_neighbors_image hn N v hv f hf0 hfP,?_,?_⟩
      · rw [hMp,hp',hq']
        simp [rootMissing,mapGraph]
        change {({rootVertex hn 1,rootVertex hn 2} : Finset (Fin n)).map f.toEmbedding,
          ({rootVertex hn 3,rootVertex hn 4} : Finset (Fin n)).map f.toEmbedding} = {{a,b},{c,d}}
        simp [hf1,hf2,hf3,hf4]
      · right
        exact ⟨by decide,by rw [hMp]; exact Finset.card_eq_two.mpr ⟨p,q,hpq,rfl⟩⟩

end CampaignII.Berge.LocalObstruction
#print axioms CampaignII.Berge.LocalObstruction.missing_pairs_canonical_labels
