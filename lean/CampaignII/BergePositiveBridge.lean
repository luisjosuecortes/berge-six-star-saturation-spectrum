import CampaignII.BergeCompletePadding
import CampaignII.BergeDeficit7
import CampaignII.BergeDeficit9
import CampaignII.BergeDeficit11
import CampaignII.BergeDeficit12

/-! Arithmetic and padding bridge for the positive six-divisible spectrum.
The finite seed obligations are separated from the arbitrary-order argument.
The four earlier witness tables are imported as proved theorems. -/

namespace CampaignII.Berge.Positive

open Padding

def Realized (q m : ℕ) : Prop :=
  ∃ E : Hypergraph (Fin (6*q)), BergeSixStarSaturated E ∧ E.card = m

def FullRealized (q m : ℕ) : Prop :=
  ∃ E : Hypergraph (Fin (6*q)), BergeSixStarSaturated E ∧ FullRank E ∧ E.card = m

theorem realized_pad {q0 q m : ℕ} (h : q0 ≤ q) (hE : Realized q0 m) :
    Realized q (m+20*(q-q0)) := by
  obtain ⟨E, hs, hc⟩ := hE
  obtain ⟨F, ht, hf, _⟩ := exists_saturated_padding E h hs
  exact ⟨F, ht, by rw [hf, hc]⟩

def sumEquiv (q r : ℕ) : (Fin (6*q) ⊕ Fin (6*r)) ≃ Fin (6*(q+r)) :=
  finSumFinEquiv.trans (Equiv.cast (congrArg Fin (show 6*q+6*r=6*(q+r) by omega)))

/-- Add a full-rank saturated summand, without assuming the base is full rank. -/
theorem realized_add_full {q r m k : ℕ} (hE : Realized q m)
    (hF : FullRealized r k) : Realized (q+r) (m+k) := by
  obtain ⟨E, hE, hEc⟩ := hE
  obtain ⟨F, hF, hR, hFc⟩ := hF
  let g := sumEquiv q r
  refine ⟨mapGraph g.toEmbedding (disjointUnion E F), ?_, ?_⟩
  · exact mapGraph_equiv_saturated g _ (disjointUnion_saturated E F hE hF hR)
  · rw [mapGraph_card, disjointUnion_card E F hE.1, hEc, hFc]

theorem full_realized_add {q r m k : ℕ} (hE : FullRealized q m)
    (hF : FullRealized r k) : FullRealized (q+r) (m+k) := by
  obtain ⟨E, hE, hER, hEc⟩ := hE
  obtain ⟨F, hF, hFR, hFc⟩ := hF
  let g := sumEquiv q r
  refine ⟨mapGraph g.toEmbedding (disjointUnion E F), ?_, ?_, ?_⟩
  · exact mapGraph_equiv_saturated g _ (disjointUnion_saturated E F hE hF hFR)
  · exact mapGraph_equiv_fullRank g _ (disjointUnion_fullRank E F hER hFR)
  · rw [mapGraph_card, disjointUnion_card E F hE.1, hEc, hFc]

theorem full_realized_one : FullRealized 1 20 :=
  ⟨completeSix, completeSix_saturated, completeSix_fullRank, completeSix_card⟩

theorem extremal_realized (q : ℕ) (hq : 1 ≤ q) : Realized q (20*q) := by
  have h := realized_pad hq (show Realized 1 20 from
    ⟨completeSix, completeSix_saturated, completeSix_card⟩)
  rw [show 20+20*(q-1)=20*q by omega] at h
  exact h

def BottomStart (b : ℕ) : ℕ := if b ≤ 3 then 3 else 4

def Bottom (q b : ℕ) : Prop := Realized q (10*q-4+b)

/-- The 20 finite sparse bases of B-bulk-direct.md, two per residue. -/
def BottomSeeds : Prop :=
  ∀ b : ℕ, b < 10 → Bottom (BottomStart b) b ∧ Bottom (BottomStart b+1) b

/-- The full-rank linear five-regular 12-vertex padding graph. -/
def SparsePadSeed : Prop := FullRealized 2 20

/-- The existing 12-vertex checked tables cover these four deficits. -/
def OldDeficit (d : ℕ) : Prop := d = 7 ∨ d = 9 ∨ d = 11 ∨ d = 12

/-- Exactly the remaining upper finite seed obligation, expressed at order 30.
Smaller realizations may be transported here by padding. No old table is
included in this hypothesis. -/
def UpperSeeds : Prop :=
  ∀ d : ℕ, 9 ≤ d → d ≤ 30 → ¬ OldDeficit d → Realized 5 (100-d)

theorem old_deficit_at_five (d : ℕ) (h : OldDeficit d) :
    Realized 5 (100-d) := by
  unfold OldDeficit at h
  rcases h with h | h | h | h <;> subst d
  · exact realized_pad (q0:=2) (q:=5) (by decide)
      (show Realized 2 33 from Coded.Deficit7.exists_saturated_deficit)
  · exact realized_pad (q0:=2) (q:=5) (by decide)
      (show Realized 2 31 from Coded.Deficit9.exists_saturated_deficit)
  · exact realized_pad (q0:=2) (q:=5) (by decide)
      (show Realized 2 29 from Coded.Deficit11.exists_saturated_deficit)
  · exact realized_pad (q0:=2) (q:=5) (by decide)
      (show Realized 2 28 from Coded.Deficit12.exists_saturated_deficit)

theorem bottom_add_sparse {q b : ℕ} (hq : 1 ≤ q) (h : Bottom q b)
    (hs : SparsePadSeed) : Bottom (q+2) b := by
  unfold Bottom at h ⊢
  have ht := realized_add_full h (show FullRealized 2 20 from hs)
  rw [show (10*q-4+b)+20=10*(q+2)-4+b by omega] at ht
  exact ht

theorem bottom_of_seeds (hbases : BottomSeeds) (hs : SparsePadSeed)
    {b q : ℕ} (hb : b < 10) (hq : BottomStart b ≤ q) : Bottom q b := by
  let s := BottomStart b
  have hspos : 1 ≤ s := by dsimp [s, BottomStart]; split <;> omega
  have hbase : Bottom s b ∧ Bottom (s+1) b := hbases b hb
  have hstep (k : ℕ) : Bottom (s+k) b ∧ Bottom (s+k+1) b := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using ih.2
      · have hp := bottom_add_sparse (q:=s+k) (b:=b) (by omega) ih.1 hs
        rw [show s+k+2=s+(k+1)+1 by omega] at hp
        exact hp
  have he : s+(q-s)=q := by change BottomStart b ≤ q at hq; omega
  have hp := (hstep (q-s)).1
  rw [he] at hp
  exact hp

/-- All smaller positive deficits from the finite order-30 upper seeds
and the four earlier order-12 theorems. -/
theorem upper_of_seeds (hU : UpperSeeds) {q d : ℕ} (hq : 5 ≤ q)
    (hd : d = 7 ∨ (9 ≤ d ∧ d ≤ 30)) :
    Realized q (20*q-d) := by
  have hd30 : d ≤ 30 := by rcases hd with hd | hd <;> omega
  have hbase : Realized 5 (100-d) := by
    by_cases h : OldDeficit d
    · exact old_deficit_at_five d h
    · have hn : 9 ≤ d := by
        rcases hd with hd | hd
        · exact False.elim (h (Or.inl hd))
        · exact hd.1
      exact hU d hn hd30 h
  have hp := realized_pad hq hbase
  rw [show (100-d)+20*(q-5)=20*q-d by omega] at hp
  exact hp

/-- The uniform bulk step. The arithmetic selects the sparse base and a
number of complete-six summands; it does not depend on a fixed deficit. -/
theorem bulk_of_seeds (hB : BottomSeeds) (hs : SparsePadSeed)
    {q m : ℕ} (hq : 5 ≤ q) (hmin : 10*q-4 ≤ m) (hmax : m ≤ 20*q)
    (hd : 31 ≤ 20*q-m) : Realized q m := by
  let t := m-(10*q-4)
  let c := t/10
  let b := t%10
  let p := q-c
  have htb : t=10*c+b := by dsimp [c,b]; omega
  have hb : b < 10 := by dsimp [b]; omega
  have hm : m=(10*q-4)+10*c+b := by dsimp [t] at htb; omega
  have hc : c ≤ q := by omega
  have hp : p+c=q := by dsimp [p]; omega
  have hps : BottomStart b ≤ p := by
    unfold BottomStart
    split <;> omega
  have hpq : p ≤ q := by dsimp [p]; omega
  have hpbase := bottom_of_seeds hB hs hb hps
  change Realized p (10*p-4+b) at hpbase
  have hpad := realized_pad hpq hpbase
  rw [show (10*p-4+b)+20*(q-p)=m by omega] at hpad
  exact hpad

/-- Exact positive-spectrum bridge at q>=5. Its only graph-existence premises
are the finite sparse and upper seeds, with the four old certificates already
discharged by imported theorems. -/
theorem positive_spectrum_of_seeds (hB : BottomSeeds) (hs : SparsePadSeed)
    (hU : UpperSeeds) {q m : ℕ} (hq : 5 ≤ q)
    (hm : (10*q-4 ≤ m ∧ m ≤ 20*q-9) ∨ m = 20*q-7 ∨ m = 20*q) :
    Realized q m := by
  rcases hm with hm | hm | hm
  · have hmax : m ≤ 20*q := by omega
    by_cases hd : 31 ≤ 20*q-m
    · exact bulk_of_seeds hB hs hq hm.1 hmax hd
    · have he := upper_of_seeds hU hq
        (d:=20*q-m) (Or.inr ⟨by omega, by omega⟩)
      rw [show 20*q-(20*q-m)=m by omega] at he
      exact he
  · rw [hm]
    exact upper_of_seeds hU hq (Or.inl rfl)
  · rw [hm]
    exact extremal_realized q (by omega)

#print axioms old_deficit_at_five
#print axioms bottom_of_seeds
#print axioms bulk_of_seeds
#print axioms positive_spectrum_of_seeds

end CampaignII.Berge.Positive
