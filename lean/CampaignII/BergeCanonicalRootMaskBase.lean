import CampaignII.BergeRootTransport
import CampaignII.BergeLocalObstructionSubtree8

/-! Exact lexicographic code universes and root masks from the six
frozen local obstruction certificates. -/
namespace CampaignII.Berge.LocalObstruction
open BlockNumeric Finset
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def root9CodesList : List (Code 9) := [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 1, 6), (0, 1, 7), (0, 1, 8), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 2, 6), (0, 2, 7), (0, 2, 8), (0, 3, 4), (0, 3, 5), (0, 3, 6), (0, 3, 7), (0, 3, 8), (0, 4, 5), (0, 4, 6), (0, 4, 7), (0, 4, 8), (0, 5, 6), (0, 5, 7), (0, 5, 8), (0, 6, 7), (0, 6, 8), (0, 7, 8), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 7), (1, 2, 8), (1, 3, 4), (1, 3, 5), (1, 3, 6), (1, 3, 7), (1, 3, 8), (1, 4, 5), (1, 4, 6), (1, 4, 7), (1, 4, 8), (1, 5, 6), (1, 5, 7), (1, 5, 8), (1, 6, 7), (1, 6, 8), (1, 7, 8), (2, 3, 4), (2, 3, 5), (2, 3, 6), (2, 3, 7), (2, 3, 8), (2, 4, 5), (2, 4, 6), (2, 4, 7), (2, 4, 8), (2, 5, 6), (2, 5, 7), (2, 5, 8), (2, 6, 7), (2, 6, 8), (2, 7, 8), (3, 4, 5), (3, 4, 6), (3, 4, 7), (3, 4, 8), (3, 5, 6), (3, 5, 7), (3, 5, 8), (3, 6, 7), (3, 6, 8), (3, 7, 8), (4, 5, 6), (4, 5, 7), (4, 5, 8), (4, 6, 7), (4, 6, 8), (4, 7, 8), (5, 6, 7), (5, 6, 8), (5, 7, 8), (6, 7, 8)]

def root9Codes (i : Fin 84) : Code 9 :=
  root9CodesList.get ⟨i.val, by simpa only [root9CodesList,List.length_cons,List.length_nil] using i.isLt⟩

theorem root9CodesList_nodup : root9CodesList.Nodup := by decide

theorem root9Codes_sorted : ∀ i, Sorted (root9Codes i) := by decide

theorem root9Codes_inj : Function.Injective (fun i => decode (root9Codes i)) := by
  intro i j h
  have he := decode_injective (root9Codes_sorted i) (root9Codes_sorted j) h
  unfold root9Codes at he
  have hh := root9CodesList_nodup.get_inj_iff.mp he
  exact Fin.ext (congrArg Fin.val hh)

def rootMask8 (t : Fin 3) : ℕ :=
  if t=0 then 39374 else if t=1 then 39372 else 37326

def rootMask9 (t : Fin 3) : ℕ :=
  if t=0 then 287630 else if t=1 then 287628 else 279438

def rootOptionalMask8 : ℕ := 72057594035830784
def rootOptionalMask9 : ℕ := 19342813113834066526863360

theorem root_index_union {n N : ℕ} (codes : Fin N → Code n) (I A : ℕ) :
    indexGraph codes (maskSet N (I ||| A)) =
      indexGraph codes (maskSet N I) ∪ indexGraph codes (maskSet N A) := by
  have he : maskSet N (I ||| A) = maskSet N I ∪ maskSet N A := by
    ext i
    rw [mem_mask_union,Finset.mem_union]
  rw [he,indexGraph,Finset.image_union]
  rfl

/-- Obtain the literal index model directly from containment in the
decoded fixed/optional root masks, with no assumption about a solver. -/
theorem root_model_of_literal {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i)))
    (G : Hypergraph (Fin n)) (hcard : G.card=m)
    (hf : ¬HasBergeSixStar G) (hc : ∀ v,degree G v≤cap)
    (I A : ℕ) (hI : indexGraph codes (maskSet N I)⊆G)
    (hA : G⊆indexGraph codes (maskSet N (I ||| A))) :
    ∃ F : Finset (Fin N), StarFreeModel codes cap m F ∧
      maskSet N I⊆F ∧ F⊆maskSet N (I ||| A) := by
  classical
  let F := (univ : Finset (Fin N)).filter (fun i => decode (codes i)∈G)
  have heq : indexGraph codes F=G := by
    ext e
    constructor
    · intro he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hi).2
    · intro he
      obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp (hA he)
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,heq.symm ▸ he⟩,heq⟩
  have hFcard : F.card=m := by
    rw [← hcard,← heq,indexGraph,Finset.card_image_of_injective _ hinj]
  refine ⟨F,⟨hFcard,heq.symm ▸ hf,fun v => heq.symm ▸ hc v⟩,?_,?_⟩
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hI (Finset.mem_image.mpr ⟨i,hi,rfl⟩)⟩
  · intro i hi
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp (hA (Finset.mem_filter.mp hi).2)
    exact hinj he ▸ hj


end CampaignII.Berge.LocalObstruction
#print axioms CampaignII.Berge.LocalObstruction.root9Codes_inj
#print axioms CampaignII.Berge.LocalObstruction.root_model_of_literal
