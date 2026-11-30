import CampaignII.BergeCounterSemantics

/-! A checked tagged-block interface for concatenating the exact retained
clauses without evaluating the complete CNF in a single kernel step. -/
namespace CampaignII.Berge.RUP
open Std.Sat

theorem tagged_blocks_eval (a : Nat → Bool)
    (blocks : List (List (Bool × Clause)))
    (h : ∀ b ∈ blocks, CNF.eval a ((b.filter Prod.fst).map Prod.snd)=true) :
    CNF.eval a ((blocks.flatten.filter Prod.fst).map Prod.snd)=true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
  obtain ⟨hflat,htag⟩ := List.mem_filter.mp hr
  obtain ⟨b,hb,hrb⟩ := List.mem_flatten.mp hflat
  exact List.all_eq_true.mp (h b hb) _ (List.mem_map.mpr
    ⟨r,List.mem_filter.mpr ⟨hrb,htag⟩,rfl⟩)

end CampaignII.Berge.RUP
#print axioms CampaignII.Berge.RUP.tagged_blocks_eval
