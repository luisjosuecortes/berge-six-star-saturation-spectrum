import CampaignII.BergeCliqueBound
import CampaignII.BergeLocalObstructionChunks

namespace CampaignII.Berge.LocalObstruction
open Finset BlockNumeric

theorem excluded_of_clique_tree {n N cap m : ℕ} (codes : Fin N → Code n)
    (hinj : Function.Injective (fun i => decode (codes i)))
    (rules : Array (Rule n)) (hrules : rulesCheck codes cap rules=true)
    (I A : ℕ) (t : CliqueTree) (hc : cliqueTreeCheck N m rules I A t=true) :
    Excluded codes cap m I A := by
  intro F hF hI hA
  exact clique_tree_sound codes hinj rules hrules F hF I A t hI hA hc

end CampaignII.Berge.LocalObstruction
#print axioms CampaignII.Berge.LocalObstruction.excluded_of_clique_tree
