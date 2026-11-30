import CampaignII.BergeCliqueRoot2Chunk29

namespace CampaignII.Berge.LocalObstruction
open BlockNumeric Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def cliqueRoot2Node149Rules : Array (Rule 8) := #[
⟨72568841207940, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 4, 5), (0, 2, 4), (3, 4, 5), (0, 4, 5), (2, 4, 6)]⟩⟩,
⟨2199033741760, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 5), (1, 2, 3), (0, 2, 4), (0, 2, 5), (2, 4, 6)]⟩⟩,
⟨2200164139140, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 4, 5), (0, 2, 4), (1, 3, 4), (0, 4, 5), (2, 4, 6)]⟩⟩,
⟨142937585385604, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 4, 5), (0, 2, 4), (3, 4, 6), (0, 4, 5), (2, 4, 6)]⟩⟩,
⟨283675073740932, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 4, 5), (0, 2, 4), (3, 4, 7), (0, 4, 5), (2, 4, 6)]⟩⟩,
⟨18016598606512260, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 1, 4), (1, 4, 5), (0, 2, 4), (0, 4, 5), (2, 4, 6), (4, 6, 7)]⟩⟩,
⟨72567834574980, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 3, 4), (0, 2, 4), (3, 4, 5), (0, 4, 5), (2, 4, 6)]⟩⟩,
⟨72569914949764, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 6), (3, 4, 5), (0, 4, 5), (1, 4, 6)]⟩⟩,
⟨142938659127428, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 6), (3, 4, 6), (0, 4, 5), (1, 4, 6)]⟩⟩,
⟨283676147482756, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 6), (3, 4, 7), (0, 4, 5), (1, 4, 6)]⟩⟩,
⟨18016599680254084, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 4), (0, 1, 4), (2, 4, 6), (0, 4, 5), (1, 4, 6), (4, 6, 7)]⟩⟩,
⟨34496053262, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩,
⟨2336464306624, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 3), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 4, 6)]⟩⟩,
⟨3298536980928, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 4), (1, 2, 3), (0, 2, 3), (2, 4, 5), (0, 2, 5), (2, 4, 6)]⟩⟩,
⟨2199029547456, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 4), (1, 2, 3), (0, 2, 4), (0, 2, 5), (2, 4, 6)]⟩⟩,
⟨2267744829888, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 3), (2, 3, 4), (0, 2, 4), (0, 2, 5), (2, 4, 6)]⟩⟩,
⟨3223322638, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 4), (1, 2, 3), (0, 1, 3), (1, 4, 5), (0, 1, 5), (1, 4, 6)]⟩⟩,
⟨2216689678, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (1, 3, 4), (0, 1, 4), (0, 1, 5), (1, 4, 6)]⟩⟩,
⟨18086966276948100, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 6), (3, 4, 5), (0, 4, 5), (4, 6, 7)]⟩⟩,
⟨213305255821444, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 4, 5), (0, 1, 4), (0, 2, 4), (3, 4, 6), (3, 4, 5), (2, 4, 6)]⟩⟩,
⟨354042744176772, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 4, 5), (0, 1, 4), (0, 2, 4), (3, 4, 7), (3, 4, 5), (2, 4, 6)]⟩⟩,
⟨37383397441984, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 4), (1, 2, 3), (0, 2, 3), (2, 4, 6), (0, 2, 5), (2, 6, 7)]⟩⟩,
⟨18016597599879300, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 6), (1, 3, 4), (0, 4, 5), (4, 6, 7)]⟩⟩,
⟨142936578752644, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 3, 4), (0, 2, 4), (3, 4, 6), (0, 4, 5), (2, 4, 6)]⟩⟩,
⟨283674067107972, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 3, 4), (0, 2, 4), (3, 4, 7), (0, 4, 5), (2, 4, 6)]⟩⟩,
⟨424411488354436, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 6), (3, 4, 7), (0, 4, 5), (3, 4, 6)]⟩⟩,
⟨18157335021125764, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 6), (3, 4, 6), (0, 4, 5), (4, 6, 7)]⟩⟩,
⟨18298072509481092, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 6), (3, 4, 7), (0, 4, 5), (4, 6, 7)]⟩⟩
]
private theorem cliqueRoot2Node149Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node149Rules=true := by rfl
private def cliqueRoot2Node149Tree : CliqueTree := (CliqueTree.clique [(23, 1), (37, 12), (40, 13), (22, 14), (36, 15), (45, 21)] [⟨18506983007059968, [2, 17, 6, 23, 24, 22, 16, 0, 3, 4, 5, 7, 8, 9, 10, 19, 20, 18, 25, 26, 27]⟩, ⟨2251799813685248, []⟩, ⟨34493956096, [11]⟩])
private theorem cliqueRoot2Node149Tree_ok : cliqueTreeCheck 56 19 cliqueRoot2Node149Rules 2199025390030 20795307369431040 cliqueRoot2Node149Tree=true := by rfl
theorem cliqueRoot2Node149 : Excluded subtree8Codes 8 19 2199025390030 20795307369431040 :=
  excluded_of_clique_tree subtree8Codes subtree8Codes_inj cliqueRoot2Node149Rules cliqueRoot2Node149Rules_ok _ _ cliqueRoot2Node149Tree cliqueRoot2Node149Tree_ok

private def cliqueRoot2Node150Rules : Array (Rule 8) := #[
⟨140806209933378, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (2, 3, 4), (0, 3, 5), (3, 4, 6)]⟩⟩,
⟨281543698288706, 3, some ⟨![0, 1, 2, 4, 5, 7], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (2, 3, 4), (0, 3, 5), (3, 4, 7)]⟩⟩,
⟨2251868535263298, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (2, 3, 4), (0, 3, 5), (3, 6, 7)]⟩⟩,
⟨140737557565506, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (1, 3, 4), (0, 3, 5), (3, 4, 6)]⟩⟩,
⟨281475045920834, 3, some ⟨![0, 1, 2, 4, 5, 7], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (1, 3, 4), (0, 3, 5), (3, 4, 7)]⟩⟩,
⟨2251799882895426, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (1, 3, 4), (0, 3, 5), (3, 6, 7)]⟩⟩,
⟨35184382575040, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 5), (1, 2, 3), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩,
⟨18015566740619396, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 5), (2, 3, 4), (0, 4, 5), (4, 6, 7)]⟩⟩,
⟨211106234634306, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (3, 4, 5), (0, 3, 5), (3, 4, 6)]⟩⟩,
⟨351843722989634, 3, some ⟨![0, 1, 2, 4, 5, 7], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (3, 4, 5), (0, 3, 5), (3, 4, 7)]⟩⟩,
⟨2322168559964226, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (3, 4, 5), (0, 3, 5), (3, 6, 7)]⟩⟩,
⟨18085866765320324, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 5), (3, 4, 5), (0, 4, 5), (4, 6, 7)]⟩⟩,
⟨71470403321988, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 5), (3, 4, 5), (0, 4, 5), (1, 4, 6)]⟩⟩,
⟨2157969422, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 5), (1, 2, 3), (0, 1, 4), (0, 1, 5), (1, 4, 6)]⟩⟩,
⟨34370224142, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 5), (1, 2, 3), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩,
⟨1170378621060, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 5), (2, 3, 4), (0, 4, 5), (1, 4, 6)]⟩⟩,
⟨18015498088251524, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 5), (1, 3, 4), (0, 4, 5), (4, 6, 7)]⟩⟩,
⟨141839147499652, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 5), (3, 4, 6), (0, 4, 5), (1, 4, 6)]⟩⟩,
⟨282576635854980, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 5), (3, 4, 7), (0, 4, 5), (1, 4, 6)]⟩⟩,
⟨18015500168626308, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 4), (0, 1, 4), (2, 4, 5), (0, 4, 5), (1, 4, 6), (4, 6, 7)]⟩⟩,
⟨18084767320801412, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 3, 4), (0, 2, 4), (3, 4, 5), (0, 4, 5), (4, 6, 7)]⟩⟩,
⟨70439611170948, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 3, 4), (3, 4, 5), (0, 4, 5), (1, 4, 6)]⟩⟩,
⟨18084835973169284, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 3, 4), (3, 4, 5), (0, 4, 5), (4, 6, 7)]⟩⟩,
⟨211108380049540, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 4, 5), (0, 1, 4), (0, 2, 4), (3, 4, 6), (3, 4, 5), (1, 4, 6)]⟩⟩,
⟨351845868404868, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 4, 5), (0, 1, 4), (0, 2, 4), (3, 4, 7), (3, 4, 5), (1, 4, 6)]⟩⟩,
⟨18084769401176196, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 4, 6), (0, 2, 4), (3, 4, 5), (0, 4, 5), (4, 6, 7)]⟩⟩,
⟨18014467296100484, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 3, 4), (1, 3, 4), (0, 4, 5), (4, 6, 7)]⟩⟩,
⟨34428944398, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (1, 3, 4), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩,
⟨35321813139904, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 3), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩,
⟨35253093663168, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 3), (2, 3, 4), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩,
⟨34496053262, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩,
⟨2283798542, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 4, 6)]⟩⟩,
⟨36283885814208, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 4), (1, 2, 3), (0, 2, 3), (2, 4, 5), (0, 2, 5), (2, 6, 7)]⟩⟩,
⟨35184378380736, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 4), (1, 2, 3), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩,
⟨18155138145353860, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 4, 6), (0, 2, 4), (3, 4, 6), (0, 4, 5), (4, 6, 7)]⟩⟩,
⟨35435577358, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 4), (1, 2, 3), (0, 1, 3), (1, 4, 5), (0, 1, 5), (1, 6, 7)]⟩⟩,
⟨3223322638, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 4), (1, 2, 3), (0, 1, 3), (1, 4, 5), (0, 1, 5), (1, 4, 6)]⟩⟩,
⟨2153775118, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 4), (1, 2, 3), (0, 1, 4), (0, 1, 5), (1, 4, 6)]⟩⟩,
⟨34366029838, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 4), (1, 2, 3), (0, 1, 4), (0, 1, 5), (1, 6, 7)]⟩⟩,
⟨2216689678, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (1, 3, 4), (0, 1, 4), (0, 1, 5), (1, 4, 6)]⟩⟩,
⟨18296972997853316, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 4, 5), (3, 4, 7), (0, 4, 5), (4, 6, 7)]⟩⟩,
⟨422212467167298, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (3, 4, 7), (0, 3, 5), (3, 4, 6)]⟩⟩,
⟨2392537304141890, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (3, 4, 6), (0, 3, 5), (3, 6, 7)]⟩⟩,
⟨36509319182, 1, some ⟨![0, 2, 3, 4, 5, 6], ![(0, 1, 4), (1, 2, 3), (0, 1, 3), (1, 4, 6), (0, 1, 5), (1, 6, 7)]⟩⟩,
⟨18014469376475268, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 4, 6), (0, 2, 4), (2, 3, 4), (0, 4, 5), (4, 6, 7)]⟩⟩,
⟨2533274792497218, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 1, 3), (1, 2, 3), (0, 2, 3), (3, 4, 7), (0, 3, 5), (3, 6, 7)]⟩⟩,
⟨140808355348612, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 3, 4), (3, 4, 6), (0, 4, 5), (1, 4, 6)]⟩⟩,
⟨281545843703940, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 2, 4), (0, 1, 4), (2, 3, 4), (3, 4, 7), (0, 4, 5), (1, 4, 6)]⟩⟩,
⟨422214612582532, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 4, 6), (0, 2, 4), (3, 4, 7), (0, 4, 5), (3, 4, 6)]⟩⟩,
⟨18295875633709188, 4, some ⟨![0, 1, 2, 3, 5, 6], ![(0, 1, 4), (1, 4, 6), (0, 2, 4), (3, 4, 7), (0, 4, 5), (4, 6, 7)]⟩⟩
]
private theorem cliqueRoot2Node150Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node150Rules=true := by rfl
private def cliqueRoot2Node150Tree : CliqueTree := (CliqueTree.split [] 31
(CliqueTree.clique [(23, 13), (27, 31), (30, 36), (22, 37), (26, 39), (35, 43)] [⟨18508147949830144, [15, 21, 46, 47, 44, 12, 17, 18, 19, 23, 24, 25, 48, 34, 49]⟩, ⟨2251799813685248, []⟩, ⟨35321811042304, [28]⟩])
(CliqueTree.split [] 48
(CliqueTree.clique [(36, 1), (26, 4), (46, 9), (47, 41), (51, 45)] [⟨35184376283136, [33]⟩, ⟨35433480192, [35]⟩, ⟨18015498021109760, [40]⟩, ⟨8388608, []⟩, ⟨137438953472, []⟩, ⟨134217728, []⟩])
(CliqueTree.split [] 45
(CliqueTree.leaf [(23, 6), (37, 28), (36, 29), (40, 32), (22, 33)])
(CliqueTree.split [] 35
(CliqueTree.leaf [(23, 14), (26, 27), (27, 30), (30, 35), (22, 38)])
(CliqueTree.split [] 47
(CliqueTree.leaf [(36, 0), (26, 3), (46, 8), (51, 42)])
(CliqueTree.split [] 51
(CliqueTree.leaf [(36, 2), (26, 5), (46, 10)])
(CliqueTree.split [] 54
(CliqueTree.clique [] [⟨71537042391040, [26, 16, 20, 7, 22, 11]⟩, ⟨1073741824, []⟩, ⟨4194304, []⟩, ⟨137438953472, []⟩, ⟨134217728, []⟩, ⟨8388608, []⟩])
(CliqueTree.leaf []))))))))
private theorem cliqueRoot2Node150Tree_ok : cliqueTreeCheck 56 19 cliqueRoot2Node150Rules 2134478 20795307369431040 cliqueRoot2Node150Tree=true := by rfl
theorem cliqueRoot2Node150 : Excluded subtree8Codes 8 19 2134478 20795307369431040 :=
  excluded_of_clique_tree subtree8Codes subtree8Codes_inj cliqueRoot2Node150Rules cliqueRoot2Node150Rules_ok _ _ cliqueRoot2Node150Tree cliqueRoot2Node150Tree_ok

private def cliqueRoot2Node151Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node151Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node151Rules=true := by rfl
theorem cliqueRoot2Node151 : Excluded subtree8Codes 8 19 2134478 20797506392686592 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node151Rules cliqueRoot2Node151Rules_ok 2134478 20797506392686592 20797506392686592 41
    [] (by rfl) (by decide) cliqueRoot2Node149 cliqueRoot2Node150

private def cliqueRoot2Node152Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node152Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node152Rules=true := by rfl
theorem cliqueRoot2Node152 : Excluded subtree8Codes 8 19 2134478 20801904439197696 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node152Rules cliqueRoot2Node152Rules_ok 2134478 20801904439197696 20801904439197696 42
    [] (by rfl) (by decide) cliqueRoot2Node148 cliqueRoot2Node151

private def cliqueRoot2Node153Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node153Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node153Rules=true := by rfl
theorem cliqueRoot2Node153 : Excluded subtree8Codes 8 19 2134478 20801908734164992 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node153Rules cliqueRoot2Node153Rules_ok 2134478 20801908734164992 20801908734164992 32
    [] (by rfl) (by decide) cliqueRoot2Node147 cliqueRoot2Node152

private def cliqueRoot2Node154Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node154Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node154Rules=true := by rfl
theorem cliqueRoot2Node154 : Excluded subtree8Codes 8 19 2134478 20801909002600448 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node154Rules cliqueRoot2Node154Rules_ok 2134478 20801909002600448 20801909002600448 28
    [] (by rfl) (by decide) cliqueRoot2Node146 cliqueRoot2Node153

private def cliqueRoot2Node155Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node155Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node155Rules=true := by rfl
theorem cliqueRoot2Node155 : Excluded subtree8Codes 8 19 2134478 20802183880507392 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node155Rules cliqueRoot2Node155Rules_ok 2134478 20802183880507392 20802183880507392 38
    [] (by rfl) (by decide) cliqueRoot2Node145 cliqueRoot2Node154

private def cliqueRoot2Node156Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node156Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node156Rules=true := by rfl
theorem cliqueRoot2Node156 : Excluded subtree8Codes 8 19 2134478 20802184417378304 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node156Rules cliqueRoot2Node156Rules_ok 2134478 20802184417378304 20802184417378304 29
    [] (by rfl) (by decide) cliqueRoot2Node144 cliqueRoot2Node155

private def cliqueRoot2Node157Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node157Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node157Rules=true := by rfl
theorem cliqueRoot2Node157 : Excluded subtree8Codes 8 19 2134478 20802734173192192 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node157Rules cliqueRoot2Node157Rules_ok 2134478 20802734173192192 20802734173192192 39
    [] (by rfl) (by decide) cliqueRoot2Node143 cliqueRoot2Node156

private def cliqueRoot2Node158Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node158Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node158Rules=true := by rfl
theorem cliqueRoot2Node158 : Excluded subtree8Codes 8 19 2134478 20802734189969408 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node158Rules cliqueRoot2Node158Rules_ok 2134478 20802734189969408 20802734189969408 24
    [] (by rfl) (by decide) cliqueRoot2Node142 cliqueRoot2Node157

private def cliqueRoot2Node159Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node159Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node159Rules=true := by rfl
theorem cliqueRoot2Node159 : Excluded subtree8Codes 8 19 2134478 20802734223523840 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node159Rules cliqueRoot2Node159Rules_ok 2134478 20802734223523840 20802734223523840 25
    [] (by rfl) (by decide) cliqueRoot2Node141 cliqueRoot2Node158

end CampaignII.Berge.LocalObstruction
