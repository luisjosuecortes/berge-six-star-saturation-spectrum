import CampaignII.BergeCliqueRoot1Chunk17

namespace CampaignII.Berge.LocalObstruction
open BlockNumeric Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def cliqueRoot1Node40Rules : Array (Rule 8) := #[
⟨343865825344, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 6), (2, 3, 4), (0, 3, 4), (0, 3, 5), (2, 3, 6)]⟩⟩,
⟨2252143411075136, 3, some ⟨![0, 2, 4, 5, 6, 7], ![(0, 2, 3), (2, 3, 4), (0, 3, 4), (0, 3, 5), (2, 3, 6), (3, 6, 7)]⟩⟩,
⟨619012167744, 3, some ⟨![0, 1, 2, 4, 5, 7], ![(0, 2, 3), (1, 3, 7), (2, 3, 4), (0, 3, 4), (0, 3, 5), (2, 3, 7)]⟩⟩,
⟨2252418288982080, 3, some ⟨![0, 2, 4, 5, 6, 7], ![(0, 2, 3), (2, 3, 4), (0, 3, 4), (0, 3, 5), (3, 6, 7), (2, 3, 7)]⟩⟩,
⟨68769808832, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 7), (2, 3, 4), (0, 2, 4), (0, 2, 5), (1, 2, 6)]⟩⟩,
⟨343731607616, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 5), (2, 3, 4), (0, 3, 4), (0, 3, 5), (2, 3, 6)]⟩⟩,
⟨618609514560, 3, some ⟨![0, 1, 2, 4, 5, 7], ![(0, 2, 3), (1, 3, 5), (2, 3, 4), (0, 3, 4), (0, 3, 5), (2, 3, 7)]⟩⟩,
⟨137459925440, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 4), (2, 3, 5), (0, 2, 4), (0, 2, 5), (1, 2, 6)]⟩⟩,
⟨412321055168, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 4), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 3, 6)]⟩⟩,
⟨687198962112, 2, some ⟨![0, 1, 3, 4, 5, 7], ![(0, 2, 3), (1, 2, 4), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 3, 7)]⟩⟩,
⟨137774504000, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 4), (2, 3, 5), (0, 3, 4), (0, 3, 5), (1, 3, 6)]⟩⟩,
⟨138042939456, 3, some ⟨![0, 1, 2, 4, 5, 7], ![(0, 2, 3), (1, 3, 4), (2, 3, 5), (0, 3, 4), (0, 3, 5), (1, 3, 7)]⟩⟩,
⟨412383975488, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 4), (2, 3, 5), (0, 3, 4), (0, 3, 5), (2, 3, 6)]⟩⟩,
⟨687261882432, 3, some ⟨![0, 1, 2, 4, 5, 7], ![(0, 2, 3), (1, 3, 4), (2, 3, 5), (0, 3, 4), (0, 3, 5), (2, 3, 7)]⟩⟩,
⟨2251937319753792, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 4), (2, 3, 5), (0, 3, 4), (0, 3, 5), (3, 6, 7)]⟩⟩,
⟨412333638080, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 6), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 3, 6)]⟩⟩,
⟨962072674752, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 3), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 3, 6), (2, 3, 7)]⟩⟩,
⟨35596688949696, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 3), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 3, 6), (2, 6, 7)]⟩⟩,
⟨687228322240, 2, some ⟨![0, 1, 3, 4, 5, 7], ![(0, 2, 3), (1, 2, 7), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 3, 7)]⟩⟩,
⟨35871566856640, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 3), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 6, 7), (2, 3, 7)]⟩⟩,
⟨35321827819968, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 6), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩,
⟨137464119744, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 5), (2, 3, 5), (0, 2, 4), (0, 2, 5), (1, 2, 6)]⟩⟩,
⟨412325249472, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 5), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 3, 6)]⟩⟩,
⟨687203156416, 2, some ⟨![0, 1, 3, 4, 5, 7], ![(0, 2, 3), (1, 2, 5), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 3, 7)]⟩⟩,
⟨137841612864, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 5), (2, 3, 5), (0, 3, 4), (0, 3, 5), (1, 3, 6)]⟩⟩,
⟨138110048320, 3, some ⟨![0, 1, 2, 4, 5, 7], ![(0, 2, 3), (1, 3, 5), (2, 3, 5), (0, 3, 4), (0, 3, 5), (1, 3, 7)]⟩⟩,
⟨2251937386862656, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 5), (2, 3, 5), (0, 3, 4), (0, 3, 5), (3, 6, 7)]⟩⟩,
⟨275213457472, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 4), (2, 3, 6), (0, 3, 4), (0, 3, 5), (1, 3, 6)]⟩⟩,
⟨275481892928, 3, some ⟨![0, 1, 2, 4, 5, 7], ![(0, 2, 3), (1, 3, 4), (2, 3, 6), (0, 3, 4), (0, 3, 5), (1, 3, 7)]⟩⟩,
⟨2252074758707264, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 4), (2, 3, 6), (0, 3, 4), (0, 3, 5), (3, 6, 7)]⟩⟩,
⟨275280566336, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 5), (2, 3, 6), (0, 3, 4), (0, 3, 5), (1, 3, 6)]⟩⟩,
⟨2252074825816128, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 5), (2, 3, 6), (0, 3, 4), (0, 3, 5), (3, 6, 7)]⟩⟩,
⟨29360576, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 4), (1, 2, 5), (0, 2, 3), (1, 2, 4), (0, 2, 5), (1, 2, 6)]⟩⟩,
⟨274890490304, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 4), (1, 2, 5), (0, 2, 3), (1, 2, 4), (0, 2, 5), (2, 3, 6)]⟩⟩,
⟨549768397248, 2, some ⟨![0, 1, 3, 4, 5, 7], ![(0, 2, 4), (1, 2, 5), (0, 2, 3), (1, 2, 4), (0, 2, 5), (2, 3, 7)]⟩⟩,
⟨274898878912, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 4), (2, 3, 6), (0, 2, 4), (0, 2, 5), (1, 2, 6)]⟩⟩,
⟨35184393060800, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 4), (1, 2, 6), (0, 2, 3), (1, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩,
⟨549793563072, 2, some ⟨![0, 1, 3, 4, 5, 7], ![(0, 2, 3), (1, 2, 4), (2, 3, 7), (0, 2, 4), (0, 2, 5), (1, 2, 7)]⟩⟩,
⟨274903073216, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 5), (2, 3, 6), (0, 2, 4), (0, 2, 5), (1, 2, 6)]⟩⟩,
⟨35184397255104, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 5), (1, 2, 6), (0, 2, 3), (0, 2, 4), (1, 2, 5), (2, 6, 7)]⟩⟩,
⟨549797757376, 2, some ⟨![0, 1, 3, 4, 5, 7], ![(0, 2, 3), (1, 2, 5), (2, 3, 7), (0, 2, 4), (0, 2, 5), (1, 2, 7)]⟩⟩,
⟨824637915584, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 4), (2, 3, 7), (0, 2, 4), (0, 2, 5), (2, 3, 6)]⟩⟩,
⟨35459254190528, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 4), (2, 3, 6), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩,
⟨824642109888, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 5), (2, 3, 7), (0, 2, 4), (0, 2, 5), (2, 3, 6)]⟩⟩,
⟨35459258384832, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 5), (2, 3, 6), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩,
⟨550091364416, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 4), (2, 3, 7), (0, 3, 4), (0, 3, 5), (1, 3, 6)]⟩⟩,
⟨2251800149235776, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 3, 4), (1, 3, 6), (0, 2, 3), (1, 3, 4), (0, 3, 5), (3, 6, 7)]⟩⟩,
⟨2251800216344640, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 3, 5), (1, 3, 6), (0, 2, 3), (0, 3, 4), (1, 3, 5), (3, 6, 7)]⟩⟩,
⟨550359799872, 3, some ⟨![0, 1, 2, 4, 5, 7], ![(0, 2, 3), (1, 3, 4), (2, 3, 7), (0, 3, 4), (0, 3, 5), (1, 3, 7)]⟩⟩,
⟨2251800417671232, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 3, 4), (1, 3, 7), (0, 2, 3), (1, 3, 4), (0, 3, 5), (3, 6, 7)]⟩⟩,
⟨35734132097472, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 4), (2, 3, 7), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩,
⟨2252349636614208, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 4), (2, 3, 7), (0, 3, 4), (0, 3, 5), (3, 6, 7)]⟩⟩,
⟨550426908736, 3, some ⟨![0, 1, 2, 4, 5, 7], ![(0, 2, 3), (1, 3, 5), (2, 3, 7), (0, 3, 4), (0, 3, 5), (1, 3, 7)]⟩⟩,
⟨2251800484780096, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 3, 5), (1, 3, 7), (0, 2, 3), (0, 3, 4), (1, 3, 5), (3, 6, 7)]⟩⟩,
⟨35734136291776, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 5), (2, 3, 7), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩,
⟨2252349703723072, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 5), (2, 3, 7), (0, 3, 4), (0, 3, 5), (3, 6, 7)]⟩⟩,
⟨872421440, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 3, 4), (1, 3, 7), (0, 2, 3), (1, 3, 4), (0, 3, 5), (1, 3, 6)]⟩⟩,
⟨824700835904, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 4), (2, 3, 7), (0, 3, 4), (0, 3, 5), (2, 3, 6)]⟩⟩,
⟨939530304, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 3, 5), (1, 3, 7), (0, 2, 3), (0, 3, 4), (1, 3, 5), (1, 3, 6)]⟩⟩,
⟨824667275712, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 7), (2, 3, 7), (0, 2, 4), (0, 2, 5), (2, 3, 6)]⟩⟩,
⟨36009005810112, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 3), (2, 3, 6), (0, 2, 4), (0, 2, 5), (2, 6, 7), (2, 3, 7)]⟩⟩,
⟨35459266773440, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 6), (2, 3, 6), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩,
⟨2252074960033856, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 6), (2, 3, 6), (0, 3, 4), (0, 3, 5), (3, 6, 7)]⟩⟩,
⟨35734161457600, 2, some ⟨![0, 1, 3, 4, 5, 6], ![(0, 2, 3), (1, 2, 7), (2, 3, 7), (0, 2, 4), (0, 2, 5), (2, 6, 7)]⟩⟩,
⟨2252350106376256, 3, some ⟨![0, 1, 2, 4, 5, 6], ![(0, 2, 3), (1, 3, 7), (2, 3, 7), (0, 3, 4), (0, 3, 5), (3, 6, 7)]⟩⟩
]
private theorem cliqueRoot1Node40Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node40Rules=true := by rfl
private def cliqueRoot1Node40Tree : CliqueTree := (CliqueTree.split [] 26
(CliqueTree.clique [] [⟨2252762691665920, [56, 10, 27, 45, 46, 11, 28, 48, 49, 12, 13, 14, 57, 29, 51]⟩, ⟨68719476736, []⟩, ⟨134217728, []⟩, ⟨35184372088832, []⟩, ⟨34359738368, []⟩, ⟨33554432, []⟩, ⟨16777216, []⟩, ⟨8388608, []⟩, ⟨4194304, []⟩])
(CliqueTree.split [] 39
(CliqueTree.clique [] [⟨35596735086592, [34, 37, 9, 41, 50, 40, 23, 43, 54, 18, 59, 63, 16, 19, 60]⟩, ⟨2251869204250624, [52, 6, 55, 2, 64, 3]⟩, ⟨16777216, []⟩, ⟨268435456, []⟩, ⟨34359738368, []⟩])
(CliqueTree.split [] 38
(CliqueTree.clique [] [⟨35321840402432, [33, 35, 8, 42, 38, 22, 44, 15, 61, 17]⟩, ⟨2251868935815168, [30, 5, 31, 0, 62, 1]⟩, ⟨33554432, []⟩, ⟨536870912, []⟩, ⟨34359738368, []⟩])
(CliqueTree.split [] 27
(CliqueTree.clique [] [⟨2251938057945088, [58, 24, 47, 25, 53, 26]⟩, ⟨68719476736, []⟩, ⟨35184372088832, []⟩, ⟨34359738368, []⟩, ⟨33554432, []⟩, ⟨16777216, []⟩, ⟨8388608, []⟩, ⟨4194304, []⟩])
(CliqueTree.split [] 24
(CliqueTree.clique [] [⟨35321823625216, [32, 7, 36, 21, 39, 20]⟩, ⟨68753031168, [4]⟩, ⟨2251799813685248, []⟩, ⟨34359738368, []⟩, ⟨536870912, []⟩, ⟨268435456, []⟩])
(CliqueTree.leaf []))))))
private theorem cliqueRoot1Node40Tree_ok : cliqueTreeCheck 56 19 cliqueRoot1Node40Rules 39372 2288050407211008 cliqueRoot1Node40Tree=true := by rfl
theorem cliqueRoot1Node40 : Excluded subtree8Codes 8 19 39372 2288050407211008 :=
  excluded_of_clique_tree subtree8Codes subtree8Codes_inj cliqueRoot1Node40Rules cliqueRoot1Node40Rules_ok _ _ cliqueRoot1Node40Tree cliqueRoot1Node40Tree_ok

private def cliqueRoot1Node41Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node41Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node41Rules=true := by rfl
theorem cliqueRoot1Node41 : Excluded subtree8Codes 8 19 39372 2288050409308160 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node41Rules cliqueRoot1Node41Rules_ok 39372 2288050409308160 2288050409308160 21
    [] (by rfl) (by decide) cliqueRoot1Node39 cliqueRoot1Node40

private def cliqueRoot1Node42Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node42Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node42Rules=true := by rfl
theorem cliqueRoot1Node42 : Excluded subtree8Codes 8 19 39372 20302448918790144 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node42Rules cliqueRoot1Node42Rules_ok 39372 20302448918790144 20302448918790144 54
    [] (by rfl) (by decide) cliqueRoot1Node38 cliqueRoot1Node41

private def cliqueRoot1Node43Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node43Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node43Rules=true := by rfl
theorem cliqueRoot1Node43 : Excluded subtree8Codes 8 19 39372 56331245937754112 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node43Rules cliqueRoot1Node43Rules_ok 39372 56331245937754112 56331245937754112 55
    [] (by rfl) (by decide) cliqueRoot1Node37 cliqueRoot1Node42

private def cliqueRoot1Node44Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node44Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node44Rules=true := by rfl
theorem cliqueRoot1Node44 : Excluded subtree8Codes 8 19 39372 56331254527688704 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node44Rules cliqueRoot1Node44Rules_ok 39372 56331254527688704 56331254527688704 33
    [] (by rfl) (by decide) cliqueRoot1Node36 cliqueRoot1Node43

private def cliqueRoot1Node45Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node45Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node45Rules=true := by rfl
theorem cliqueRoot1Node45 : Excluded subtree8Codes 8 19 39372 56331256675172352 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node45Rules cliqueRoot1Node45Rules_ok 39372 56331256675172352 56331256675172352 31
    [] (by rfl) (by decide) cliqueRoot1Node33 cliqueRoot1Node44

private def cliqueRoot1Node46Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node46Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node46Rules=true := by rfl
theorem cliqueRoot1Node46 : Excluded subtree8Codes 8 19 39372 56331273855041536 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node46Rules cliqueRoot1Node46Rules_ok 39372 56331273855041536 56331273855041536 34
    [] (by rfl) (by decide) cliqueRoot1Node30 cliqueRoot1Node45

private def cliqueRoot1Node47Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node47Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node47Rules=true := by rfl
theorem cliqueRoot1Node47 : Excluded subtree8Codes 8 19 39372 56331278150008832 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node47Rules cliqueRoot1Node47Rules_ok 39372 56331278150008832 56331278150008832 32
    [] (by rfl) (by decide) cliqueRoot1Node27 cliqueRoot1Node46

private def cliqueRoot1Node48Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node48Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node48Rules=true := by rfl
theorem cliqueRoot1Node48 : Excluded subtree8Codes 8 19 39372 56340074243031040 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node48Rules cliqueRoot1Node48Rules_ok 39372 56340074243031040 56340074243031040 43
    [] (by rfl) (by decide) cliqueRoot1Node22 cliqueRoot1Node47

private def cliqueRoot1Node49Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node49Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node49Rules=true := by rfl
theorem cliqueRoot1Node49 : Excluded subtree8Codes 8 19 39372 56480811731386368 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node49Rules cliqueRoot1Node49Rules_ok 39372 56480811731386368 56480811731386368 47
    [] (by rfl) (by decide) cliqueRoot1Node21 cliqueRoot1Node48

private def cliqueRoot1Node50Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node50Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node50Rules=true := by rfl
theorem cliqueRoot1Node50 : Excluded subtree8Codes 8 19 39372 56498403917430784 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node50Rules cliqueRoot1Node50Rules_ok 39372 56498403917430784 56498403917430784 44
    [] (by rfl) (by decide) cliqueRoot1Node20 cliqueRoot1Node49

private def cliqueRoot1Node51Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node51Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node51Rules=true := by rfl
theorem cliqueRoot1Node51 : Excluded subtree8Codes 8 19 39372 56779878894141440 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node51Rules cliqueRoot1Node51Rules_ok 39372 56779878894141440 56779878894141440 48
    [] (by rfl) (by decide) cliqueRoot1Node19 cliqueRoot1Node50

private def cliqueRoot1Node52Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node52Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node52Rules=true := by rfl
theorem cliqueRoot1Node52 : Excluded subtree8Codes 8 19 39372 56782077917396992 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node52Rules cliqueRoot1Node52Rules_ok 39372 56782077917396992 56782077917396992 41
    [] (by rfl) (by decide) cliqueRoot1Node18 cliqueRoot1Node51

private def cliqueRoot1Node53Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node53Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node53Rules=true := by rfl
theorem cliqueRoot1Node53 : Excluded subtree8Codes 8 19 39372 57345027870818304 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node53Rules cliqueRoot1Node53Rules_ok 39372 57345027870818304 57345027870818304 49
    [] (by rfl) (by decide) cliqueRoot1Node17 cliqueRoot1Node52

private def cliqueRoot1Node54Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node54Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node54Rules=true := by rfl
theorem cliqueRoot1Node54 : Excluded subtree8Codes 8 19 39372 57349425917329408 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node54Rules cliqueRoot1Node54Rules_ok 39372 57349425917329408 57349425917329408 42
    [] (by rfl) (by decide) cliqueRoot1Node16 cliqueRoot1Node53

private def cliqueRoot1Node55Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node55Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node55Rules=true := by rfl
theorem cliqueRoot1Node55 : Excluded subtree8Codes 8 19 39372 58475325824172032 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node55Rules cliqueRoot1Node55Rules_ok 39372 58475325824172032 58475325824172032 50
    [] (by rfl) (by decide) cliqueRoot1Node15 cliqueRoot1Node54

private def cliqueRoot1Node56Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node56Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node56Rules=true := by rfl
theorem cliqueRoot1Node56 : Excluded subtree8Codes 8 19 39372 58545694568349696 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node56Rules cliqueRoot1Node56Rules_ok 39372 58545694568349696 58545694568349696 46
    [] (by rfl) (by decide) cliqueRoot1Node14 cliqueRoot1Node55

private def cliqueRoot1Node57Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node57Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node57Rules=true := by rfl
theorem cliqueRoot1Node57 : Excluded subtree8Codes 8 19 39372 58546794079977472 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node57Rules cliqueRoot1Node57Rules_ok 39372 58546794079977472 58546794079977472 40
    [] (by rfl) (by decide) cliqueRoot1Node11 cliqueRoot1Node56

private def cliqueRoot1Node58Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node58Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node58Rules=true := by rfl
theorem cliqueRoot1Node58 : Excluded subtree8Codes 8 19 39372 58546795153719296 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node58Rules cliqueRoot1Node58Rules_ok 39372 58546795153719296 58546795153719296 30
    [] (by rfl) (by decide) cliqueRoot1Node8 cliqueRoot1Node57

private def cliqueRoot1Node59Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node59Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node59Rules=true := by rfl
theorem cliqueRoot1Node59 : Excluded subtree8Codes 8 19 39372 63050394781089792 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node59Rules cliqueRoot1Node59Rules_ok 39372 63050394781089792 63050394781089792 52
    [] (by rfl) (by decide) cliqueRoot1Node1 cliqueRoot1Node58

private def cliqueRoot1Node60Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot1Node60Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot1Node60Rules=true := by rfl
theorem cliqueRoot1Node60 : Excluded subtree8Codes 8 19 39372 72057594035830784 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot1Node60Rules cliqueRoot1Node60Rules_ok 39372 72057594035830784 72057594035830784 53
    [] (by rfl) (by decide) cliqueRoot1Node0 cliqueRoot1Node59

theorem cliqueRoot1_excluded : Excluded subtree8Codes 8 19 39372 72057594035830784 := cliqueRoot1Node60
#print axioms cliqueRoot1_excluded

end CampaignII.Berge.LocalObstruction
