import CampaignII.BergeCliqueRoot2Chunk36

namespace CampaignII.Berge.LocalObstruction
open BlockNumeric Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def cliqueRoot2Node169Rules : Array (Rule 8) := #[
⟨2252074960031810, 3, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 3), (0, 1, 3), (2, 3, 6), (0, 3, 5), (1, 3, 6), (3, 6, 7)]⟩⟩,
⟨18018800850993284, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 4), (0, 1, 4), (2, 4, 7), (0, 4, 5), (4, 6, 7), (1, 4, 7)]⟩⟩,
⟨939524110, 1, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 1, 3), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 3, 6), (1, 3, 7)]⟩⟩,
⟨4697620494, 1, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 1, 3), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 3, 6), (1, 4, 7)]⟩⟩,
⟨550158471234, 3, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 1, 3), (1, 3, 5), (0, 2, 3), (0, 3, 5), (1, 3, 6), (2, 3, 7)]⟩⟩,
⟨2251800216342594, 3, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 1, 3), (1, 3, 5), (0, 2, 3), (0, 3, 5), (1, 3, 6), (3, 6, 7)]⟩⟩,
⟨4401267769476, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 1, 4), (1, 4, 5), (0, 2, 4), (0, 4, 5), (1, 4, 6), (2, 4, 7)]⟩⟩,
⟨275548999746, 3, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 1, 3), (1, 3, 5), (0, 2, 3), (0, 3, 5), (2, 3, 6), (1, 3, 7)]⟩⟩,
⟨2251800484778050, 3, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 1, 3), (1, 3, 5), (0, 2, 3), (0, 3, 5), (3, 6, 7), (1, 3, 7)]⟩⟩,
⟨2204391997572, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 1, 4), (1, 4, 5), (0, 2, 4), (0, 4, 5), (2, 4, 6), (1, 4, 7)]⟩⟩,
⟨18014403878224004, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 1, 4), (1, 4, 5), (0, 2, 4), (0, 4, 5), (4, 6, 7), (1, 4, 7)]⟩⟩,
⟨38788923406, 1, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 1, 3), (1, 3, 5), (0, 1, 4), (0, 1, 5), (1, 6, 7), (1, 4, 7)]⟩⟩,
⟨962072674752, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 3), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 3, 6), (2, 3, 7)]⟩⟩,
⟨4810363371968, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 3), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 3, 6), (2, 4, 7)]⟩⟩,
⟨6734508720576, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 3), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 4, 6), (2, 4, 7)]⟩⟩,
⟨39719857553856, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 3), (2, 3, 5), (0, 2, 4), (0, 2, 5), (2, 6, 7), (2, 4, 7)]⟩⟩,
⟨18018797629767812, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 1, 4), (1, 4, 5), (0, 2, 4), (0, 4, 5), (4, 6, 7), (2, 4, 7)]⟩⟩,
⟨3848290697664, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 4), (0, 2, 3), (2, 4, 5), (0, 2, 5), (2, 4, 6), (2, 3, 7)]⟩⟩,
⟨7696581394880, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 4), (0, 2, 3), (2, 4, 5), (0, 2, 5), (2, 4, 6), (2, 4, 7)]⟩⟩,
⟨5772436046272, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 4), (0, 2, 3), (2, 4, 5), (0, 2, 5), (2, 3, 6), (2, 4, 7)]⟩⟩,
⟨40681930228160, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 4), (0, 2, 3), (2, 4, 5), (0, 2, 5), (2, 6, 7), (2, 4, 7)]⟩⟩,
⟨18017697044398212, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 4), (0, 1, 4), (2, 4, 5), (0, 4, 5), (2, 4, 6), (4, 6, 7)]⟩⟩,
⟨5499705655428, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 4), (0, 1, 4), (2, 4, 5), (0, 4, 5), (1, 4, 6), (2, 4, 7)]⟩⟩,
⟨18019896067653764, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 4), (0, 1, 4), (2, 4, 5), (0, 4, 5), (4, 6, 7), (2, 4, 7)]⟩⟩,
⟨36833639530944, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 4), (0, 2, 3), (2, 4, 5), (0, 2, 5), (2, 6, 7), (2, 3, 7)]⟩⟩,
⟨7516192782, 1, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 1, 4), (0, 1, 3), (1, 4, 5), (0, 1, 5), (1, 4, 6), (1, 4, 7)]⟩⟩,
⟨5637144590, 1, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 1, 4), (0, 1, 3), (1, 4, 5), (0, 1, 5), (1, 3, 6), (1, 4, 7)]⟩⟩,
⟨687463206978, 3, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 3), (0, 1, 3), (2, 3, 5), (0, 3, 5), (1, 3, 6), (2, 3, 7)]⟩⟩,
⟨2252487008456770, 3, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 3), (0, 1, 3), (2, 3, 5), (0, 3, 5), (3, 6, 7), (2, 3, 7)]⟩⟩,
⟨35701915662, 1, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 1, 4), (0, 1, 3), (1, 4, 5), (0, 1, 5), (1, 3, 6), (1, 6, 7)]⟩⟩,
⟨6598143541380, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 1, 4), (1, 4, 5), (0, 2, 4), (0, 4, 5), (2, 4, 6), (2, 4, 7)]⟩⟩,
⟨36775657486, 1, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 1, 4), (0, 1, 3), (1, 4, 6), (0, 1, 5), (1, 3, 6), (1, 6, 7)]⟩⟩,
⟨6979321870, 1, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 1, 4), (0, 1, 3), (1, 4, 7), (0, 1, 5), (1, 4, 6), (1, 3, 7)]⟩⟩,
⟨39191576590, 1, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 1, 4), (0, 1, 3), (1, 4, 7), (0, 1, 5), (1, 6, 7), (1, 3, 7)]⟩⟩,
⟨824902160450, 3, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 3), (0, 1, 3), (2, 3, 6), (0, 3, 5), (1, 3, 6), (2, 3, 7)]⟩⟩,
⟨6599217283204, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 4), (0, 1, 4), (2, 4, 6), (0, 4, 5), (1, 4, 6), (2, 4, 7)]⟩⟩,
⟨6871947674048, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 4), (0, 2, 3), (2, 4, 6), (0, 2, 5), (2, 3, 6), (2, 4, 7)]⟩⟩,
⟨37658273251776, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 4), (0, 2, 3), (2, 4, 6), (0, 2, 5), (2, 3, 6), (2, 6, 7)]⟩⟩,
⟨2252075228467266, 3, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 3), (0, 1, 3), (2, 3, 6), (0, 3, 5), (3, 6, 7), (1, 3, 7)]⟩⟩,
⟨6601364766852, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 4), (0, 1, 4), (2, 4, 7), (0, 4, 5), (2, 4, 6), (1, 4, 7)]⟩⟩,
⟨18016601827737732, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 4), (0, 1, 4), (2, 4, 6), (0, 4, 5), (4, 6, 7), (1, 4, 7)]⟩⟩,
⟨5222680232384, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 4), (0, 2, 3), (2, 4, 7), (0, 2, 5), (2, 3, 6), (2, 3, 7)]⟩⟩,
⟨7146825580992, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 4), (0, 2, 3), (2, 4, 7), (0, 2, 5), (2, 4, 6), (2, 3, 7)]⟩⟩,
⟨40132174414272, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 4), (0, 2, 3), (2, 4, 7), (0, 2, 5), (2, 6, 7), (2, 3, 7)]⟩⟩,
⟨2252349837938754, 3, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 1, 3), (1, 3, 6), (0, 2, 3), (0, 3, 5), (3, 6, 7), (2, 3, 7)]⟩⟩,
⟨18018798703509636, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 1, 4), (1, 4, 6), (0, 2, 4), (0, 4, 5), (4, 6, 7), (2, 4, 7)]⟩⟩,
⟨275683217474, 3, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 3), (0, 1, 3), (2, 3, 6), (0, 3, 5), (1, 3, 6), (1, 3, 7)]⟩⟩,
⟨2205465739396, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 4), (0, 1, 4), (2, 4, 6), (0, 4, 5), (1, 4, 6), (1, 4, 7)]⟩⟩,
⟨550561124418, 3, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 3), (0, 1, 3), (2, 3, 7), (0, 3, 5), (1, 3, 6), (1, 3, 7)]⟩⟩,
⟨2251800618995778, 3, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 1, 3), (1, 3, 6), (0, 2, 3), (0, 3, 5), (3, 6, 7), (1, 3, 7)]⟩⟩,
⟨4404488994948, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 4), (0, 1, 4), (2, 4, 7), (0, 4, 5), (1, 4, 6), (1, 4, 7)]⟩⟩,
⟨18014404951965828, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 1, 4), (1, 4, 6), (0, 2, 4), (0, 4, 5), (4, 6, 7), (1, 4, 7)]⟩⟩,
⟨37044092942, 1, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 1, 4), (0, 1, 3), (1, 4, 6), (0, 1, 5), (1, 6, 7), (1, 3, 7)]⟩⟩,
⟨37933151158720, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 4), (0, 2, 3), (2, 4, 6), (0, 2, 5), (2, 6, 7), (2, 3, 7)]⟩⟩,
⟨41781441855936, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 4), (0, 2, 3), (2, 4, 6), (0, 2, 5), (2, 6, 7), (2, 4, 7)]⟩⟩,
⟨18020995579281540, 4, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 4), (0, 1, 4), (2, 4, 6), (0, 4, 5), (4, 6, 7), (2, 4, 7)]⟩⟩,
⟨38923141134, 1, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 1, 3), (1, 3, 6), (0, 1, 4), (0, 1, 5), (1, 6, 7), (1, 4, 7)]⟩⟩,
⟨39857296507328, 2, some ⟨![0, 3, 4, 5, 6, 7], ![(0, 2, 3), (2, 3, 6), (0, 2, 4), (0, 2, 5), (2, 6, 7), (2, 4, 7)]⟩⟩,
⟨2252624447410242, 3, some ⟨![0, 1, 2, 5, 6, 7], ![(0, 2, 3), (0, 1, 3), (2, 3, 6), (0, 3, 5), (3, 6, 7), (2, 3, 7)]⟩⟩
]
private theorem cliqueRoot2Node169Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node169Rules=true := by rfl
private def cliqueRoot2Node169Tree : CliqueTree := (CliqueTree.split [] 42
(CliqueTree.split [] 41
(CliqueTree.leaf [(37, 14), (40, 18), (30, 30), (31, 35), (38, 36), (32, 39), (39, 42), (45, 54), (54, 55)])
(CliqueTree.split [] 38
(CliqueTree.clique [(37, 13), (40, 19), (39, 41), (45, 57)] [⟨18014404951932928, [50, 45, 1]⟩, ⟨2251800618991616, [46, 0, 38]⟩, ⟨1073741824, []⟩, ⟨134217728, []⟩, ⟨34359738368, []⟩])
(CliqueTree.split [] 31
(CliqueTree.leaf [(30, 6), (40, 22), (54, 45), (32, 50)])
(CliqueTree.split [] 54
(CliqueTree.leaf [(32, 1), (30, 16), (40, 23)])
(CliqueTree.split [] 45
(CliqueTree.leaf [(37, 15), (40, 20), (39, 43)])
(CliqueTree.split [] 28
(CliqueTree.clique [] [⟨2252350240587776, [2, 4, 5, 48, 49, 44]⟩, ⟨39728447488, [26, 29, 56]⟩, ⟨137438953472, []⟩, ⟨1099511627776, []⟩])
(CliqueTree.leaf [])))))))
(CliqueTree.split [] 29
(CliqueTree.clique [] [⟨2252075094245376, [2, 7, 8, 46, 49, 38]⟩, ⟨40802189312, [32, 52, 33]⟩, ⟨549755813888, []⟩, ⟨137438953472, []⟩, ⟨1073741824, []⟩, ⟨18014398509481984, []⟩, ⟨35184372088832, []⟩, ⟨2199023255552, []⟩, ⟨1099511627776, []⟩])
(CliqueTree.split [] 39
(CliqueTree.clique [] [⟨2252212398981120, [27, 34, 44, 12, 28, 58]⟩, ⟨38482906972160, [17, 24, 53]⟩, ⟨134217728, []⟩, ⟨18014398509481984, []⟩, ⟨34359738368, []⟩, ⟨4294967296, []⟩, ⟨2147483648, []⟩, ⟨1073741824, []⟩])
(CliqueTree.split [] 32
(CliqueTree.clique [] [⟨18016600753963008, [25, 9, 10, 47, 51, 40]⟩, ⟨34762391552, [3, 11, 56]⟩, ⟨1099511627776, []⟩, ⟨2251799813685248, []⟩, ⟨35184372088832, []⟩, ⟨274877906944, []⟩, ⟨137438953472, []⟩])
(CliqueTree.split [] 41
(CliqueTree.clique [] [⟨18015498021109760, [21]⟩, ⟨35459249995776, [37]⟩, ⟨137438953472, []⟩, ⟨2147483648, []⟩, ⟨1073741824, []⟩, ⟨2251799813685248, []⟩, ⟨34359738368, []⟩, ⟨268435456, []⟩, ⟨134217728, []⟩])
(CliqueTree.split [] 28
(CliqueTree.clique [] [⟨2251799947902976, [5]⟩, ⟨36507222016, [31]⟩, ⟨274877906944, []⟩, ⟨137438953472, []⟩, ⟨1073741824, []⟩, ⟨18014398509481984, []⟩, ⟨35184372088832, []⟩, ⟨1099511627776, []⟩])
(CliqueTree.leaf [])))))))
private theorem cliqueRoot2Node169Tree_ok : cliqueTreeCheck 56 19 cliqueRoot2Node169Rules 37326 20310084164780032 cliqueRoot2Node169Tree=true := by rfl
theorem cliqueRoot2Node169 : Excluded subtree8Codes 8 19 37326 20310084164780032 :=
  excluded_of_clique_tree subtree8Codes subtree8Codes_inj cliqueRoot2Node169Rules cliqueRoot2Node169Rules_ok _ _ cliqueRoot2Node169Tree cliqueRoot2Node169Tree_ok

private def cliqueRoot2Node170Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node170Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node170Rules=true := by rfl
theorem cliqueRoot2Node170 : Excluded subtree8Codes 8 19 37326 20310084181557248 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node170Rules cliqueRoot2Node170Rules_ok 37326 20310084181557248 20310084181557248 24
    [] (by rfl) (by decide) cliqueRoot2Node168 cliqueRoot2Node169

private def cliqueRoot2Node171Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node171Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node171Rules=true := by rfl
theorem cliqueRoot2Node171 : Excluded subtree8Codes 8 19 37326 20450821669912576 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node171Rules cliqueRoot2Node171Rules_ok 37326 20450821669912576 20450821669912576 47
    [] (by rfl) (by decide) cliqueRoot2Node167 cliqueRoot2Node170

private def cliqueRoot2Node172Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node172Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node172Rules=true := by rfl
theorem cliqueRoot2Node172 : Excluded subtree8Codes 8 19 37326 20732296646623232 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node172Rules cliqueRoot2Node172Rules_ok 37326 20732296646623232 20732296646623232 48
    [] (by rfl) (by decide) cliqueRoot2Node166 cliqueRoot2Node171

private def cliqueRoot2Node173Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node173Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node173Rules=true := by rfl
theorem cliqueRoot2Node173 : Excluded subtree8Codes 8 19 37326 20732296680177664 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node173Rules cliqueRoot2Node173Rules_ok 37326 20732296680177664 20732296680177664 25
    [] (by rfl) (by decide) cliqueRoot2Node165 cliqueRoot2Node172

private def cliqueRoot2Node174Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node174Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node174Rules=true := by rfl
theorem cliqueRoot2Node174 : Excluded subtree8Codes 8 19 37326 20802665424355328 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node174Rules cliqueRoot2Node174Rules_ok 37326 20802665424355328 20802665424355328 46
    [] (by rfl) (by decide) cliqueRoot2Node164 cliqueRoot2Node173

private def cliqueRoot2Node175Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node175Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node175Rules=true := by rfl
theorem cliqueRoot2Node175 : Excluded subtree8Codes 8 19 37326 20802665432743936 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node175Rules cliqueRoot2Node175Rules_ok 37326 20802665432743936 20802665432743936 23
    [] (by rfl) (by decide) cliqueRoot2Node163 cliqueRoot2Node174

private def cliqueRoot2Node176Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node176Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node176Rules=true := by rfl
theorem cliqueRoot2Node176 : Excluded subtree8Codes 8 19 37326 20802665436938240 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node176Rules cliqueRoot2Node176Rules_ok 37326 20802665436938240 20802665436938240 22
    [] (by rfl) (by decide) cliqueRoot2Node162 cliqueRoot2Node175

private def cliqueRoot2Node177Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node177Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node177Rules=true := by rfl
theorem cliqueRoot2Node177 : Excluded subtree8Codes 8 19 37326 20802665504047104 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node177Rules cliqueRoot2Node177Rules_ok 37326 20802665504047104 20802665504047104 26
    [] (by rfl) (by decide) cliqueRoot2Node161 cliqueRoot2Node176

private def cliqueRoot2Node178Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node178Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node178Rules=true := by rfl
theorem cliqueRoot2Node178 : Excluded subtree8Codes 8 19 37326 20802734223523840 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node178Rules cliqueRoot2Node178Rules_ok 37326 20802734223523840 20802734223523840 36
    [] (by rfl) (by decide) cliqueRoot2Node160 cliqueRoot2Node177

private def cliqueRoot2Node179Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node179Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node179Rules=true := by rfl
theorem cliqueRoot2Node179 : Excluded subtree8Codes 8 19 37326 20802734225620992 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node179Rules cliqueRoot2Node179Rules_ok 37326 20802734225620992 20802734225620992 21
    [] (by rfl) (by decide) cliqueRoot2Node159 cliqueRoot2Node178

private def cliqueRoot2Node180Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node180Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node180Rules=true := by rfl
theorem cliqueRoot2Node180 : Excluded subtree8Codes 8 19 37326 56831531244584960 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node180Rules cliqueRoot2Node180Rules_ok 37326 56831531244584960 56831531244584960 55
    [] (by rfl) (by decide) cliqueRoot2Node140 cliqueRoot2Node179

private def cliqueRoot2Node181Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node181Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node181Rules=true := by rfl
theorem cliqueRoot2Node181 : Excluded subtree8Codes 8 19 37326 57394481198006272 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node181Rules cliqueRoot2Node181Rules_ok 37326 57394481198006272 57394481198006272 49
    [] (by rfl) (by decide) cliqueRoot2Node127 cliqueRoot2Node180

private def cliqueRoot2Node182Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node182Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node182Rules=true := by rfl
theorem cliqueRoot2Node182 : Excluded subtree8Codes 8 19 37326 61898080825376768 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node182Rules cliqueRoot2Node182Rules_ok 37326 61898080825376768 61898080825376768 52
    [] (by rfl) (by decide) cliqueRoot2Node110 cliqueRoot2Node181

private def cliqueRoot2Node183Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node183Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node183Rules=true := by rfl
theorem cliqueRoot2Node183 : Excluded subtree8Codes 8 19 37326 61898089415311360 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node183Rules cliqueRoot2Node183Rules_ok 37326 61898089415311360 61898089415311360 33
    [] (by rfl) (by decide) cliqueRoot2Node93 cliqueRoot2Node182

private def cliqueRoot2Node184Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node184Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node184Rules=true := by rfl
theorem cliqueRoot2Node184 : Excluded subtree8Codes 8 19 37326 61906885508333568 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node184Rules cliqueRoot2Node184Rules_ok 37326 61906885508333568 61906885508333568 43
    [] (by rfl) (by decide) cliqueRoot2Node78 cliqueRoot2Node183

private def cliqueRoot2Node185Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node185Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node185Rules=true := by rfl
theorem cliqueRoot2Node185 : Excluded subtree8Codes 8 19 37326 63032785415176192 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node185Rules cliqueRoot2Node185Rules_ok 37326 63032785415176192 63032785415176192 50
    [] (by rfl) (by decide) cliqueRoot2Node63 cliqueRoot2Node184

private def cliqueRoot2Node186Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node186Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node186Rules=true := by rfl
theorem cliqueRoot2Node186 : Excluded subtree8Codes 8 19 37326 72039984669917184 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node186Rules cliqueRoot2Node186Rules_ok 37326 72039984669917184 72039984669917184 53
    [] (by rfl) (by decide) cliqueRoot2Node46 cliqueRoot2Node185

private def cliqueRoot2Node187Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node187Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node187Rules=true := by rfl
theorem cliqueRoot2Node187 : Excluded subtree8Codes 8 19 37326 72040001849786368 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node187Rules cliqueRoot2Node187Rules_ok 37326 72040001849786368 72040001849786368 34
    [] (by rfl) (by decide) cliqueRoot2Node29 cliqueRoot2Node186

private def cliqueRoot2Node188Rules : Array (Rule 8) := #[

]
private theorem cliqueRoot2Node188Rules_ok : rulesCheck subtree8Codes 8 cliqueRoot2Node188Rules=true := by rfl
theorem cliqueRoot2Node188 : Excluded subtree8Codes 8 19 37326 72057594035830784 :=
  excluded_split subtree8Codes subtree8Codes_inj cliqueRoot2Node188Rules cliqueRoot2Node188Rules_ok 37326 72057594035830784 72057594035830784 44
    [] (by rfl) (by decide) cliqueRoot2Node14 cliqueRoot2Node187

theorem cliqueRoot2_excluded : Excluded subtree8Codes 8 19 37326 72057594035830784 := cliqueRoot2Node188
#print axioms cliqueRoot2_excluded

end CampaignII.Berge.LocalObstruction
