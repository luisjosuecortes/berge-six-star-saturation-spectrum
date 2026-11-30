import CampaignII.BergeRUPN8Derive13

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0C1374 : Clause := [(7, false)]
def n8t0H1374 : List Clause := [n8t0C1210, n8t0C1258, n8t0C1259, n8t0C1254, n8t0C1368, n8t0C1369, n8t0C1366, n8t0C1351, n8t0C1152, n8t0C0028, n8t0C0044, n8t0C0061, n8t0C0062, n8t0C0063, n8t0C0064, n8t0C0065, n8t0C0066, n8t0C0067, n8t0C0068, n8t0C0069, n8t0C0070, n8t0C1371, n8t0C0607, n8t0C1335, n8t0C0605, n8t0C0618, n8t0C0648, n8t0C0616, n8t0C0668, n8t0C0632, n8t0C0689, n8t0C0646, n8t0C0707, n8t0C0666, n8t0C1225, n8t0C0726, n8t0C0687, n8t0C0769, n8t0C0705, n8t0C1190, n8t0C0724, n8t0C0746, n8t0C0767, n8t0C0785, n8t0C0804, n8t0C0823, n8t0C0842, n8t0C0864, n8t0C1249, n8t0C0663, n8t0C0685, n8t0C0703, n8t0C0722, n8t0C0744, n8t0C0765, n8t0C0783, n8t0C0802, n8t0C0821, n8t0C0840, n8t0C0862, n8t0C1276, n8t0C1373, n8t0C0130, n8t0C0131, n8t0C0132, n8t0C0136, n8t0C0137, n8t0C0138, n8t0C0859, n8t0C1303, n8t0C1150, n8t0C1293, n8t0C1339, n8t0C0918]
theorem n8t0Check1374 : check n8t0C1374 n8t0H1374 = true := by rfl
theorem n8t0S1374 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1374.eval a = true := by
  have hh : CNF.eval a n8t0H1374 = true :=
    (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1368 a h) (n8t0_hint_cons (n8t0S1369 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S0028 a h) (n8t0_hint_cons (n8t0S0044 a h) (n8t0_hint_cons (n8t0S0061 a h) (n8t0_hint_cons (n8t0S0062 a h) (n8t0_hint_cons (n8t0S0063 a h) (n8t0_hint_cons (n8t0S0064 a h) (n8t0_hint_cons (n8t0S0065 a h) (n8t0_hint_cons (n8t0S0066 a h) (n8t0_hint_cons (n8t0S0067 a h) (n8t0_hint_cons (n8t0S0068 a h) (n8t0_hint_cons (n8t0S0069 a h) (n8t0_hint_cons (n8t0S0070 a h) (n8t0_hint_cons (n8t0S1371 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0605 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0616 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S0632 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0666 a h) (n8t0_hint_cons (n8t0S1225 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S1190 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0746 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0823 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S1249 a h) (n8t0_hint_cons (n8t0S0663 a h) (n8t0_hint_cons (n8t0S0685 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0744 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0862 a h) (n8t0_hint_cons (n8t0S1276 a h) (n8t0_hint_cons (n8t0S1373 a h) (n8t0_hint_cons (n8t0S0130 a h) (n8t0_hint_cons (n8t0S0131 a h) (n8t0_hint_cons (n8t0S0132 a h) (n8t0_hint_cons (n8t0S0136 a h) (n8t0_hint_cons (n8t0S0137 a h) (n8t0_hint_cons (n8t0S0138 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S1303 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1293 a h) (n8t0_hint_cons (n8t0S1339 a h) (n8t0_hint_cons (n8t0S0918 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1374 n8t0H1374 n8t0Check1374 a hh2

def n8t0C1376 : Clause := [(176, true), (197, true), (188, true), (167, true), (156, true), (329, false), (32, true), (31, true), (29, true), (28, true), (25, true), (23, true), (22, true), (19, true)]
def n8t0H1376 : List Clause := [n8t0C0859, n8t0C1303, n8t0C1293, n8t0C1339, n8t0C0918]
theorem n8t0Check1376 : check n8t0C1376 n8t0H1376 = true := by rfl
theorem n8t0S1376 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1376.eval a = true := by
  have hh : CNF.eval a n8t0H1376 = true :=
    (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S1303 a h) (n8t0_hint_cons (n8t0S1293 a h) (n8t0_hint_cons (n8t0S1339 a h) (n8t0_hint_cons (n8t0S0918 a h) (show CNF.eval a [] = true from rfl))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1376 n8t0H1376 n8t0Check1376 a hh2

def n8t0C1377 : Clause := [(176, false), (166, true), (155, true)]
def n8t0H1377 : List Clause := [n8t0C0840, n8t0C0841, n8t0C0163, n8t0C0819]
theorem n8t0Check1377 : check n8t0C1377 n8t0H1377 = true := by rfl
theorem n8t0S1377 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1377.eval a = true := by
  have hh : CNF.eval a n8t0H1377 = true :=
    (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0841 a h) (n8t0_hint_cons (n8t0S0163 a h) (n8t0_hint_cons (n8t0S0819 a h) (show CNF.eval a [] = true from rfl)))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1377 n8t0H1377 n8t0Check1377 a hh2

def n8t0C1378 : Clause := [(156, true), (155, true), (157, true), (168, true), (329, false), (32, true), (31, true), (29, true), (28, true), (25, true), (23, true), (22, true), (19, true)]
def n8t0H1378 : List Clause := [n8t0C0824, n8t0C0822, n8t0C0845, n8t0C0843, n8t0C0863, n8t0C0861, n8t0C1377, n8t0C1276, n8t0C1376]
theorem n8t0Check1378 : check n8t0C1378 n8t0H1378 = true := by rfl
theorem n8t0S1378 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1378.eval a = true := by
  have hh : CNF.eval a n8t0H1378 = true :=
    (n8t0_hint_cons (n8t0S0824 a h) (n8t0_hint_cons (n8t0S0822 a h) (n8t0_hint_cons (n8t0S0845 a h) (n8t0_hint_cons (n8t0S0843 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S1377 a h) (n8t0_hint_cons (n8t0S1276 a h) (n8t0_hint_cons (n8t0S1376 a h) (show CNF.eval a [] = true from rfl))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1378 n8t0H1378 n8t0Check1378 a hh2

def n8t0C1379 : Clause := [(136, false), (13, false)]
def n8t0H1379 : List Clause := [n8t0C1259, n8t0C1258, n8t0C1254, n8t0C1351, n8t0C1366, n8t0C0084, n8t0C0047, n8t0C1335, n8t0C0648, n8t0C0665, n8t0C0667, n8t0C0687, n8t0C0705, n8t0C0724, n8t0C0689, n8t0C0707, n8t0C0726, n8t0C0746, n8t0C0764, n8t0C0765, n8t0C0557, n8t0C0744, n8t0C0684, n8t0C0722, n8t0C0703]
theorem n8t0Check1379 : check n8t0C1379 n8t0H1379 = true := by rfl
theorem n8t0S1379 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1379.eval a = true := by
  have hh : CNF.eval a n8t0H1379 = true :=
    (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0047 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0746 a h) (n8t0_hint_cons (n8t0S0764 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0557 a h) (n8t0_hint_cons (n8t0S0744 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0703 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1379 n8t0H1379 n8t0Check1379 a hh2

def n8t0C1380 : Clause := [(94, false), (9, true), (6, true)]
def n8t0H1380 : List Clause := [n8t0C1210, n8t0C1254, n8t0C1374, n8t0C1335, n8t0C0648, n8t0C0665, n8t0C0684, n8t0C0685, n8t0C0030, n8t0C0663, n8t0C0607, n8t0C0646, n8t0C0618, n8t0C0631]
theorem n8t0Check1380 : check n8t0C1380 n8t0H1380 = true := by rfl
theorem n8t0S1380 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1380.eval a = true := by
  have hh : CNF.eval a n8t0H1380 = true :=
    (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0685 a h) (n8t0_hint_cons (n8t0S0030 a h) (n8t0_hint_cons (n8t0S0663 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0631 a h) (show CNF.eval a [] = true from rfl)))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1380 n8t0H1380 n8t0Check1380 a hh2

def n8t0C1381 : Clause := [(135, false), (13, false)]
def n8t0H1381 : List Clause := [n8t0C1258, n8t0C1351, n8t0C1366, n8t0C1210, n8t0C1254, n8t0C1374, n8t0C0020, n8t0C0047, n8t0C0084, n8t0C0584, n8t0C1380, n8t0C0703, n8t0C0722, n8t0C0667, n8t0C1335, n8t0C0648, n8t0C0665, n8t0C0687, n8t0C0705, n8t0C0724, n8t0C0744, n8t0C0762, n8t0C0763, n8t0C0557, n8t0C0525, n8t0C0381, n8t0C0742, n8t0C0579, n8t0C0720, n8t0C0582, n8t0C0701, n8t0C0590, n8t0C0682, n8t0C0596, n8t0C0663, n8t0C0608, n8t0C0646, n8t0C0618, n8t0C0631]
theorem n8t0Check1381 : check n8t0C1381 n8t0H1381 = true := by rfl
theorem n8t0S1381 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1381.eval a = true := by
  have hh : CNF.eval a n8t0H1381 = true :=
    (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S0020 a h) (n8t0_hint_cons (n8t0S0047 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S1380 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0744 a h) (n8t0_hint_cons (n8t0S0762 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0557 a h) (n8t0_hint_cons (n8t0S0525 a h) (n8t0_hint_cons (n8t0S0381 a h) (n8t0_hint_cons (n8t0S0742 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0720 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S0701 a h) (n8t0_hint_cons (n8t0S0590 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0663 a h) (n8t0_hint_cons (n8t0S0608 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0631 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1381 n8t0H1381 n8t0Check1381 a hh2

def n8t0C1382 : Clause := [(13, false)]
def n8t0H1382 : List Clause := [n8t0C1258, n8t0C1374, n8t0C1228, n8t0C1152, n8t0C1254, n8t0C1259, n8t0C1368, n8t0C1366, n8t0C1351, n8t0C0047, n8t0C0084, n8t0C0129, n8t0C0130, n8t0C0131, n8t0C0132, n8t0C0133, n8t0C0134, n8t0C0135, n8t0C0136, n8t0C0137, n8t0C0138, n8t0C1335, n8t0C0667, n8t0C1184, n8t0C0922, n8t0C0941, n8t0C1150, n8t0C0648, n8t0C0689, n8t0C0665, n8t0C0707, n8t0C0687, n8t0C1225, n8t0C0726, n8t0C0705, n8t0C0724, n8t0C0746, n8t0C0767, n8t0C0788, n8t0C0806, n8t0C1229, n8t0C1379, n8t0C1381, n8t0C0786, n8t0C0784, n8t0C0804, n8t0C0802, n8t0C0824, n8t0C1378, n8t0C0845, n8t0C0800, n8t0C0863, n8t0C0781, n8t0C0139, n8t0C0140, n8t0C0143, n8t0C0821, n8t0C1345, n8t0C0840, n8t0C1376]
theorem n8t0Check1382 : check n8t0C1382 n8t0H1382 = true := by rfl
theorem n8t0S1382 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1382.eval a = true := by
  have hh : CNF.eval a n8t0H1382 = true :=
    (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1368 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S0047 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0129 a h) (n8t0_hint_cons (n8t0S0130 a h) (n8t0_hint_cons (n8t0S0131 a h) (n8t0_hint_cons (n8t0S0132 a h) (n8t0_hint_cons (n8t0S0133 a h) (n8t0_hint_cons (n8t0S0134 a h) (n8t0_hint_cons (n8t0S0135 a h) (n8t0_hint_cons (n8t0S0136 a h) (n8t0_hint_cons (n8t0S0137 a h) (n8t0_hint_cons (n8t0S0138 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S1184 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S1225 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0746 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0788 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S1229 a h) (n8t0_hint_cons (n8t0S1379 a h) (n8t0_hint_cons (n8t0S1381 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S0784 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0824 a h) (n8t0_hint_cons (n8t0S1378 a h) (n8t0_hint_cons (n8t0S0845 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0139 a h) (n8t0_hint_cons (n8t0S0140 a h) (n8t0_hint_cons (n8t0S0143 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S1345 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S1376 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1382 n8t0H1382 n8t0Check1382 a hh2

def n8t0C1383 : Clause := [(127, false)]
def n8t0H1383 : List Clause := [n8t0C1382, n8t0C1368, n8t0C0747]
theorem n8t0Check1383 : check n8t0C1383 n8t0H1383 = true := by rfl
theorem n8t0S1383 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1383.eval a = true := by
  have hh : CNF.eval a n8t0H1383 = true :=
    (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1368 a h) (n8t0_hint_cons (n8t0S0747 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1383 n8t0H1383 n8t0Check1383 a hh2

def n8t0C1384 : Clause := [(138, false)]
def n8t0H1384 : List Clause := [n8t0C1383, n8t0C1369, n8t0C0769]
theorem n8t0Check1384 : check n8t0C1384 n8t0H1384 = true := by rfl
theorem n8t0S1384 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1384.eval a = true := by
  have hh : CNF.eval a n8t0H1384 = true :=
    (n8t0_hint_cons (n8t0S1383 a h) (n8t0_hint_cons (n8t0S1369 a h) (n8t0_hint_cons (n8t0S0769 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1384 n8t0H1384 n8t0Check1384 a hh2

def n8t0C1385 : Clause := [(148, false)]
def n8t0H1385 : List Clause := [n8t0C1383, n8t0C1374, n8t0C1384, n8t0C1382, n8t0C1351, n8t0C1192]
theorem n8t0Check1385 : check n8t0C1385 n8t0H1385 = true := by rfl
theorem n8t0S1385 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1385.eval a = true := by
  have hh : CNF.eval a n8t0H1385 = true :=
    (n8t0_hint_cons (n8t0S1383 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1384 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1192 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1385 n8t0H1385 n8t0Check1385 a hh2

def n8t0C1387 : Clause := [(74, true), (75, true), (83, false), (10, true)]
def n8t0H1387 : List Clause := [n8t0C1258, n8t0C1374, n8t0C1366, n8t0C1382, n8t0C1351, n8t0C0668, n8t0C0686, n8t0C0705, n8t0C0724, n8t0C0743, n8t0C0666, n8t0C0663, n8t0C0684, n8t0C1270, n8t0C0703, n8t0C0741, n8t0C0722]
theorem n8t0Check1387 : check n8t0C1387 n8t0H1387 = true := by rfl
theorem n8t0S1387 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1387.eval a = true := by
  have hh : CNF.eval a n8t0H1387 = true :=
    (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0666 a h) (n8t0_hint_cons (n8t0S0663 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S1270 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0722 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1387 n8t0H1387 n8t0Check1387 a hh2

def n8t0C1388 : Clause := [(14, false), (47, false), (5, false)]
def n8t0H1388 : List Clause := [n8t0C0428, n8t0C0467, n8t0C0504, n8t0C0584, n8t0C0589, n8t0C0596]
theorem n8t0Check1388 : check n8t0C1388 n8t0H1388 = true := by rfl
theorem n8t0S1388 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1388.eval a = true := by
  have hh : CNF.eval a n8t0H1388 = true :=
    (n8t0_hint_cons (n8t0S0428 a h) (n8t0_hint_cons (n8t0S0467 a h) (n8t0_hint_cons (n8t0S0504 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0596 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1388 n8t0H1388 n8t0Check1388 a hh2

def n8t0C1389 : Clause := [(40, true), (43, false), (5, false)]
def n8t0H1389 : List Clause := [n8t0C0589, n8t0C0590, n8t0C0335, n8t0C0396, n8t0C0582, n8t0C0579]
theorem n8t0Check1389 : check n8t0C1389 n8t0H1389 = true := by rfl
theorem n8t0S1389 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1389.eval a = true := by
  have hh : CNF.eval a n8t0H1389 = true :=
    (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0590 a h) (n8t0_hint_cons (n8t0S0335 a h) (n8t0_hint_cons (n8t0S0396 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S0579 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1389 n8t0H1389 n8t0Check1389 a hh2

def n8t0C1390 : Clause := [(2, false), (15, false), (229, true), (218, true), (33, true), (32, true), (31, true), (29, true), (28, true), (27, true), (26, true)]
def n8t0H1390 : List Clause := [n8t0C1152, n8t0C0022, n8t0C0027, n8t0C0443, n8t0C0939, n8t0C1150, n8t0C0960, n8t0C0958, n8t0C1131, n8t0C1273, n8t0C1112, n8t0C1093]
theorem n8t0Check1390 : check n8t0C1390 n8t0H1390 = true := by rfl
theorem n8t0S1390 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1390.eval a = true := by
  have hh : CNF.eval a n8t0H1390 = true :=
    (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S0022 a h) (n8t0_hint_cons (n8t0S0027 a h) (n8t0_hint_cons (n8t0S0443 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0960 a h) (n8t0_hint_cons (n8t0S0958 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1273 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1093 a h) (show CNF.eval a [] = true from rfl)))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1390 n8t0H1390 n8t0Check1390 a hh2

def n8t0C1391 : Clause := [(15, false), (229, true), (218, true), (47, false), (5, false)]
def n8t0H1391 : List Clause := [n8t0C0036, n8t0C0037, n8t0C0038, n8t0C0039, n8t0C0041, n8t0C0042, n8t0C0043, n8t0C1390, n8t0C0584, n8t0C1389, n8t0C0596, n8t0C0597, n8t0C0359, n8t0C0456, n8t0C0587, n8t0C0579, n8t0C0582]
theorem n8t0Check1391 : check n8t0C1391 n8t0H1391 = true := by rfl
theorem n8t0S1391 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1391.eval a = true := by
  have hh : CNF.eval a n8t0H1391 = true :=
    (n8t0_hint_cons (n8t0S0036 a h) (n8t0_hint_cons (n8t0S0037 a h) (n8t0_hint_cons (n8t0S0038 a h) (n8t0_hint_cons (n8t0S0039 a h) (n8t0_hint_cons (n8t0S0041 a h) (n8t0_hint_cons (n8t0S0042 a h) (n8t0_hint_cons (n8t0S0043 a h) (n8t0_hint_cons (n8t0S1390 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S1389 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0597 a h) (n8t0_hint_cons (n8t0S0359 a h) (n8t0_hint_cons (n8t0S0456 a h) (n8t0_hint_cons (n8t0S0587 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0582 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1391 n8t0H1391 n8t0Check1391 a hh2

def n8t0C1392 : Clause := [(43, true), (47, false), (5, false)]
def n8t0H1392 : List Clause := [n8t0C0596, n8t0C0597, n8t0C0412, n8t0C0351, n8t0C0456, n8t0C0587, n8t0C0579, n8t0C0582]
theorem n8t0Check1392 : check n8t0C1392 n8t0H1392 = true := by rfl
theorem n8t0S1392 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1392.eval a = true := by
  have hh : CNF.eval a n8t0H1392 = true :=
    (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0597 a h) (n8t0_hint_cons (n8t0S0412 a h) (n8t0_hint_cons (n8t0S0351 a h) (n8t0_hint_cons (n8t0S0456 a h) (n8t0_hint_cons (n8t0S0587 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0582 a h) (show CNF.eval a [] = true from rfl)))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1392 n8t0H1392 n8t0Check1392 a hh2

def n8t0C1393 : Clause := [(6, true), (83, false), (10, true)]
def n8t0H1393 : List Clause := [n8t0C1259, n8t0C1258, n8t0C1254, n8t0C1374, n8t0C1210, n8t0C1366, n8t0C1351, n8t0C1382, n8t0C1228, n8t0C1152, n8t0C1220, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C1197, n8t0C1195, n8t0C0786, n8t0C1335, n8t0C0648, n8t0C0668, n8t0C0686, n8t0C0705, n8t0C0724, n8t0C0743, n8t0C1387, n8t0C0646, n8t0C0631, n8t0C1263, n8t0C0618, n8t0C1380, n8t0C0607, n8t0C0608, n8t0C0703, n8t0C0032, n8t0C0033, n8t0C0034, n8t0C0035, n8t0C0036, n8t0C0037, n8t0C0038, n8t0C0039, n8t0C0041, n8t0C0042, n8t0C0043, n8t0C0722, n8t0C0741, n8t0C0763, n8t0C0784, n8t0C0805, n8t0C1269, n8t0C0864, n8t0C0882, n8t0C0901, n8t0C0923, n8t0C1388, n8t0C0760, n8t0C0782, n8t0C0803, n8t0C0821, n8t0C0840, n8t0C0862, n8t0C1276, n8t0C0899, n8t0C0921, n8t0C0942, n8t0C1391, n8t0C0779, n8t0C0801, n8t0C0819, n8t0C0838, n8t0C0860, n8t0C0878, n8t0C0897, n8t0C0919, n8t0C0940, n8t0C0961, n8t0C1392, n8t0C1389, n8t0C0584, n8t0C0022, n8t0C0027, n8t0C0937, n8t0C1150, n8t0C0959, n8t0C1131, n8t0C1273, n8t0C1112, n8t0C1093]
theorem n8t0Check1393 : check n8t0C1393 n8t0H1393 = true := by rfl
theorem n8t0S1393 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1393.eval a = true := by
  have hh : CNF.eval a n8t0H1393 = true :=
    (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S1195 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S1387 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S1263 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S1380 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0608 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0032 a h) (n8t0_hint_cons (n8t0S0033 a h) (n8t0_hint_cons (n8t0S0034 a h) (n8t0_hint_cons (n8t0S0035 a h) (n8t0_hint_cons (n8t0S0036 a h) (n8t0_hint_cons (n8t0S0037 a h) (n8t0_hint_cons (n8t0S0038 a h) (n8t0_hint_cons (n8t0S0039 a h) (n8t0_hint_cons (n8t0S0041 a h) (n8t0_hint_cons (n8t0S0042 a h) (n8t0_hint_cons (n8t0S0043 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0784 a h) (n8t0_hint_cons (n8t0S0805 a h) (n8t0_hint_cons (n8t0S1269 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0923 a h) (n8t0_hint_cons (n8t0S1388 a h) (n8t0_hint_cons (n8t0S0760 a h) (n8t0_hint_cons (n8t0S0782 a h) (n8t0_hint_cons (n8t0S0803 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0862 a h) (n8t0_hint_cons (n8t0S1276 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0921 a h) (n8t0_hint_cons (n8t0S0942 a h) (n8t0_hint_cons (n8t0S1391 a h) (n8t0_hint_cons (n8t0S0779 a h) (n8t0_hint_cons (n8t0S0801 a h) (n8t0_hint_cons (n8t0S0819 a h) (n8t0_hint_cons (n8t0S0838 a h) (n8t0_hint_cons (n8t0S0860 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S0919 a h) (n8t0_hint_cons (n8t0S0940 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S1392 a h) (n8t0_hint_cons (n8t0S1389 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0022 a h) (n8t0_hint_cons (n8t0S0027 a h) (n8t0_hint_cons (n8t0S0937 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1273 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1093 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1393 n8t0H1393 n8t0Check1393 a hh2

#print axioms n8t0S1393
end CampaignII.Berge.RUP
