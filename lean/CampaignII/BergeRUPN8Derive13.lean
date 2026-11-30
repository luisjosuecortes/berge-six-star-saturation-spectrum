import CampaignII.BergeRUPN8Derive12

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0C1360 : Clause := [(58, true), (93, true), (6, true), (188, true), (167, true), (145, true), (124, true), (13, true), (136, true), (11, false)]
def n8t0H1360 : List Clause := [n8t0C1152, n8t0C1228, n8t0C1254, n8t0C1351, n8t0C0031, n8t0C0082, n8t0C0097, n8t0C0108, n8t0C0109, n8t0C0110, n8t0C0111, n8t0C0112, n8t0C0113, n8t0C0114, n8t0C0115, n8t0C0116, n8t0C0117, n8t0C0011, n8t0C0579, n8t0C0783, n8t0C0803, n8t0C1358, n8t0C0800, n8t0C0822, n8t0C0843, n8t0C0861, n8t0C0880, n8t0C0899, n8t0C0882, n8t0C0901, n8t0C0921, n8t0C1356, n8t0C0923, n8t0C0942, n8t0C0202, n8t0C0203, n8t0C0206, n8t0C1150, n8t0C1131, n8t0C1112, n8t0C1093, n8t0C1359, n8t0C1357, n8t0C0497, n8t0C0473, n8t0C0819, n8t0C0629, n8t0C0841, n8t0C0644, n8t0C0859, n8t0C0661, n8t0C0878, n8t0C0680, n8t0C0897, n8t0C0702, n8t0C0919, n8t0C0720, n8t0C0940, n8t0C0739, n8t0C0961, n8t0C0761, n8t0C1273, n8t0C0779, n8t0C0959, n8t0C0798, n8t0C0938, n8t0C0817, n8t0C0917, n8t0C0839, n8t0C0895, n8t0C0857, n8t0C0876]
theorem n8t0Check1360 : check n8t0C1360 n8t0H1360 = true := by rfl
theorem n8t0S1360 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1360.eval a = true := by
  have hh : CNF.eval a n8t0H1360 = true :=
    (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S0031 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0097 a h) (n8t0_hint_cons (n8t0S0108 a h) (n8t0_hint_cons (n8t0S0109 a h) (n8t0_hint_cons (n8t0S0110 a h) (n8t0_hint_cons (n8t0S0111 a h) (n8t0_hint_cons (n8t0S0112 a h) (n8t0_hint_cons (n8t0S0113 a h) (n8t0_hint_cons (n8t0S0114 a h) (n8t0_hint_cons (n8t0S0115 a h) (n8t0_hint_cons (n8t0S0116 a h) (n8t0_hint_cons (n8t0S0117 a h) (n8t0_hint_cons (n8t0S0011 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0803 a h) (n8t0_hint_cons (n8t0S1358 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0822 a h) (n8t0_hint_cons (n8t0S0843 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0921 a h) (n8t0_hint_cons (n8t0S1356 a h) (n8t0_hint_cons (n8t0S0923 a h) (n8t0_hint_cons (n8t0S0942 a h) (n8t0_hint_cons (n8t0S0202 a h) (n8t0_hint_cons (n8t0S0203 a h) (n8t0_hint_cons (n8t0S0206 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1359 a h) (n8t0_hint_cons (n8t0S1357 a h) (n8t0_hint_cons (n8t0S0497 a h) (n8t0_hint_cons (n8t0S0473 a h) (n8t0_hint_cons (n8t0S0819 a h) (n8t0_hint_cons (n8t0S0629 a h) (n8t0_hint_cons (n8t0S0841 a h) (n8t0_hint_cons (n8t0S0644 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0661 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0680 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S0702 a h) (n8t0_hint_cons (n8t0S0919 a h) (n8t0_hint_cons (n8t0S0720 a h) (n8t0_hint_cons (n8t0S0940 a h) (n8t0_hint_cons (n8t0S0739 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S0761 a h) (n8t0_hint_cons (n8t0S1273 a h) (n8t0_hint_cons (n8t0S0779 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S0798 a h) (n8t0_hint_cons (n8t0S0938 a h) (n8t0_hint_cons (n8t0S0817 a h) (n8t0_hint_cons (n8t0S0917 a h) (n8t0_hint_cons (n8t0S0839 a h) (n8t0_hint_cons (n8t0S0895 a h) (n8t0_hint_cons (n8t0S0857 a h) (n8t0_hint_cons (n8t0S0876 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1360 n8t0H1360 n8t0Check1360 a hh2

def n8t0C1361 : Clause := [(6, true), (188, true), (167, true), (145, true), (124, true), (13, true), (136, true), (11, false)]
def n8t0H1361 : List Clause := [n8t0C1228, n8t0C1210, n8t0C1254, n8t0C0082, n8t0C0097, n8t0C0031, n8t0C0607, n8t0C0109, n8t0C0110, n8t0C0111, n8t0C0112, n8t0C0113, n8t0C0114, n8t0C0115, n8t0C0116, n8t0C0117, n8t0C0108, n8t0C0783, n8t0C0803, n8t0C1358, n8t0C0800, n8t0C0822, n8t0C0843, n8t0C0861, n8t0C0880, n8t0C0899, n8t0C0882, n8t0C0901, n8t0C0921, n8t0C1356, n8t0C0923, n8t0C0942, n8t0C1359, n8t0C0011, n8t0C0579, n8t0C0585, n8t0C0021, n8t0C0582, n8t0C0590, n8t0C0596, n8t0C0605, n8t0C0618, n8t0C0616, n8t0C0632, n8t0C1360, n8t0C0646, n8t0C0682, n8t0C0663]
theorem n8t0Check1361 : check n8t0C1361 n8t0H1361 = true := by rfl
theorem n8t0S1361 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1361.eval a = true := by
  have hh : CNF.eval a n8t0H1361 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0097 a h) (n8t0_hint_cons (n8t0S0031 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0109 a h) (n8t0_hint_cons (n8t0S0110 a h) (n8t0_hint_cons (n8t0S0111 a h) (n8t0_hint_cons (n8t0S0112 a h) (n8t0_hint_cons (n8t0S0113 a h) (n8t0_hint_cons (n8t0S0114 a h) (n8t0_hint_cons (n8t0S0115 a h) (n8t0_hint_cons (n8t0S0116 a h) (n8t0_hint_cons (n8t0S0117 a h) (n8t0_hint_cons (n8t0S0108 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0803 a h) (n8t0_hint_cons (n8t0S1358 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0822 a h) (n8t0_hint_cons (n8t0S0843 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0921 a h) (n8t0_hint_cons (n8t0S1356 a h) (n8t0_hint_cons (n8t0S0923 a h) (n8t0_hint_cons (n8t0S0942 a h) (n8t0_hint_cons (n8t0S1359 a h) (n8t0_hint_cons (n8t0S0011 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0585 a h) (n8t0_hint_cons (n8t0S0021 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S0590 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0605 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0616 a h) (n8t0_hint_cons (n8t0S0632 a h) (n8t0_hint_cons (n8t0S1360 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0663 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1361 n8t0H1361 n8t0Check1361 a hh2

def n8t0C1362 : Clause := [(13, true), (168, true), (157, true), (136, true), (125, true), (114, true), (11, false)]
def n8t0H1362 : List Clause := [n8t0C0108, n8t0C0109, n8t0C0110, n8t0C0111, n8t0C0112, n8t0C0113, n8t0C0114, n8t0C0115, n8t0C0116, n8t0C0117, n8t0C0783, n8t0C0741, n8t0C0763, n8t0C0781, n8t0C0803, n8t0C0824, n8t0C0845, n8t0C0863, n8t0C1358, n8t0C0800, n8t0C0822, n8t0C0843, n8t0C0861, n8t0C0880, n8t0C0899, n8t0C1356, n8t0C1361, n8t0C0050]
theorem n8t0Check1362 : check n8t0C1362 n8t0H1362 = true := by rfl
theorem n8t0S1362 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1362.eval a = true := by
  have hh : CNF.eval a n8t0H1362 = true :=
    (n8t0_hint_cons (n8t0S0108 a h) (n8t0_hint_cons (n8t0S0109 a h) (n8t0_hint_cons (n8t0S0110 a h) (n8t0_hint_cons (n8t0S0111 a h) (n8t0_hint_cons (n8t0S0112 a h) (n8t0_hint_cons (n8t0S0113 a h) (n8t0_hint_cons (n8t0S0114 a h) (n8t0_hint_cons (n8t0S0115 a h) (n8t0_hint_cons (n8t0S0116 a h) (n8t0_hint_cons (n8t0S0117 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0803 a h) (n8t0_hint_cons (n8t0S0824 a h) (n8t0_hint_cons (n8t0S0845 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S1358 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0822 a h) (n8t0_hint_cons (n8t0S0843 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S1356 a h) (n8t0_hint_cons (n8t0S1361 a h) (n8t0_hint_cons (n8t0S0050 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1362 n8t0H1362 n8t0Check1362 a hh2

def n8t0C1363 : Clause := [(115, true), (114, true), (11, false)]
def n8t0H1363 : List Clause := [n8t0C1352, n8t0C1258, n8t0C1259, n8t0C1271, n8t0C1351, n8t0C0108, n8t0C0109, n8t0C0110, n8t0C0111, n8t0C0112, n8t0C0113, n8t0C0114, n8t0C0115, n8t0C0116, n8t0C0117, n8t0C0097, n8t0C0688, n8t0C0710, n8t0C0728, n8t0C0082, n8t0C0667, n8t0C0686, n8t0C0708, n8t0C1225, n8t0C0726, n8t0C0750, n8t0C0769, n8t0C0787, n8t0C0746, n8t0C0744, n8t0C0767, n8t0C0765, n8t0C0785, n8t0C0783, n8t0C0805, n8t0C0807, n8t0C0826, n8t0C1362, n8t0C0129, n8t0C0131, n8t0C0559, n8t0C0802, n8t0C0762, n8t0C0824, n8t0C0781, n8t0C0845, n8t0C0800, n8t0C0863, n8t0C0822, n8t0C0843, n8t0C1356, n8t0C0861, n8t0C0899, n8t0C0880]
theorem n8t0Check1363 : check n8t0C1363 n8t0H1363 = true := by rfl
theorem n8t0S1363 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1363.eval a = true := by
  have hh : CNF.eval a n8t0H1363 = true :=
    (n8t0_hint_cons (n8t0S1352 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1271 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S0108 a h) (n8t0_hint_cons (n8t0S0109 a h) (n8t0_hint_cons (n8t0S0110 a h) (n8t0_hint_cons (n8t0S0111 a h) (n8t0_hint_cons (n8t0S0112 a h) (n8t0_hint_cons (n8t0S0113 a h) (n8t0_hint_cons (n8t0S0114 a h) (n8t0_hint_cons (n8t0S0115 a h) (n8t0_hint_cons (n8t0S0116 a h) (n8t0_hint_cons (n8t0S0117 a h) (n8t0_hint_cons (n8t0S0097 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0710 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0708 a h) (n8t0_hint_cons (n8t0S1225 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0750 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0787 a h) (n8t0_hint_cons (n8t0S0746 a h) (n8t0_hint_cons (n8t0S0744 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0805 a h) (n8t0_hint_cons (n8t0S0807 a h) (n8t0_hint_cons (n8t0S0826 a h) (n8t0_hint_cons (n8t0S1362 a h) (n8t0_hint_cons (n8t0S0129 a h) (n8t0_hint_cons (n8t0S0131 a h) (n8t0_hint_cons (n8t0S0559 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0762 a h) (n8t0_hint_cons (n8t0S0824 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0845 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0822 a h) (n8t0_hint_cons (n8t0S0843 a h) (n8t0_hint_cons (n8t0S1356 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0880 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1363 n8t0H1363 n8t0Check1363 a hh2

def n8t0C1364 : Clause := [(67, false), (60, true)]
def n8t0H1364 : List Clause := [n8t0C0633, n8t0C1335, n8t0C0044]
theorem n8t0Check1364 : check n8t0C1364 n8t0H1364 = true := by rfl
theorem n8t0S1364 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1364.eval a = true := by
  have hh : CNF.eval a n8t0H1364 = true :=
    (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0044 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1364 n8t0H1364 n8t0Check1364 a hh2

def n8t0C1365 : Clause := [(6, false), (11, false)]
def n8t0H1365 : List Clause := [n8t0C1258, n8t0C1351, n8t0C1206, n8t0C1254, n8t0C1210, n8t0C0031, n8t0C0607, n8t0C0011, n8t0C0579, n8t0C0585, n8t0C0082, n8t0C0097, n8t0C0621, n8t0C1364, n8t0C0648, n8t0C0665, n8t0C0684, n8t0C0667, n8t0C0686, n8t0C0706, n8t0C0724, n8t0C1363, n8t0C0722, n8t0C0704, n8t0C0682, n8t0C0663, n8t0C0646, n8t0C0044, n8t0C0469, n8t0C0506, n8t0C0631, n8t0C0589, n8t0C0619, n8t0C0596, n8t0C0605]
theorem n8t0Check1365 : check n8t0C1365 n8t0H1365 = true := by rfl
theorem n8t0S1365 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1365.eval a = true := by
  have hh : CNF.eval a n8t0H1365 = true :=
    (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S0031 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0011 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0585 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0097 a h) (n8t0_hint_cons (n8t0S0621 a h) (n8t0_hint_cons (n8t0S1364 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0706 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S1363 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0704 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0663 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S0044 a h) (n8t0_hint_cons (n8t0S0469 a h) (n8t0_hint_cons (n8t0S0506 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0619 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0605 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1365 n8t0H1365 n8t0Check1365 a hh2

def n8t0C1366 : Clause := [(11, false)]
def n8t0H1366 : List Clause := [n8t0C1210, n8t0C1258, n8t0C1206, n8t0C1351, n8t0C1254, n8t0C0011, n8t0C0031, n8t0C0082, n8t0C0097, n8t0C0579, n8t0C0607, n8t0C0667, n8t0C0686, n8t0C0585, n8t0C0621, n8t0C1364, n8t0C0648, n8t0C0665, n8t0C0684, n8t0C0706, n8t0C0724, n8t0C1363, n8t0C0722, n8t0C0704, n8t0C0682, n8t0C0663, n8t0C0646, n8t0C1365, n8t0C0618, n8t0C0632, n8t0C0631, n8t0C0616, n8t0C0473, n8t0C0510, n8t0C0605, n8t0C0589, n8t0C0596]
theorem n8t0Check1366 : check n8t0C1366 n8t0H1366 = true := by rfl
theorem n8t0S1366 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1366.eval a = true := by
  have hh : CNF.eval a n8t0H1366 = true :=
    (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0011 a h) (n8t0_hint_cons (n8t0S0031 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0097 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0585 a h) (n8t0_hint_cons (n8t0S0621 a h) (n8t0_hint_cons (n8t0S1364 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0706 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S1363 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0704 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0663 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S1365 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S0632 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0616 a h) (n8t0_hint_cons (n8t0S0473 a h) (n8t0_hint_cons (n8t0S0510 a h) (n8t0_hint_cons (n8t0S0605 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0596 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1366 n8t0H1366 n8t0Check1366 a hh2

def n8t0C1367 : Clause := [(107, false)]
def n8t0H1367 : List Clause := [n8t0C1366, n8t0C1271, n8t0C0709]
theorem n8t0Check1367 : check n8t0C1367 n8t0H1367 = true := by rfl
theorem n8t0S1367 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1367.eval a = true := by
  have hh : CNF.eval a n8t0H1367 = true :=
    (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1271 a h) (n8t0_hint_cons (n8t0S0709 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1367 n8t0H1367 n8t0Check1367 a hh2

def n8t0C1368 : Clause := [(117, false)]
def n8t0H1368 : List Clause := [n8t0C1367, n8t0C1351, n8t0C0728]
theorem n8t0Check1368 : check n8t0C1368 n8t0H1368 = true := by rfl
theorem n8t0S1368 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1368.eval a = true := by
  have hh : CNF.eval a n8t0H1368 = true :=
    (n8t0_hint_cons (n8t0S1367 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S0728 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1368 n8t0H1368 n8t0Check1368 a hh2

def n8t0C1369 : Clause := [(128, false)]
def n8t0H1369 : List Clause := [n8t0C1368, n8t0C1352, n8t0C0750]
theorem n8t0Check1369 : check n8t0C1369 n8t0H1369 = true := by rfl
theorem n8t0S1369 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1369.eval a = true := by
  have hh : CNF.eval a n8t0H1369 = true :=
    (n8t0_hint_cons (n8t0S1368 a h) (n8t0_hint_cons (n8t0S1352 a h) (n8t0_hint_cons (n8t0S0750 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1369 n8t0H1369 n8t0Check1369 a hh2

def n8t0C1370 : Clause := [(3, true), (47, false), (7, false)]
def n8t0H1370 : List Clause := [n8t0C0001, n8t0C0577, n8t0C0580, n8t0C0585, n8t0C0589, n8t0C0596, n8t0C0597, n8t0C0414, n8t0C0587, n8t0C0582]
theorem n8t0Check1370 : check n8t0C1370 n8t0H1370 = true := by rfl
theorem n8t0S1370 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1370.eval a = true := by
  have hh : CNF.eval a n8t0H1370 = true :=
    (n8t0_hint_cons (n8t0S0001 a h) (n8t0_hint_cons (n8t0S0577 a h) (n8t0_hint_cons (n8t0S0580 a h) (n8t0_hint_cons (n8t0S0585 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0597 a h) (n8t0_hint_cons (n8t0S0414 a h) (n8t0_hint_cons (n8t0S0587 a h) (n8t0_hint_cons (n8t0S0582 a h) (show CNF.eval a [] = true from rfl)))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1370 n8t0H1370 n8t0Check1370 a hh2

def n8t0C1371 : Clause := [(47, false), (7, false)]
def n8t0H1371 : List Clause := [n8t0C0001, n8t0C0577, n8t0C0580, n8t0C0585, n8t0C1370, n8t0C0458, n8t0C0398, n8t0C0596, n8t0C0582, n8t0C0590]
theorem n8t0Check1371 : check n8t0C1371 n8t0H1371 = true := by rfl
theorem n8t0S1371 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1371.eval a = true := by
  have hh : CNF.eval a n8t0H1371 = true :=
    (n8t0_hint_cons (n8t0S0001 a h) (n8t0_hint_cons (n8t0S0577 a h) (n8t0_hint_cons (n8t0S0580 a h) (n8t0_hint_cons (n8t0S0585 a h) (n8t0_hint_cons (n8t0S1370 a h) (n8t0_hint_cons (n8t0S0458 a h) (n8t0_hint_cons (n8t0S0398 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S0590 a h) (show CNF.eval a [] = true from rfl)))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1371 n8t0H1371 n8t0Check1371 a hh2

def n8t0C1373 : Clause := [(13, true), (7, false)]
def n8t0H1373 : List Clause := [n8t0C1258, n8t0C1259, n8t0C1368, n8t0C1369, n8t0C1210, n8t0C1254, n8t0C1351, n8t0C1366, n8t0C0061, n8t0C0062, n8t0C0063, n8t0C0064, n8t0C0065, n8t0C0066, n8t0C0067, n8t0C0068, n8t0C0069, n8t0C0070, n8t0C0044, n8t0C0028, n8t0C0607, n8t0C0618, n8t0C1371, n8t0C0605, n8t0C0616, n8t0C0632, n8t0C0646, n8t0C1335, n8t0C0648, n8t0C0668, n8t0C0689, n8t0C0707, n8t0C1225, n8t0C0769, n8t0C1190, n8t0C0726, n8t0C0666, n8t0C0687, n8t0C0705, n8t0C0724, n8t0C0746, n8t0C0767, n8t0C0785, n8t0C0804, n8t0C0823, n8t0C0842, n8t0C0864, n8t0C1249, n8t0C0663, n8t0C0685, n8t0C0703, n8t0C0722, n8t0C0744, n8t0C0765, n8t0C0783, n8t0C0802, n8t0C0821, n8t0C0840, n8t0C0862, n8t0C1276, n8t0C1232, n8t0C0741, n8t0C0763, n8t0C0781, n8t0C0800, n8t0C0819, n8t0C0838, n8t0C0860, n8t0C1244, n8t0C0836, n8t0C0817, n8t0C0798, n8t0C0779, n8t0C0760, n8t0C0761, n8t0C0543, n8t0C0739, n8t0C0682, n8t0C0720, n8t0C0701]
theorem n8t0Check1373 : check n8t0C1373 n8t0H1373 = true := by rfl
theorem n8t0S1373 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1373.eval a = true := by
  have hh : CNF.eval a n8t0H1373 = true :=
    (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1368 a h) (n8t0_hint_cons (n8t0S1369 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S0061 a h) (n8t0_hint_cons (n8t0S0062 a h) (n8t0_hint_cons (n8t0S0063 a h) (n8t0_hint_cons (n8t0S0064 a h) (n8t0_hint_cons (n8t0S0065 a h) (n8t0_hint_cons (n8t0S0066 a h) (n8t0_hint_cons (n8t0S0067 a h) (n8t0_hint_cons (n8t0S0068 a h) (n8t0_hint_cons (n8t0S0069 a h) (n8t0_hint_cons (n8t0S0070 a h) (n8t0_hint_cons (n8t0S0044 a h) (n8t0_hint_cons (n8t0S0028 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0618 a h) (n8t0_hint_cons (n8t0S1371 a h) (n8t0_hint_cons (n8t0S0605 a h) (n8t0_hint_cons (n8t0S0616 a h) (n8t0_hint_cons (n8t0S0632 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S1225 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S1190 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0666 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0746 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0823 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S1249 a h) (n8t0_hint_cons (n8t0S0663 a h) (n8t0_hint_cons (n8t0S0685 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0744 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0862 a h) (n8t0_hint_cons (n8t0S1276 a h) (n8t0_hint_cons (n8t0S1232 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0819 a h) (n8t0_hint_cons (n8t0S0838 a h) (n8t0_hint_cons (n8t0S0860 a h) (n8t0_hint_cons (n8t0S1244 a h) (n8t0_hint_cons (n8t0S0836 a h) (n8t0_hint_cons (n8t0S0817 a h) (n8t0_hint_cons (n8t0S0798 a h) (n8t0_hint_cons (n8t0S0779 a h) (n8t0_hint_cons (n8t0S0760 a h) (n8t0_hint_cons (n8t0S0761 a h) (n8t0_hint_cons (n8t0S0543 a h) (n8t0_hint_cons (n8t0S0739 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0720 a h) (n8t0_hint_cons (n8t0S0701 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1373 n8t0H1373 n8t0Check1373 a hh2

#print axioms n8t0S1373
end CampaignII.Berge.RUP
