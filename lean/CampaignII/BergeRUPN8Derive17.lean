import CampaignII.BergeRUPN8Derive16

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0C1419 : Clause := [(27, true), (299, false), (10, true)]
def n8t0H1419 : List Clause := [n8t0C1228, n8t0C1258, n8t0C1259, n8t0C1374, n8t0C1254, n8t0C1382, n8t0C1351, n8t0C1366, n8t0C1414, n8t0C1415, n8t0C0087, n8t0C0153, n8t0C0201, n8t0C0202, n8t0C0203, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C1197, n8t0C1403, n8t0C0648, n8t0C0668, n8t0C0686, n8t0C0705, n8t0C0724, n8t0C0743, n8t0C1413, n8t0C0684, n8t0C0703, n8t0C0722, n8t0C0741, n8t0C0763, n8t0C0784, n8t0C1402, n8t0C0682, n8t0C0701, n8t0C0720, n8t0C0739, n8t0C0761, n8t0C0782, n8t0C0803, n8t0C0800, n8t0C0822, n8t0C1377, n8t0C1412, n8t0C0861, n8t0C1276, n8t0C1303, n8t0C0859, n8t0C0899, n8t0C1220, n8t0C0864, n8t0C1195, n8t0C0786, n8t0C1312, n8t0C0921, n8t0C0923, n8t0C0942, n8t0C1418, n8t0C0165, n8t0C0171, n8t0C0190, n8t0C0225, n8t0C1292, n8t0C0878, n8t0C1074, n8t0C0897, n8t0C1055, n8t0C0919, n8t0C1036, n8t0C0940, n8t0C1017, n8t0C0961, n8t0C0959, n8t0C0979, n8t0C0977, n8t0C0999]
theorem n8t0Check1419 : check n8t0C1419 n8t0H1419 = true := by rfl
theorem n8t0S1419 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1419.eval a = true := by
  have hh : CNF.eval a n8t0H1419 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1414 a h) (n8t0_hint_cons (n8t0S1415 a h) (n8t0_hint_cons (n8t0S0087 a h) (n8t0_hint_cons (n8t0S0153 a h) (n8t0_hint_cons (n8t0S0201 a h) (n8t0_hint_cons (n8t0S0202 a h) (n8t0_hint_cons (n8t0S0203 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S1403 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S1413 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0784 a h) (n8t0_hint_cons (n8t0S1402 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0701 a h) (n8t0_hint_cons (n8t0S0720 a h) (n8t0_hint_cons (n8t0S0739 a h) (n8t0_hint_cons (n8t0S0761 a h) (n8t0_hint_cons (n8t0S0782 a h) (n8t0_hint_cons (n8t0S0803 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0822 a h) (n8t0_hint_cons (n8t0S1377 a h) (n8t0_hint_cons (n8t0S1412 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S1276 a h) (n8t0_hint_cons (n8t0S1303 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S1195 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S1312 a h) (n8t0_hint_cons (n8t0S0921 a h) (n8t0_hint_cons (n8t0S0923 a h) (n8t0_hint_cons (n8t0S0942 a h) (n8t0_hint_cons (n8t0S1418 a h) (n8t0_hint_cons (n8t0S0165 a h) (n8t0_hint_cons (n8t0S0171 a h) (n8t0_hint_cons (n8t0S0190 a h) (n8t0_hint_cons (n8t0S0225 a h) (n8t0_hint_cons (n8t0S1292 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S0919 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S0940 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S0977 a h) (n8t0_hint_cons (n8t0S0999 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1419 n8t0H1419 n8t0Check1419 a hh2

def n8t0C1420 : Clause := [(299, false), (10, true)]
def n8t0H1420 : List Clause := [n8t0C1228, n8t0C1258, n8t0C1259, n8t0C1374, n8t0C1254, n8t0C1382, n8t0C1351, n8t0C1366, n8t0C1414, n8t0C1415, n8t0C0087, n8t0C0153, n8t0C0201, n8t0C0202, n8t0C0203, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C1197, n8t0C1403, n8t0C0648, n8t0C0668, n8t0C0686, n8t0C0705, n8t0C0724, n8t0C0743, n8t0C1413, n8t0C0684, n8t0C0703, n8t0C0722, n8t0C0741, n8t0C0763, n8t0C0784, n8t0C1402, n8t0C0682, n8t0C0701, n8t0C0720, n8t0C0739, n8t0C0761, n8t0C0782, n8t0C0803, n8t0C0800, n8t0C0822, n8t0C1377, n8t0C1412, n8t0C0861, n8t0C1276, n8t0C1303, n8t0C0859, n8t0C0899, n8t0C1220, n8t0C0864, n8t0C1195, n8t0C0786, n8t0C1312, n8t0C0921, n8t0C0923, n8t0C0942, n8t0C1419, n8t0C0166, n8t0C0172, n8t0C0191, n8t0C0222, n8t0C0231, n8t0C1292, n8t0C0878, n8t0C1074, n8t0C0897, n8t0C1055, n8t0C0919, n8t0C1036, n8t0C0940, n8t0C0961, n8t0C0959, n8t0C0979, n8t0C0977, n8t0C0998, n8t0C0996, n8t0C1018]
theorem n8t0Check1420 : check n8t0C1420 n8t0H1420 = true := by rfl
theorem n8t0S1420 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1420.eval a = true := by
  have hh : CNF.eval a n8t0H1420 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1414 a h) (n8t0_hint_cons (n8t0S1415 a h) (n8t0_hint_cons (n8t0S0087 a h) (n8t0_hint_cons (n8t0S0153 a h) (n8t0_hint_cons (n8t0S0201 a h) (n8t0_hint_cons (n8t0S0202 a h) (n8t0_hint_cons (n8t0S0203 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S1403 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S1413 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0784 a h) (n8t0_hint_cons (n8t0S1402 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0701 a h) (n8t0_hint_cons (n8t0S0720 a h) (n8t0_hint_cons (n8t0S0739 a h) (n8t0_hint_cons (n8t0S0761 a h) (n8t0_hint_cons (n8t0S0782 a h) (n8t0_hint_cons (n8t0S0803 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0822 a h) (n8t0_hint_cons (n8t0S1377 a h) (n8t0_hint_cons (n8t0S1412 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S1276 a h) (n8t0_hint_cons (n8t0S1303 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S1195 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S1312 a h) (n8t0_hint_cons (n8t0S0921 a h) (n8t0_hint_cons (n8t0S0923 a h) (n8t0_hint_cons (n8t0S0942 a h) (n8t0_hint_cons (n8t0S1419 a h) (n8t0_hint_cons (n8t0S0166 a h) (n8t0_hint_cons (n8t0S0172 a h) (n8t0_hint_cons (n8t0S0191 a h) (n8t0_hint_cons (n8t0S0222 a h) (n8t0_hint_cons (n8t0S0231 a h) (n8t0_hint_cons (n8t0S1292 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S0919 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S0940 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S0977 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S0996 a h) (n8t0_hint_cons (n8t0S1018 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1420 n8t0H1420 n8t0Check1420 a hh2

def n8t0C1421 : Clause := [(164, true), (228, true), (217, true), (165, true), (206, true), (27, true), (26, true), (20, true), (298, false), (299, true), (21, true), (29, true), (28, true), (25, true), (19, true)]
def n8t0H1421 : List Clause := [n8t0C0839, n8t0C0857, n8t0C0876, n8t0C0895, n8t0C0917, n8t0C0938, n8t0C1242, n8t0C0959, n8t0C0175, n8t0C0977, n8t0C0836, n8t0C0996, n8t0C0855, n8t0C1015, n8t0C0874, n8t0C1034, n8t0C0893, n8t0C1053, n8t0C0915, n8t0C1073, n8t0C0936, n8t0C1051, n8t0C0957, n8t0C1032, n8t0C0975, n8t0C1013, n8t0C0994]
theorem n8t0Check1421 : check n8t0C1421 n8t0H1421 = true := by rfl
theorem n8t0S1421 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1421.eval a = true := by
  have hh : CNF.eval a n8t0H1421 = true :=
    (n8t0_hint_cons (n8t0S0839 a h) (n8t0_hint_cons (n8t0S0857 a h) (n8t0_hint_cons (n8t0S0876 a h) (n8t0_hint_cons (n8t0S0895 a h) (n8t0_hint_cons (n8t0S0917 a h) (n8t0_hint_cons (n8t0S0938 a h) (n8t0_hint_cons (n8t0S1242 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S0175 a h) (n8t0_hint_cons (n8t0S0977 a h) (n8t0_hint_cons (n8t0S0836 a h) (n8t0_hint_cons (n8t0S0996 a h) (n8t0_hint_cons (n8t0S0855 a h) (n8t0_hint_cons (n8t0S1015 a h) (n8t0_hint_cons (n8t0S0874 a h) (n8t0_hint_cons (n8t0S1034 a h) (n8t0_hint_cons (n8t0S0893 a h) (n8t0_hint_cons (n8t0S1053 a h) (n8t0_hint_cons (n8t0S0915 a h) (n8t0_hint_cons (n8t0S1073 a h) (n8t0_hint_cons (n8t0S0936 a h) (n8t0_hint_cons (n8t0S1051 a h) (n8t0_hint_cons (n8t0S0957 a h) (n8t0_hint_cons (n8t0S1032 a h) (n8t0_hint_cons (n8t0S0975 a h) (n8t0_hint_cons (n8t0S1013 a h) (n8t0_hint_cons (n8t0S0994 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1421 n8t0H1421 n8t0Check1421 a hh2

def n8t0C1422 : Clause := [(10, true)]
def n8t0H1422 : List Clause := [n8t0C1259, n8t0C1374, n8t0C1254, n8t0C1258, n8t0C1366, n8t0C1382, n8t0C1351, n8t0C1152, n8t0C0688, n8t0C1220, n8t0C1195, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C1197, n8t0C0786, n8t0C1402, n8t0C0682, n8t0C0701, n8t0C0720, n8t0C0739, n8t0C1403, n8t0C0648, n8t0C0668, n8t0C0686, n8t0C0705, n8t0C0724, n8t0C0743, n8t0C1413, n8t0C0684, n8t0C0703, n8t0C0722, n8t0C0741, n8t0C0763, n8t0C0761, n8t0C0784, n8t0C0782, n8t0C1412, n8t0C0803, n8t0C0864, n8t0C1414, n8t0C0861, n8t0C1312, n8t0C1415, n8t0C0153, n8t0C0201, n8t0C0202, n8t0C0203, n8t0C0204, n8t0C0205, n8t0C0206, n8t0C0800, n8t0C1150, n8t0C0822, n8t0C1377, n8t0C1276, n8t0C1303, n8t0C0859, n8t0C0899, n8t0C0921, n8t0C1420, n8t0C1093, n8t0C1112, n8t0C1131, n8t0C1240, n8t0C0150, n8t0C0194, n8t0C0228, n8t0C0234, n8t0C0779, n8t0C0878, n8t0C0798, n8t0C0897, n8t0C0820, n8t0C0919, n8t0C0940, n8t0C1421, n8t0C0817, n8t0C0163, n8t0C0169, n8t0C0838, n8t0C1242, n8t0C0857, n8t0C0917, n8t0C0876, n8t0C0895]
theorem n8t0Check1422 : check n8t0C1422 n8t0H1422 = true := by rfl
theorem n8t0S1422 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1422.eval a = true := by
  have hh : CNF.eval a n8t0H1422 = true :=
    (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S1195 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S1402 a h) (n8t0_hint_cons (n8t0S0682 a h) (n8t0_hint_cons (n8t0S0701 a h) (n8t0_hint_cons (n8t0S0720 a h) (n8t0_hint_cons (n8t0S0739 a h) (n8t0_hint_cons (n8t0S1403 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S1413 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0761 a h) (n8t0_hint_cons (n8t0S0784 a h) (n8t0_hint_cons (n8t0S0782 a h) (n8t0_hint_cons (n8t0S1412 a h) (n8t0_hint_cons (n8t0S0803 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S1414 a h) (n8t0_hint_cons (n8t0S0861 a h) (n8t0_hint_cons (n8t0S1312 a h) (n8t0_hint_cons (n8t0S1415 a h) (n8t0_hint_cons (n8t0S0153 a h) (n8t0_hint_cons (n8t0S0201 a h) (n8t0_hint_cons (n8t0S0202 a h) (n8t0_hint_cons (n8t0S0203 a h) (n8t0_hint_cons (n8t0S0204 a h) (n8t0_hint_cons (n8t0S0205 a h) (n8t0_hint_cons (n8t0S0206 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0822 a h) (n8t0_hint_cons (n8t0S1377 a h) (n8t0_hint_cons (n8t0S1276 a h) (n8t0_hint_cons (n8t0S1303 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0921 a h) (n8t0_hint_cons (n8t0S1420 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1240 a h) (n8t0_hint_cons (n8t0S0150 a h) (n8t0_hint_cons (n8t0S0194 a h) (n8t0_hint_cons (n8t0S0228 a h) (n8t0_hint_cons (n8t0S0234 a h) (n8t0_hint_cons (n8t0S0779 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0798 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S0820 a h) (n8t0_hint_cons (n8t0S0919 a h) (n8t0_hint_cons (n8t0S0940 a h) (n8t0_hint_cons (n8t0S1421 a h) (n8t0_hint_cons (n8t0S0817 a h) (n8t0_hint_cons (n8t0S0163 a h) (n8t0_hint_cons (n8t0S0169 a h) (n8t0_hint_cons (n8t0S0838 a h) (n8t0_hint_cons (n8t0S1242 a h) (n8t0_hint_cons (n8t0S0857 a h) (n8t0_hint_cons (n8t0S0917 a h) (n8t0_hint_cons (n8t0S0876 a h) (n8t0_hint_cons (n8t0S0895 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1422 n8t0H1422 n8t0Check1422 a hh2

def n8t0C1424 : Clause := [(5, false)]
def n8t0H1424 : List Clause := [n8t0C1422, n8t0C0030]
theorem n8t0Check1424 : check n8t0C1424 n8t0H1424 = true := by rfl
theorem n8t0S1424 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1424.eval a = true := by
  have hh : CNF.eval a n8t0H1424 = true :=
    (n8t0_hint_cons (n8t0S1422 a h) (n8t0_hint_cons (n8t0S0030 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1424 n8t0H1424 n8t0Check1424 a hh2

def n8t0C1425 : Clause := [(9, false)]
def n8t0H1425 : List Clause := [n8t0C1422, n8t0C0081]
theorem n8t0Check1425 : check n8t0C1425 n8t0H1425 = true := by rfl
theorem n8t0S1425 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1425.eval a = true := by
  have hh : CNF.eval a n8t0H1425 = true :=
    (n8t0_hint_cons (n8t0S1422 a h) (n8t0_hint_cons (n8t0S0081 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1425 n8t0H1425 n8t0Check1425 a hh2

def n8t0C1426 : Clause := [(15, false)]
def n8t0H1426 : List Clause := [n8t0C1422, n8t0C0098]
theorem n8t0Check1426 : check n8t0C1426 n8t0H1426 = true := by rfl
theorem n8t0S1426 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1426.eval a = true := by
  have hh : CNF.eval a n8t0H1426 = true :=
    (n8t0_hint_cons (n8t0S1422 a h) (n8t0_hint_cons (n8t0S0098 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1426 n8t0H1426 n8t0Check1426 a hh2

def n8t0C1427 : Clause := [(19, false)]
def n8t0H1427 : List Clause := [n8t0C1422, n8t0C0099]
theorem n8t0Check1427 : check n8t0C1427 n8t0H1427 = true := by rfl
theorem n8t0S1427 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1427.eval a = true := by
  have hh : CNF.eval a n8t0H1427 = true :=
    (n8t0_hint_cons (n8t0S1422 a h) (n8t0_hint_cons (n8t0S0099 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1427 n8t0H1427 n8t0Check1427 a hh2

def n8t0C1428 : Clause := [(20, false)]
def n8t0H1428 : List Clause := [n8t0C1422, n8t0C0100]
theorem n8t0Check1428 : check n8t0C1428 n8t0H1428 = true := by rfl
theorem n8t0S1428 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1428.eval a = true := by
  have hh : CNF.eval a n8t0H1428 = true :=
    (n8t0_hint_cons (n8t0S1422 a h) (n8t0_hint_cons (n8t0S0100 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1428 n8t0H1428 n8t0Check1428 a hh2

def n8t0C1429 : Clause := [(21, false)]
def n8t0H1429 : List Clause := [n8t0C1422, n8t0C0101]
theorem n8t0Check1429 : check n8t0C1429 n8t0H1429 = true := by rfl
theorem n8t0S1429 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1429.eval a = true := by
  have hh : CNF.eval a n8t0H1429 = true :=
    (n8t0_hint_cons (n8t0S1422 a h) (n8t0_hint_cons (n8t0S0101 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1429 n8t0H1429 n8t0Check1429 a hh2

def n8t0C1430 : Clause := [(25, false)]
def n8t0H1430 : List Clause := [n8t0C1422, n8t0C0102]
theorem n8t0Check1430 : check n8t0C1430 n8t0H1430 = true := by rfl
theorem n8t0S1430 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1430.eval a = true := by
  have hh : CNF.eval a n8t0H1430 = true :=
    (n8t0_hint_cons (n8t0S1422 a h) (n8t0_hint_cons (n8t0S0102 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1430 n8t0H1430 n8t0Check1430 a hh2

def n8t0C1431 : Clause := [(26, false)]
def n8t0H1431 : List Clause := [n8t0C1422, n8t0C0103]
theorem n8t0Check1431 : check n8t0C1431 n8t0H1431 = true := by rfl
theorem n8t0S1431 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1431.eval a = true := by
  have hh : CNF.eval a n8t0H1431 = true :=
    (n8t0_hint_cons (n8t0S1422 a h) (n8t0_hint_cons (n8t0S0103 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1431 n8t0H1431 n8t0Check1431 a hh2

def n8t0C1432 : Clause := [(27, false)]
def n8t0H1432 : List Clause := [n8t0C1422, n8t0C0104]
theorem n8t0Check1432 : check n8t0C1432 n8t0H1432 = true := by rfl
theorem n8t0S1432 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1432.eval a = true := by
  have hh : CNF.eval a n8t0H1432 = true :=
    (n8t0_hint_cons (n8t0S1422 a h) (n8t0_hint_cons (n8t0S0104 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1432 n8t0H1432 n8t0Check1432 a hh2

def n8t0C1433 : Clause := [(31, false)]
def n8t0H1433 : List Clause := [n8t0C1422, n8t0C0105]
theorem n8t0Check1433 : check n8t0C1433 n8t0H1433 = true := by rfl
theorem n8t0S1433 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1433.eval a = true := by
  have hh : CNF.eval a n8t0H1433 = true :=
    (n8t0_hint_cons (n8t0S1422 a h) (n8t0_hint_cons (n8t0S0105 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1433 n8t0H1433 n8t0Check1433 a hh2

def n8t0C1434 : Clause := [(32, false)]
def n8t0H1434 : List Clause := [n8t0C1422, n8t0C0106]
theorem n8t0Check1434 : check n8t0C1434 n8t0H1434 = true := by rfl
theorem n8t0S1434 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1434.eval a = true := by
  have hh : CNF.eval a n8t0H1434 = true :=
    (n8t0_hint_cons (n8t0S1422 a h) (n8t0_hint_cons (n8t0S0106 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1434 n8t0H1434 n8t0Check1434 a hh2

def n8t0C1435 : Clause := [(33, false)]
def n8t0H1435 : List Clause := [n8t0C1422, n8t0C0107]
theorem n8t0Check1435 : check n8t0C1435 n8t0H1435 = true := by rfl
theorem n8t0S1435 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1435.eval a = true := by
  have hh : CNF.eval a n8t0H1435 = true :=
    (n8t0_hint_cons (n8t0S1422 a h) (n8t0_hint_cons (n8t0S0107 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1435 n8t0H1435 n8t0Check1435 a hh2

def n8t0C1437 : Clause := [(53, false)]
def n8t0H1437 : List Clause := [n8t0C1424, n8t0C1210, n8t0C0607]
theorem n8t0Check1437 : check n8t0C1437 n8t0H1437 = true := by rfl
theorem n8t0S1437 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1437.eval a = true := by
  have hh : CNF.eval a n8t0H1437 = true :=
    (n8t0_hint_cons (n8t0S1424 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S0607 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1437 n8t0H1437 n8t0Check1437 a hh2

def n8t0C1438 : Clause := [(85, false)]
def n8t0H1438 : List Clause := [n8t0C1425, n8t0C1258, n8t0C0667]
theorem n8t0Check1438 : check n8t0C1438 n8t0H1438 = true := by rfl
theorem n8t0S1438 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1438.eval a = true := by
  have hh : CNF.eval a n8t0H1438 = true :=
    (n8t0_hint_cons (n8t0S1425 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S0667 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1438 n8t0H1438 n8t0Check1438 a hh2

def n8t0C1441 : Clause := [(60, false)]
def n8t0H1441 : List Clause := [n8t0C1437, n8t0C1206, n8t0C0621]
theorem n8t0Check1441 : check n8t0C1441 n8t0H1441 = true := by rfl
theorem n8t0S1441 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1441.eval a = true := by
  have hh : CNF.eval a n8t0H1441 = true :=
    (n8t0_hint_cons (n8t0S1437 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S0621 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1441 n8t0H1441 n8t0Check1441 a hh2

def n8t0C1442 : Clause := [(96, false)]
def n8t0H1442 : List Clause := [n8t0C1438, n8t0C1259, n8t0C0689]
theorem n8t0Check1442 : check n8t0C1442 n8t0H1442 = true := by rfl
theorem n8t0S1442 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1442.eval a = true := by
  have hh : CNF.eval a n8t0H1442 = true :=
    (n8t0_hint_cons (n8t0S1438 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S0689 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1442 n8t0H1442 n8t0Check1442 a hh2

def n8t0C1443 : Clause := [(67, false)]
def n8t0H1443 : List Clause := [n8t0C1441, n8t0C1364]
theorem n8t0Check1443 : check n8t0C1443 n8t0H1443 = true := by rfl
theorem n8t0S1443 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1443.eval a = true := by
  have hh : CNF.eval a n8t0H1443 = true :=
    (n8t0_hint_cons (n8t0S1441 a h) (n8t0_hint_cons (n8t0S1364 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1443 n8t0H1443 n8t0Check1443 a hh2

def n8t0C1444 : Clause := [(106, false)]
def n8t0H1444 : List Clause := [n8t0C1442, n8t0C1366, n8t0C0707]
theorem n8t0Check1444 : check n8t0C1444 n8t0H1444 = true := by rfl
theorem n8t0S1444 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1444.eval a = true := by
  have hh : CNF.eval a n8t0H1444 = true :=
    (n8t0_hint_cons (n8t0S1442 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S0707 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1444 n8t0H1444 n8t0Check1444 a hh2

def n8t0C1445 : Clause := [(75, false)]
def n8t0H1445 : List Clause := [n8t0C1443, n8t0C1254, n8t0C0648]
theorem n8t0Check1445 : check n8t0C1445 n8t0H1445 = true := by rfl
theorem n8t0S1445 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1445.eval a = true := by
  have hh : CNF.eval a n8t0H1445 = true :=
    (n8t0_hint_cons (n8t0S1443 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0648 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1445 n8t0H1445 n8t0Check1445 a hh2

def n8t0C1446 : Clause := [(116, false)]
def n8t0H1446 : List Clause := [n8t0C1444, n8t0C1351, n8t0C0726]
theorem n8t0Check1446 : check n8t0C1446 n8t0H1446 = true := by rfl
theorem n8t0S1446 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1446.eval a = true := by
  have hh : CNF.eval a n8t0H1446 = true :=
    (n8t0_hint_cons (n8t0S1444 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S0726 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1446 n8t0H1446 n8t0Check1446 a hh2

def n8t0C1447 : Clause := [(84, false)]
def n8t0H1447 : List Clause := [n8t0C1445, n8t0C1425, n8t0C0665]
theorem n8t0Check1447 : check n8t0C1447 n8t0H1447 = true := by rfl
theorem n8t0S1447 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1447.eval a = true := by
  have hh : CNF.eval a n8t0H1447 = true :=
    (n8t0_hint_cons (n8t0S1445 a h) (n8t0_hint_cons (n8t0S1425 a h) (n8t0_hint_cons (n8t0S0665 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1447 n8t0H1447 n8t0Check1447 a hh2

def n8t0C1448 : Clause := [(126, false)]
def n8t0H1448 : List Clause := [n8t0C1446, n8t0C1382, n8t0C0745]
theorem n8t0Check1448 : check n8t0C1448 n8t0H1448 = true := by rfl
theorem n8t0S1448 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1448.eval a = true := by
  have hh : CNF.eval a n8t0H1448 = true :=
    (n8t0_hint_cons (n8t0S1446 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S0745 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1448 n8t0H1448 n8t0Check1448 a hh2

def n8t0C1449 : Clause := [(95, false)]
def n8t0H1449 : List Clause := [n8t0C1447, n8t0C1438, n8t0C0687]
theorem n8t0Check1449 : check n8t0C1449 n8t0H1449 = true := by rfl
theorem n8t0S1449 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1449.eval a = true := by
  have hh : CNF.eval a n8t0H1449 = true :=
    (n8t0_hint_cons (n8t0S1447 a h) (n8t0_hint_cons (n8t0S1438 a h) (n8t0_hint_cons (n8t0S0687 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1449 n8t0H1449 n8t0Check1449 a hh2

def n8t0C1450 : Clause := [(137, false)]
def n8t0H1450 : List Clause := [n8t0C1448, n8t0C1383, n8t0C0767]
theorem n8t0Check1450 : check n8t0C1450 n8t0H1450 = true := by rfl
theorem n8t0S1450 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1450.eval a = true := by
  have hh : CNF.eval a n8t0H1450 = true :=
    (n8t0_hint_cons (n8t0S1448 a h) (n8t0_hint_cons (n8t0S1383 a h) (n8t0_hint_cons (n8t0S0767 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1450 n8t0H1450 n8t0Check1450 a hh2

def n8t0C1451 : Clause := [(105, false)]
def n8t0H1451 : List Clause := [n8t0C1449, n8t0C1366, n8t0C0705]
theorem n8t0Check1451 : check n8t0C1451 n8t0H1451 = true := by rfl
theorem n8t0S1451 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1451.eval a = true := by
  have hh : CNF.eval a n8t0H1451 = true :=
    (n8t0_hint_cons (n8t0S1449 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S0705 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1451 n8t0H1451 n8t0Check1451 a hh2

def n8t0C1452 : Clause := [(147, false)]
def n8t0H1452 : List Clause := [n8t0C1449, n8t0C1444, n8t0C1450, n8t0C1447, n8t0C1382, n8t0C1343]
theorem n8t0Check1452 : check n8t0C1452 n8t0H1452 = true := by rfl
theorem n8t0S1452 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1452.eval a = true := by
  have hh : CNF.eval a n8t0H1452 = true :=
    (n8t0_hint_cons (n8t0S1449 a h) (n8t0_hint_cons (n8t0S1444 a h) (n8t0_hint_cons (n8t0S1450 a h) (n8t0_hint_cons (n8t0S1447 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1343 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1452 n8t0H1452 n8t0Check1452 a hh2

def n8t0C1453 : Clause := [(115, false)]
def n8t0H1453 : List Clause := [n8t0C1451, n8t0C1351, n8t0C0724]
theorem n8t0Check1453 : check n8t0C1453 n8t0H1453 = true := by rfl
theorem n8t0S1453 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1453.eval a = true := by
  have hh : CNF.eval a n8t0H1453 = true :=
    (n8t0_hint_cons (n8t0S1451 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S0724 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1453 n8t0H1453 n8t0Check1453 a hh2

def n8t0C1454 : Clause := [(158, false)]
def n8t0H1454 : List Clause := [n8t0C1452, n8t0C1385, n8t0C0807]
theorem n8t0Check1454 : check n8t0C1454 n8t0H1454 = true := by rfl
theorem n8t0S1454 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1454.eval a = true := by
  have hh : CNF.eval a n8t0H1454 = true :=
    (n8t0_hint_cons (n8t0S1452 a h) (n8t0_hint_cons (n8t0S1385 a h) (n8t0_hint_cons (n8t0S0807 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1454 n8t0H1454 n8t0Check1454 a hh2

#print axioms n8t0S1454
end CampaignII.Berge.RUP
