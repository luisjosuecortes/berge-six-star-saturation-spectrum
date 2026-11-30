import CampaignII.BergeRUPN8Derive14

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0C1394 : Clause := [(40, false), (6, false), (10, true)]
def n8t0H1394 : List Clause := [n8t0C1152, n8t0C1228, n8t0C1259, n8t0C1374, n8t0C1254, n8t0C1258, n8t0C1382, n8t0C1366, n8t0C1351, n8t0C1220, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C1197, n8t0C1195, n8t0C0786, n8t0C0048, n8t0C0050, n8t0C0051, n8t0C0052, n8t0C0053, n8t0C0054, n8t0C0055, n8t0C0056, n8t0C0057, n8t0C0058, n8t0C0922, n8t0C0941, n8t0C0059, n8t0C1150, n8t0C0584, n8t0C0585, n8t0C0431, n8t0C0579, n8t0C0012, n8t0C0013, n8t0C0018, n8t0C0333, n8t0C1131, n8t0C0960, n8t0C1112, n8t0C1093, n8t0C1074, n8t0C1273, n8t0C1055, n8t0C0958, n8t0C1036, n8t0C0939, n8t0C1017, n8t0C0920, n8t0C0998, n8t0C0901, n8t0C0979, n8t0C0882, n8t0C0863, n8t0C0864, n8t0C1268, n8t0C0804, n8t0C0805, n8t0C0576, n8t0C0784, n8t0C0667, n8t0C0762, n8t0C0686, n8t0C0743, n8t0C0705, n8t0C0724]
theorem n8t0Check1394 : check n8t0C1394 n8t0H1394 = true := by rfl
theorem n8t0S1394 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1394.eval a = true := by
  have hh : CNF.eval a n8t0H1394 = true :=
    (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S1195 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S0048 a h) (n8t0_hint_cons (n8t0S0050 a h) (n8t0_hint_cons (n8t0S0051 a h) (n8t0_hint_cons (n8t0S0052 a h) (n8t0_hint_cons (n8t0S0053 a h) (n8t0_hint_cons (n8t0S0054 a h) (n8t0_hint_cons (n8t0S0055 a h) (n8t0_hint_cons (n8t0S0056 a h) (n8t0_hint_cons (n8t0S0057 a h) (n8t0_hint_cons (n8t0S0058 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S0059 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0585 a h) (n8t0_hint_cons (n8t0S0431 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0012 a h) (n8t0_hint_cons (n8t0S0013 a h) (n8t0_hint_cons (n8t0S0018 a h) (n8t0_hint_cons (n8t0S0333 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S0960 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S1273 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S0958 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S1268 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0805 a h) (n8t0_hint_cons (n8t0S0576 a h) (n8t0_hint_cons (n8t0S0784 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0762 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1394 n8t0H1394 n8t0Check1394 a hh2

def n8t0C1395 : Clause := [(2, false), (83, false), (10, true)]
def n8t0H1395 : List Clause := [n8t0C1152, n8t0C1228, n8t0C1259, n8t0C1210, n8t0C1206, n8t0C1258, n8t0C1254, n8t0C1374, n8t0C1351, n8t0C1382, n8t0C1366, n8t0C1220, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C1197, n8t0C1195, n8t0C0786, n8t0C1393, n8t0C0048, n8t0C0050, n8t0C0051, n8t0C0052, n8t0C0053, n8t0C0054, n8t0C0055, n8t0C0056, n8t0C0057, n8t0C0058, n8t0C0922, n8t0C0941, n8t0C0059, n8t0C1150, n8t0C1394, n8t0C0397, n8t0C0431, n8t0C0413, n8t0C0589, n8t0C0596, n8t0C0608, n8t0C0621, n8t0C1364, n8t0C0648, n8t0C0668, n8t0C1387, n8t0C0686, n8t0C0646, n8t0C0705, n8t0C0631, n8t0C0724, n8t0C0619, n8t0C0743, n8t0C0605, n8t0C0762, n8t0C0034, n8t0C0035, n8t0C0043, n8t0C0784, n8t0C1131, n8t0C0805, n8t0C1112, n8t0C1268, n8t0C1093, n8t0C0864, n8t0C1074, n8t0C0882, n8t0C1055, n8t0C0901, n8t0C1036, n8t0C0920, n8t0C1017, n8t0C0939, n8t0C1390, n8t0C0998, n8t0C0961, n8t0C1334, n8t0C0980, n8t0C0455, n8t0C0958]
theorem n8t0Check1395 : check n8t0C1395 n8t0H1395 = true := by rfl
theorem n8t0S1395 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1395.eval a = true := by
  have hh : CNF.eval a n8t0H1395 = true :=
    (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S1195 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S1393 a h) (n8t0_hint_cons (n8t0S0048 a h) (n8t0_hint_cons (n8t0S0050 a h) (n8t0_hint_cons (n8t0S0051 a h) (n8t0_hint_cons (n8t0S0052 a h) (n8t0_hint_cons (n8t0S0053 a h) (n8t0_hint_cons (n8t0S0054 a h) (n8t0_hint_cons (n8t0S0055 a h) (n8t0_hint_cons (n8t0S0056 a h) (n8t0_hint_cons (n8t0S0057 a h) (n8t0_hint_cons (n8t0S0058 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S0059 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1394 a h) (n8t0_hint_cons (n8t0S0397 a h) (n8t0_hint_cons (n8t0S0431 a h) (n8t0_hint_cons (n8t0S0413 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0608 a h) (n8t0_hint_cons (n8t0S0621 a h) (n8t0_hint_cons (n8t0S1364 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S1387 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0619 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0605 a h) (n8t0_hint_cons (n8t0S0762 a h) (n8t0_hint_cons (n8t0S0034 a h) (n8t0_hint_cons (n8t0S0035 a h) (n8t0_hint_cons (n8t0S0043 a h) (n8t0_hint_cons (n8t0S0784 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S0805 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1268 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S1390 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S1334 a h) (n8t0_hint_cons (n8t0S0980 a h) (n8t0_hint_cons (n8t0S0455 a h) (n8t0_hint_cons (n8t0S0958 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1395 n8t0H1395 n8t0Check1395 a hh2

def n8t0C1396 : Clause := [(146, true), (187, false), (227, false), (24, false), (299, false), (239, true), (29, true), (28, true), (27, true), (26, true), (18, true), (17, true), (10, true)]
def n8t0H1396 : List Clause := [n8t0C1259, n8t0C1254, n8t0C1374, n8t0C1366, n8t0C1382, n8t0C1351, n8t0C1220, n8t0C1195, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C1197, n8t0C0786, n8t0C0805, n8t0C1268, n8t0C0864, n8t0C1274, n8t0C0862, n8t0C1275, n8t0C0840, n8t0C0802, n8t0C0821]
theorem n8t0Check1396 : check n8t0C1396 n8t0H1396 = true := by rfl
theorem n8t0S1396 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1396.eval a = true := by
  have hh : CNF.eval a n8t0H1396 = true :=
    (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S1195 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S0805 a h) (n8t0_hint_cons (n8t0S1268 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S1274 a h) (n8t0_hint_cons (n8t0S0862 a h) (n8t0_hint_cons (n8t0S1275 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0821 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1396 n8t0H1396 n8t0Check1396 a hh2

def n8t0C1397 : Clause := [(299, false), (228, true), (83, false), (10, true)]
def n8t0H1397 : List Clause := [n8t0C1228, n8t0C1259, n8t0C1382, n8t0C1351, n8t0C1366, n8t0C1210, n8t0C1206, n8t0C1374, n8t0C1254, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C1197, n8t0C1393, n8t0C0048, n8t0C0049, n8t0C0052, n8t0C0053, n8t0C0054, n8t0C0055, n8t0C0056, n8t0C1394, n8t0C1395, n8t0C0050, n8t0C0922, n8t0C0051, n8t0C0941, n8t0C0961, n8t0C1074, n8t0C1273, n8t0C1055, n8t0C0958, n8t0C0959, n8t0C1036, n8t0C1017, n8t0C0998, n8t0C0979, n8t0C0189, n8t0C1283, n8t0C0880, n8t0C1396, n8t0C0783, n8t0C0491, n8t0C0384, n8t0C0528, n8t0C0589, n8t0C0579, n8t0C0596, n8t0C0582, n8t0C0608, n8t0C0587, n8t0C0621, n8t0C0594, n8t0C1364, n8t0C0606, n8t0C0648, n8t0C0619, n8t0C1387, n8t0C0631, n8t0C0646]
theorem n8t0Check1397 : check n8t0C1397 n8t0H1397 = true := by rfl
theorem n8t0S1397 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1397.eval a = true := by
  have hh : CNF.eval a n8t0H1397 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S1393 a h) (n8t0_hint_cons (n8t0S0048 a h) (n8t0_hint_cons (n8t0S0049 a h) (n8t0_hint_cons (n8t0S0052 a h) (n8t0_hint_cons (n8t0S0053 a h) (n8t0_hint_cons (n8t0S0054 a h) (n8t0_hint_cons (n8t0S0055 a h) (n8t0_hint_cons (n8t0S0056 a h) (n8t0_hint_cons (n8t0S1394 a h) (n8t0_hint_cons (n8t0S1395 a h) (n8t0_hint_cons (n8t0S0050 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0051 a h) (n8t0_hint_cons (n8t0S0941 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S1273 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S0958 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S0189 a h) (n8t0_hint_cons (n8t0S1283 a h) (n8t0_hint_cons (n8t0S0880 a h) (n8t0_hint_cons (n8t0S1396 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S0491 a h) (n8t0_hint_cons (n8t0S0384 a h) (n8t0_hint_cons (n8t0S0528 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S0608 a h) (n8t0_hint_cons (n8t0S0587 a h) (n8t0_hint_cons (n8t0S0621 a h) (n8t0_hint_cons (n8t0S0594 a h) (n8t0_hint_cons (n8t0S1364 a h) (n8t0_hint_cons (n8t0S0606 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0619 a h) (n8t0_hint_cons (n8t0S1387 a h) (n8t0_hint_cons (n8t0S0631 a h) (n8t0_hint_cons (n8t0S0646 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1397 n8t0H1397 n8t0Check1397 a hh2

def n8t0C1398 : Clause := [(33, false), (22, true), (10, true)]
def n8t0H1398 : List Clause := [n8t0C1351, n8t0C1382, n8t0C1366, n8t0C0150, n8t0C0186, n8t0C1334]
theorem n8t0Check1398 : check n8t0C1398 n8t0H1398 = true := by rfl
theorem n8t0S1398 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1398.eval a = true := by
  have hh : CNF.eval a n8t0H1398 = true :=
    (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S0150 a h) (n8t0_hint_cons (n8t0S0186 a h) (n8t0_hint_cons (n8t0S1334 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1398 n8t0H1398 n8t0Check1398 a hh2

def n8t0C1399 : Clause := [(15, true), (208, false), (22, true), (17, true), (10, true)]
def n8t0H1399 : List Clause := [n8t0C1259, n8t0C1374, n8t0C1254, n8t0C1366, n8t0C1351, n8t0C1382, n8t0C1220, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C1197, n8t0C1195, n8t0C0786, n8t0C0783, n8t0C1334, n8t0C0805, n8t0C0176, n8t0C0177, n8t0C1268, n8t0C0901, n8t0C0864, n8t0C0882]
theorem n8t0Check1399 : check n8t0C1399 n8t0H1399 = true := by rfl
theorem n8t0S1399 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1399.eval a = true := by
  have hh : CNF.eval a n8t0H1399 = true :=
    (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S1195 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S0783 a h) (n8t0_hint_cons (n8t0S1334 a h) (n8t0_hint_cons (n8t0S0805 a h) (n8t0_hint_cons (n8t0S0176 a h) (n8t0_hint_cons (n8t0S0177 a h) (n8t0_hint_cons (n8t0S1268 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S0882 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1399 n8t0H1399 n8t0Check1399 a hh2

def n8t0C1401 : Clause := [(75, true), (83, false), (10, true)]
def n8t0H1401 : List Clause := [n8t0C1152, n8t0C1259, n8t0C1374, n8t0C1258, n8t0C1254, n8t0C1382, n8t0C1351, n8t0C1366, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C1197, n8t0C1195, n8t0C0786, n8t0C1393, n8t0C0048, n8t0C1220, n8t0C0050, n8t0C0051, n8t0C0057, n8t0C0058, n8t0C0059, n8t0C1150, n8t0C1398, n8t0C1131, n8t0C1112, n8t0C1093, n8t0C1397, n8t0C0939, n8t0C0920, n8t0C1399, n8t0C0141, n8t0C0142, n8t0C0901, n8t0C0882, n8t0C0864, n8t0C1268, n8t0C0805, n8t0C0784, n8t0C0668, n8t0C1387, n8t0C0686, n8t0C0646, n8t0C0705, n8t0C0724, n8t0C0743, n8t0C0763, n8t0C1263, n8t0C0741, n8t0C0665, n8t0C0722, n8t0C0684, n8t0C0703]
theorem n8t0Check1401 : check n8t0C1401 n8t0H1401 = true := by rfl
theorem n8t0S1401 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1401.eval a = true := by
  have hh : CNF.eval a n8t0H1401 = true :=
    (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1258 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S1195 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S1393 a h) (n8t0_hint_cons (n8t0S0048 a h) (n8t0_hint_cons (n8t0S1220 a h) (n8t0_hint_cons (n8t0S0050 a h) (n8t0_hint_cons (n8t0S0051 a h) (n8t0_hint_cons (n8t0S0057 a h) (n8t0_hint_cons (n8t0S0058 a h) (n8t0_hint_cons (n8t0S0059 a h) (n8t0_hint_cons (n8t0S1150 a h) (n8t0_hint_cons (n8t0S1398 a h) (n8t0_hint_cons (n8t0S1131 a h) (n8t0_hint_cons (n8t0S1112 a h) (n8t0_hint_cons (n8t0S1093 a h) (n8t0_hint_cons (n8t0S1397 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S0920 a h) (n8t0_hint_cons (n8t0S1399 a h) (n8t0_hint_cons (n8t0S0141 a h) (n8t0_hint_cons (n8t0S0142 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S0864 a h) (n8t0_hint_cons (n8t0S1268 a h) (n8t0_hint_cons (n8t0S0805 a h) (n8t0_hint_cons (n8t0S0784 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S1387 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S0646 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S1263 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0684 a h) (n8t0_hint_cons (n8t0S0703 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1401 n8t0H1401 n8t0Check1401 a hh2

def n8t0C1402 : Clause := [(83, false), (10, true)]
def n8t0H1402 : List Clause := [n8t0C1210, n8t0C1206, n8t0C1254, n8t0C1393, n8t0C1394, n8t0C1401, n8t0C0648, n8t0C1364, n8t0C0621, n8t0C0607, n8t0C0608, n8t0C1389, n8t0C1392]
theorem n8t0Check1402 : check n8t0C1402 n8t0H1402 = true := by rfl
theorem n8t0S1402 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1402.eval a = true := by
  have hh : CNF.eval a n8t0H1402 = true :=
    (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1393 a h) (n8t0_hint_cons (n8t0S1394 a h) (n8t0_hint_cons (n8t0S1401 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S1364 a h) (n8t0_hint_cons (n8t0S0621 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0608 a h) (n8t0_hint_cons (n8t0S1389 a h) (n8t0_hint_cons (n8t0S1392 a h) (show CNF.eval a [] = true from rfl))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1402 n8t0H1402 n8t0Check1402 a hh2

def n8t0C1403 : Clause := [(67, false), (10, true)]
def n8t0H1403 : List Clause := [n8t0C1206, n8t0C1210, n8t0C1364, n8t0C1335, n8t0C0621, n8t0C1394, n8t0C0607, n8t0C0608, n8t0C1389, n8t0C1392]
theorem n8t0Check1403 : check n8t0C1403 n8t0H1403 = true := by rfl
theorem n8t0S1403 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1403.eval a = true := by
  have hh : CNF.eval a n8t0H1403 = true :=
    (n8t0_hint_cons (n8t0S1206 a h) (n8t0_hint_cons (n8t0S1210 a h) (n8t0_hint_cons (n8t0S1364 a h) (n8t0_hint_cons (n8t0S1335 a h) (n8t0_hint_cons (n8t0S0621 a h) (n8t0_hint_cons (n8t0S1394 a h) (n8t0_hint_cons (n8t0S0607 a h) (n8t0_hint_cons (n8t0S0608 a h) (n8t0_hint_cons (n8t0S1389 a h) (n8t0_hint_cons (n8t0S1392 a h) (show CNF.eval a [] = true from rfl)))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1403 n8t0H1403 n8t0Check1403 a hh2

def n8t0C1412 : Clause := [(146, true), (177, false), (10, true)]
def n8t0H1412 : List Clause := [n8t0C1259, n8t0C1254, n8t0C1374, n8t0C1366, n8t0C1351, n8t0C1382, n8t0C1195, n8t0C0688, n8t0C0707, n8t0C0726, n8t0C0745, n8t0C1197, n8t0C0786, n8t0C0805, n8t0C1269]
theorem n8t0Check1412 : check n8t0C1412 n8t0H1412 = true := by rfl
theorem n8t0S1412 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1412.eval a = true := by
  have hh : CNF.eval a n8t0H1412 = true :=
    (n8t0_hint_cons (n8t0S1259 a h) (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S1374 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1195 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S0805 a h) (n8t0_hint_cons (n8t0S1269 a h) (show CNF.eval a [] = true from rfl))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1412 n8t0H1412 n8t0Check1412 a hh2

def n8t0C1413 : Clause := [(84, false), (125, true), (75, true)]
def n8t0H1413 : List Clause := [n8t0C1254, n8t0C0665, n8t0C0666, n8t0C1263, n8t0C0646]
theorem n8t0Check1413 : check n8t0C1413 n8t0H1413 = true := by rfl
theorem n8t0S1413 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1413.eval a = true := by
  have hh : CNF.eval a n8t0H1413 = true :=
    (n8t0_hint_cons (n8t0S1254 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0666 a h) (n8t0_hint_cons (n8t0S1263 a h) (n8t0_hint_cons (n8t0S0646 a h) (show CNF.eval a [] = true from rfl))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1413 n8t0H1413 n8t0Check1413 a hh2

#print axioms n8t0S1413
end CampaignII.Berge.RUP
