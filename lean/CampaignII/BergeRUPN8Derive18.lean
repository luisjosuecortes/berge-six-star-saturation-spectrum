import CampaignII.BergeRUPN8Derive17

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0C1455 : Clause := [(125, false)]
def n8t0H1455 : List Clause := [n8t0C1453, n8t0C1382, n8t0C0743]
theorem n8t0Check1455 : check n8t0C1455 n8t0H1455 = true := by rfl
theorem n8t0S1455 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1455.eval a = true := by
  have hh : CNF.eval a n8t0H1455 = true :=
    (n8t0_hint_cons (n8t0S1453 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S0743 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1455 n8t0H1455 n8t0Check1455 a hh2

def n8t0C1456 : Clause := [(136, false)]
def n8t0H1456 : List Clause := [n8t0C1455, n8t0C1448, n8t0C0765]
theorem n8t0Check1456 : check n8t0C1456 n8t0H1456 = true := by rfl
theorem n8t0S1456 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1456.eval a = true := by
  have hh : CNF.eval a n8t0H1456 = true :=
    (n8t0_hint_cons (n8t0S1455 a h) (n8t0_hint_cons (n8t0S1448 a h) (n8t0_hint_cons (n8t0S0765 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1456 n8t0H1456 n8t0Check1456 a hh2

def n8t0C1457 : Clause := [(146, false)]
def n8t0H1457 : List Clause := [n8t0C1456, n8t0C1426, n8t0C0783]
theorem n8t0Check1457 : check n8t0C1457 n8t0H1457 = true := by rfl
theorem n8t0S1457 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1457.eval a = true := by
  have hh : CNF.eval a n8t0H1457 = true :=
    (n8t0_hint_cons (n8t0S1456 a h) (n8t0_hint_cons (n8t0S1426 a h) (n8t0_hint_cons (n8t0S0783 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1457 n8t0H1457 n8t0Check1457 a hh2

def n8t0C1458 : Clause := [(157, false)]
def n8t0H1458 : List Clause := [n8t0C1457, n8t0C1452, n8t0C0805]
theorem n8t0Check1458 : check n8t0C1458 n8t0H1458 = true := by rfl
theorem n8t0S1458 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1458.eval a = true := by
  have hh : CNF.eval a n8t0H1458 = true :=
    (n8t0_hint_cons (n8t0S1457 a h) (n8t0_hint_cons (n8t0S1452 a h) (n8t0_hint_cons (n8t0S0805 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1458 n8t0H1458 n8t0Check1458 a hh2

def n8t0C1459 : Clause := [(168, false)]
def n8t0H1459 : List Clause := [n8t0C1458, n8t0C1454, n8t0C0826]
theorem n8t0Check1459 : check n8t0C1459 n8t0H1459 = true := by rfl
theorem n8t0S1459 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1459.eval a = true := by
  have hh : CNF.eval a n8t0H1459 = true :=
    (n8t0_hint_cons (n8t0S1458 a h) (n8t0_hint_cons (n8t0S1454 a h) (n8t0_hint_cons (n8t0S0826 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1459 n8t0H1459 n8t0Check1459 a hh2

def n8t0C1460 : Clause := [(34, false)]
def n8t0H1460 : List Clause := [n8t0C1425, n8t0C1457, n8t0C1366, n8t0C1458, n8t0C1351, n8t0C1459, n8t0C1382, n8t0C1455, n8t0C1426, n8t0C1428, n8t0C1430, n8t0C1431, n8t0C1432, n8t0C1433, n8t0C1434, n8t0C1427, n8t0C1456, n8t0C1435, n8t0C1429, n8t0C0059, n8t0C0162, n8t0C0206, n8t0C1380, n8t0C0802, n8t0C0703, n8t0C0824, n8t0C0722, n8t0C0845, n8t0C0741, n8t0C0863, n8t0C0763, n8t0C0781, n8t0C0800, n8t0C0822, n8t0C1377, n8t0C0843, n8t0C1356, n8t0C0862, n8t0C1276, n8t0C0899]
theorem n8t0Check1460 : check n8t0C1460 n8t0H1460 = true := by rfl
theorem n8t0S1460 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1460.eval a = true := by
  have hh : CNF.eval a n8t0H1460 = true :=
    (n8t0_hint_cons (n8t0S1425 a h) (n8t0_hint_cons (n8t0S1457 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1458 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1459 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1455 a h) (n8t0_hint_cons (n8t0S1426 a h) (n8t0_hint_cons (n8t0S1428 a h) (n8t0_hint_cons (n8t0S1430 a h) (n8t0_hint_cons (n8t0S1431 a h) (n8t0_hint_cons (n8t0S1432 a h) (n8t0_hint_cons (n8t0S1433 a h) (n8t0_hint_cons (n8t0S1434 a h) (n8t0_hint_cons (n8t0S1427 a h) (n8t0_hint_cons (n8t0S1456 a h) (n8t0_hint_cons (n8t0S1435 a h) (n8t0_hint_cons (n8t0S1429 a h) (n8t0_hint_cons (n8t0S0059 a h) (n8t0_hint_cons (n8t0S0162 a h) (n8t0_hint_cons (n8t0S0206 a h) (n8t0_hint_cons (n8t0S1380 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0824 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0845 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0822 a h) (n8t0_hint_cons (n8t0S1377 a h) (n8t0_hint_cons (n8t0S0843 a h) (n8t0_hint_cons (n8t0S1356 a h) (n8t0_hint_cons (n8t0S0862 a h) (n8t0_hint_cons (n8t0S1276 a h) (n8t0_hint_cons (n8t0S0899 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1460 n8t0H1460 n8t0Check1460 a hh2

def n8t0C1461 : Clause := [(329, true)]
def n8t0H1461 : List Clause := [n8t0C1460, n8t0C1152, n8t0C1150]
theorem n8t0Check1461 : check n8t0C1461 n8t0H1461 = true := by rfl
theorem n8t0S1461 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1461.eval a = true := by
  have hh : CNF.eval a n8t0H1461 = true :=
    (n8t0_hint_cons (n8t0S1460 a h) (n8t0_hint_cons (n8t0S1152 a h) (n8t0_hint_cons (n8t0S1150 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1461 n8t0H1461 n8t0Check1461 a hh2

def n8t0C1462 : Clause := [(319, true)]
def n8t0H1462 : List Clause := [n8t0C1461, n8t0C1435, n8t0C1131]
theorem n8t0Check1462 : check n8t0C1462 n8t0H1462 = true := by rfl
theorem n8t0S1462 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1462.eval a = true := by
  have hh : CNF.eval a n8t0H1462 = true :=
    (n8t0_hint_cons (n8t0S1461 a h) (n8t0_hint_cons (n8t0S1435 a h) (n8t0_hint_cons (n8t0S1131 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1462 n8t0H1462 n8t0Check1462 a hh2

def n8t0C1463 : Clause := [(309, true)]
def n8t0H1463 : List Clause := [n8t0C1462, n8t0C1434, n8t0C1112]
theorem n8t0Check1463 : check n8t0C1463 n8t0H1463 = true := by rfl
theorem n8t0S1463 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1463.eval a = true := by
  have hh : CNF.eval a n8t0H1463 = true :=
    (n8t0_hint_cons (n8t0S1462 a h) (n8t0_hint_cons (n8t0S1434 a h) (n8t0_hint_cons (n8t0S1112 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1463 n8t0H1463 n8t0Check1463 a hh2

def n8t0C1464 : Clause := [(299, true)]
def n8t0H1464 : List Clause := [n8t0C1463, n8t0C1433, n8t0C1093]
theorem n8t0Check1464 : check n8t0C1464 n8t0H1464 = true := by rfl
theorem n8t0S1464 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1464.eval a = true := by
  have hh : CNF.eval a n8t0H1464 = true :=
    (n8t0_hint_cons (n8t0S1463 a h) (n8t0_hint_cons (n8t0S1433 a h) (n8t0_hint_cons (n8t0S1093 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1464 n8t0H1464 n8t0Check1464 a hh2

def n8t0C1465 : Clause := [(219, false)]
def n8t0H1465 : List Clause := [n8t0C1228, n8t0C1366, n8t0C1448, n8t0C1426, n8t0C0922, n8t0C0923, n8t0C1233]
theorem n8t0Check1465 : check n8t0C1465 n8t0H1465 = true := by rfl
theorem n8t0S1465 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1465.eval a = true := by
  have hh : CNF.eval a n8t0H1465 = true :=
    (n8t0_hint_cons (n8t0S1228 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1448 a h) (n8t0_hint_cons (n8t0S1426 a h) (n8t0_hint_cons (n8t0S0922 a h) (n8t0_hint_cons (n8t0S0923 a h) (n8t0_hint_cons (n8t0S1233 a h) (show CNF.eval a [] = true from rfl))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1465 n8t0H1465 n8t0Check1465 a hh2

def n8t0C1466 : Clause := [(228, true), (229, true), (28, true), (29, true)]
def n8t0H1466 : List Clause := [n8t0C1432, n8t0C1435, n8t0C1457, n8t0C1458, n8t0C1464, n8t0C1425, n8t0C1433, n8t0C1434, n8t0C1461, n8t0C1431, n8t0C1430, n8t0C1366, n8t0C1351, n8t0C1382, n8t0C1455, n8t0C1426, n8t0C1429, n8t0C1428, n8t0C1427, n8t0C0961, n8t0C1273, n8t0C0979, n8t0C0959, n8t0C0998, n8t0C1017, n8t0C1299, n8t0C1036, n8t0C0802, n8t0C1055, n8t0C0824, n8t0C1074, n8t0C0056, n8t0C0169, n8t0C0175, n8t0C1380, n8t0C0821, n8t0C0840, n8t0C1345, n8t0C0703, n8t0C0859, n8t0C0899, n8t0C0722, n8t0C0878, n8t0C0741, n8t0C0897, n8t0C0763, n8t0C0919, n8t0C0781, n8t0C0938, n8t0C0800, n8t0C0917, n8t0C0819, n8t0C0895, n8t0C0838, n8t0C0876, n8t0C0857]
theorem n8t0Check1466 : check n8t0C1466 n8t0H1466 = true := by rfl
theorem n8t0S1466 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1466.eval a = true := by
  have hh : CNF.eval a n8t0H1466 = true :=
    (n8t0_hint_cons (n8t0S1432 a h) (n8t0_hint_cons (n8t0S1435 a h) (n8t0_hint_cons (n8t0S1457 a h) (n8t0_hint_cons (n8t0S1458 a h) (n8t0_hint_cons (n8t0S1464 a h) (n8t0_hint_cons (n8t0S1425 a h) (n8t0_hint_cons (n8t0S1433 a h) (n8t0_hint_cons (n8t0S1434 a h) (n8t0_hint_cons (n8t0S1461 a h) (n8t0_hint_cons (n8t0S1431 a h) (n8t0_hint_cons (n8t0S1430 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1455 a h) (n8t0_hint_cons (n8t0S1426 a h) (n8t0_hint_cons (n8t0S1429 a h) (n8t0_hint_cons (n8t0S1428 a h) (n8t0_hint_cons (n8t0S1427 a h) (n8t0_hint_cons (n8t0S0961 a h) (n8t0_hint_cons (n8t0S1273 a h) (n8t0_hint_cons (n8t0S0979 a h) (n8t0_hint_cons (n8t0S0959 a h) (n8t0_hint_cons (n8t0S0998 a h) (n8t0_hint_cons (n8t0S1017 a h) (n8t0_hint_cons (n8t0S1299 a h) (n8t0_hint_cons (n8t0S1036 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S1055 a h) (n8t0_hint_cons (n8t0S0824 a h) (n8t0_hint_cons (n8t0S1074 a h) (n8t0_hint_cons (n8t0S0056 a h) (n8t0_hint_cons (n8t0S0169 a h) (n8t0_hint_cons (n8t0S0175 a h) (n8t0_hint_cons (n8t0S1380 a h) (n8t0_hint_cons (n8t0S0821 a h) (n8t0_hint_cons (n8t0S0840 a h) (n8t0_hint_cons (n8t0S1345 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0897 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0919 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0938 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0917 a h) (n8t0_hint_cons (n8t0S0819 a h) (n8t0_hint_cons (n8t0S0895 a h) (n8t0_hint_cons (n8t0S0838 a h) (n8t0_hint_cons (n8t0S0876 a h) (n8t0_hint_cons (n8t0S0857 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1466 n8t0H1466 n8t0Check1466 a hh2

def n8t0C1467 : Clause := [(228, false), (218, true)]
def n8t0H1467 : List Clause := [n8t0C1429, n8t0C1428, n8t0C1427, n8t0C1426, n8t0C1455, n8t0C1382, n8t0C1351, n8t0C1458, n8t0C1366, n8t0C1457, n8t0C1425, n8t0C0939, n8t0C0940, n8t0C0051, n8t0C0154, n8t0C1380, n8t0C0802, n8t0C0703, n8t0C0824, n8t0C0722, n8t0C0741, n8t0C0763, n8t0C0781, n8t0C0800, n8t0C0822, n8t0C1377, n8t0C0843, n8t0C0862, n8t0C1276, n8t0C0859, n8t0C0899, n8t0C0878, n8t0C0919, n8t0C0897]
theorem n8t0Check1467 : check n8t0C1467 n8t0H1467 = true := by rfl
theorem n8t0S1467 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1467.eval a = true := by
  have hh : CNF.eval a n8t0H1467 = true :=
    (n8t0_hint_cons (n8t0S1429 a h) (n8t0_hint_cons (n8t0S1428 a h) (n8t0_hint_cons (n8t0S1427 a h) (n8t0_hint_cons (n8t0S1426 a h) (n8t0_hint_cons (n8t0S1455 a h) (n8t0_hint_cons (n8t0S1382 a h) (n8t0_hint_cons (n8t0S1351 a h) (n8t0_hint_cons (n8t0S1458 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S1457 a h) (n8t0_hint_cons (n8t0S1425 a h) (n8t0_hint_cons (n8t0S0939 a h) (n8t0_hint_cons (n8t0S0940 a h) (n8t0_hint_cons (n8t0S0051 a h) (n8t0_hint_cons (n8t0S0154 a h) (n8t0_hint_cons (n8t0S1380 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0703 a h) (n8t0_hint_cons (n8t0S0824 a h) (n8t0_hint_cons (n8t0S0722 a h) (n8t0_hint_cons (n8t0S0741 a h) (n8t0_hint_cons (n8t0S0763 a h) (n8t0_hint_cons (n8t0S0781 a h) (n8t0_hint_cons (n8t0S0800 a h) (n8t0_hint_cons (n8t0S0822 a h) (n8t0_hint_cons (n8t0S1377 a h) (n8t0_hint_cons (n8t0S0843 a h) (n8t0_hint_cons (n8t0S0862 a h) (n8t0_hint_cons (n8t0S1276 a h) (n8t0_hint_cons (n8t0S0859 a h) (n8t0_hint_cons (n8t0S0899 a h) (n8t0_hint_cons (n8t0S0878 a h) (n8t0_hint_cons (n8t0S0919 a h) (n8t0_hint_cons (n8t0S0897 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1467 n8t0H1467 n8t0Check1467 a hh2

def n8t0C1469 : Clause := [(207, true), (218, false)]
def n8t0H1469 : List Clause := [n8t0C1459, n8t0C1427, n8t0C1429, n8t0C1428, n8t0C1426, n8t0C1448, n8t0C1366, n8t0C0921, n8t0C1233, n8t0C0901, n8t0C0918, n8t0C0882, n8t0C1308, n8t0C0863, n8t0C0844]
theorem n8t0Check1469 : check n8t0C1469 n8t0H1469 = true := by rfl
theorem n8t0S1469 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1469.eval a = true := by
  have hh : CNF.eval a n8t0H1469 = true :=
    (n8t0_hint_cons (n8t0S1459 a h) (n8t0_hint_cons (n8t0S1427 a h) (n8t0_hint_cons (n8t0S1429 a h) (n8t0_hint_cons (n8t0S1428 a h) (n8t0_hint_cons (n8t0S1426 a h) (n8t0_hint_cons (n8t0S1448 a h) (n8t0_hint_cons (n8t0S1366 a h) (n8t0_hint_cons (n8t0S0921 a h) (n8t0_hint_cons (n8t0S1233 a h) (n8t0_hint_cons (n8t0S0901 a h) (n8t0_hint_cons (n8t0S0918 a h) (n8t0_hint_cons (n8t0S0882 a h) (n8t0_hint_cons (n8t0S1308 a h) (n8t0_hint_cons (n8t0S0863 a h) (n8t0_hint_cons (n8t0S0844 a h) (show CNF.eval a [] = true from rfl))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1469 n8t0H1469 n8t0Check1469 a hh2

def n8t0C1470 : Clause := [(167, false)]
def n8t0H1470 : List Clause := [n8t0C1458, n8t0C1457, n8t0C0824, n8t0C0823, n8t0C0802, n8t0C0151]
theorem n8t0Check1470 : check n8t0C1470 n8t0H1470 = true := by rfl
theorem n8t0S1470 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1470.eval a = true := by
  have hh : CNF.eval a n8t0H1470 = true :=
    (n8t0_hint_cons (n8t0S1458 a h) (n8t0_hint_cons (n8t0S1457 a h) (n8t0_hint_cons (n8t0S0824 a h) (n8t0_hint_cons (n8t0S0823 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0151 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1470 n8t0H1470 n8t0Check1470 a hh2

def n8t0C1471 : Clause := [(178, false)]
def n8t0H1471 : List Clause := [n8t0C1470, n8t0C1459, n8t0C0845]
theorem n8t0Check1471 : check n8t0C1471 n8t0H1471 = true := by rfl
theorem n8t0S1471 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1471.eval a = true := by
  have hh : CNF.eval a n8t0H1471 = true :=
    (n8t0_hint_cons (n8t0S1470 a h) (n8t0_hint_cons (n8t0S1459 a h) (n8t0_hint_cons (n8t0S0845 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1471 n8t0H1471 n8t0Check1471 a hh2

def n8t0C1472 : Clause := [(188, false)]
def n8t0H1472 : List Clause := [n8t0C1471, n8t0C1427, n8t0C0863]
theorem n8t0Check1472 : check n8t0C1472 n8t0H1472 = true := by rfl
theorem n8t0S1472 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1472.eval a = true := by
  have hh : CNF.eval a n8t0H1472 = true :=
    (n8t0_hint_cons (n8t0S1471 a h) (n8t0_hint_cons (n8t0S1427 a h) (n8t0_hint_cons (n8t0S0863 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1472 n8t0H1472 n8t0Check1472 a hh2

def n8t0C1474 : Clause := [(177, false)]
def n8t0H1474 : List Clause := [n8t0C1470, n8t0C1457, n8t0C0842, n8t0C0843, n8t0C0152, n8t0C0163, n8t0C0802, n8t0C0821]
theorem n8t0Check1474 : check n8t0C1474 n8t0H1474 = true := by rfl
theorem n8t0S1474 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1474.eval a = true := by
  have hh : CNF.eval a n8t0H1474 = true :=
    (n8t0_hint_cons (n8t0S1470 a h) (n8t0_hint_cons (n8t0S1457 a h) (n8t0_hint_cons (n8t0S0842 a h) (n8t0_hint_cons (n8t0S0843 a h) (n8t0_hint_cons (n8t0S0152 a h) (n8t0_hint_cons (n8t0S0163 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S0821 a h) (show CNF.eval a [] = true from rfl)))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1474 n8t0H1474 n8t0Check1474 a hh2

def n8t0C1476 : Clause := [(187, false)]
def n8t0H1476 : List Clause := [n8t0C1474, n8t0C1427, n8t0C0861]
theorem n8t0Check1476 : check n8t0C1476 n8t0H1476 = true := by rfl
theorem n8t0S1476 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1476.eval a = true := by
  have hh : CNF.eval a n8t0H1476 = true :=
    (n8t0_hint_cons (n8t0S1474 a h) (n8t0_hint_cons (n8t0S1427 a h) (n8t0_hint_cons (n8t0S0861 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1476 n8t0H1476 n8t0Check1476 a hh2

def n8t0C1477 : Clause := [(197, false)]
def n8t0H1477 : List Clause := [n8t0C1476, n8t0C1428, n8t0C0880]
theorem n8t0Check1477 : check n8t0C1477 n8t0H1477 = true := by rfl
theorem n8t0S1477 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1477.eval a = true := by
  have hh : CNF.eval a n8t0H1477 = true :=
    (n8t0_hint_cons (n8t0S1476 a h) (n8t0_hint_cons (n8t0S1428 a h) (n8t0_hint_cons (n8t0S0880 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1477 n8t0H1477 n8t0Check1477 a hh2

def n8t0C1478 : Clause := [(207, false)]
def n8t0H1478 : List Clause := [n8t0C1477, n8t0C1429, n8t0C0899]
theorem n8t0Check1478 : check n8t0C1478 n8t0H1478 = true := by rfl
theorem n8t0S1478 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1478.eval a = true := by
  have hh : CNF.eval a n8t0H1478 = true :=
    (n8t0_hint_cons (n8t0S1477 a h) (n8t0_hint_cons (n8t0S1429 a h) (n8t0_hint_cons (n8t0S0899 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1478 n8t0H1478 n8t0Check1478 a hh2

def n8t0C1479 : Clause := [(218, false)]
def n8t0H1479 : List Clause := [n8t0C1478, n8t0C1469]
theorem n8t0Check1479 : check n8t0C1479 n8t0H1479 = true := by rfl
theorem n8t0S1479 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1479.eval a = true := by
  have hh : CNF.eval a n8t0H1479 = true :=
    (n8t0_hint_cons (n8t0S1478 a h) (n8t0_hint_cons (n8t0S1469 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1479 n8t0H1479 n8t0Check1479 a hh2

def n8t0C1480 : Clause := [(229, false)]
def n8t0H1480 : List Clause := [n8t0C1479, n8t0C1465, n8t0C0942]
theorem n8t0Check1480 : check n8t0C1480 n8t0H1480 = true := by rfl
theorem n8t0S1480 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1480.eval a = true := by
  have hh : CNF.eval a n8t0H1480 = true :=
    (n8t0_hint_cons (n8t0S1479 a h) (n8t0_hint_cons (n8t0S1465 a h) (n8t0_hint_cons (n8t0S0942 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1480 n8t0H1480 n8t0Check1480 a hh2

def n8t0C1481 : Clause := [(228, false)]
def n8t0H1481 : List Clause := [n8t0C1479, n8t0C1467]
theorem n8t0Check1481 : check n8t0C1481 n8t0H1481 = true := by rfl
theorem n8t0S1481 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1481.eval a = true := by
  have hh : CNF.eval a n8t0H1481 = true :=
    (n8t0_hint_cons (n8t0S1479 a h) (n8t0_hint_cons (n8t0S1467 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1481 n8t0H1481 n8t0Check1481 a hh2

def n8t0C1485 : Clause := [(28, false)]
def n8t0H1485 : List Clause := [n8t0C1457, n8t0C1428, n8t0C1429, n8t0C1472, n8t0C1430, n8t0C1431, n8t0C1432, n8t0C1433, n8t0C1434, n8t0C1427, n8t0C1456, n8t0C1478, n8t0C1435, n8t0C0157, n8t0C0167, n8t0C0202, n8t0C0802, n8t0C1356, n8t0C0821]
theorem n8t0Check1485 : check n8t0C1485 n8t0H1485 = true := by rfl
theorem n8t0S1485 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1485.eval a = true := by
  have hh : CNF.eval a n8t0H1485 = true :=
    (n8t0_hint_cons (n8t0S1457 a h) (n8t0_hint_cons (n8t0S1428 a h) (n8t0_hint_cons (n8t0S1429 a h) (n8t0_hint_cons (n8t0S1472 a h) (n8t0_hint_cons (n8t0S1430 a h) (n8t0_hint_cons (n8t0S1431 a h) (n8t0_hint_cons (n8t0S1432 a h) (n8t0_hint_cons (n8t0S1433 a h) (n8t0_hint_cons (n8t0S1434 a h) (n8t0_hint_cons (n8t0S1427 a h) (n8t0_hint_cons (n8t0S1456 a h) (n8t0_hint_cons (n8t0S1478 a h) (n8t0_hint_cons (n8t0S1435 a h) (n8t0_hint_cons (n8t0S0157 a h) (n8t0_hint_cons (n8t0S0167 a h) (n8t0_hint_cons (n8t0S0202 a h) (n8t0_hint_cons (n8t0S0802 a h) (n8t0_hint_cons (n8t0S1356 a h) (n8t0_hint_cons (n8t0S0821 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1485 n8t0H1485 n8t0Check1485 a hh2

def n8t0C1486 : Clause := [(29, true)]
def n8t0H1486 : List Clause := [n8t0C1481, n8t0C1485, n8t0C1480, n8t0C1466]
theorem n8t0Check1486 : check n8t0C1486 n8t0H1486 = true := by rfl
theorem n8t0S1486 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1486.eval a = true := by
  have hh : CNF.eval a n8t0H1486 = true :=
    (n8t0_hint_cons (n8t0S1481 a h) (n8t0_hint_cons (n8t0S1485 a h) (n8t0_hint_cons (n8t0S1480 a h) (n8t0_hint_cons (n8t0S1466 a h) (show CNF.eval a [] = true from rfl)))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1486 n8t0H1486 n8t0Check1486 a hh2

def n8t0C1491 : Clause := [(16, false)]
def n8t0H1491 : List Clause := [n8t0C1486, n8t0C0158]
theorem n8t0Check1491 : check n8t0C1491 n8t0H1491 = true := by rfl
theorem n8t0S1491 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1491.eval a = true := by
  have hh : CNF.eval a n8t0H1491 = true :=
    (n8t0_hint_cons (n8t0S1486 a h) (n8t0_hint_cons (n8t0S0158 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1491 n8t0H1491 n8t0Check1491 a hh2

def n8t0C1492 : Clause := [(17, false)]
def n8t0H1492 : List Clause := [n8t0C1486, n8t0C0168]
theorem n8t0Check1492 : check n8t0C1492 n8t0H1492 = true := by rfl
theorem n8t0S1492 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1492.eval a = true := by
  have hh : CNF.eval a n8t0H1492 = true :=
    (n8t0_hint_cons (n8t0S1486 a h) (n8t0_hint_cons (n8t0S0168 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1492 n8t0H1492 n8t0Check1492 a hh2

def n8t0C1494 : Clause := [(22, false)]
def n8t0H1494 : List Clause := [n8t0C1486, n8t0C0203]
theorem n8t0Check1494 : check n8t0C1494 n8t0H1494 = true := by rfl
theorem n8t0S1494 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1494.eval a = true := by
  have hh : CNF.eval a n8t0H1494 = true :=
    (n8t0_hint_cons (n8t0S1486 a h) (n8t0_hint_cons (n8t0S0203 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1494 n8t0H1494 n8t0Check1494 a hh2

def n8t0C1502 : Clause := [(156, false)]
def n8t0H1502 : List Clause := [n8t0C1491, n8t0C1457, n8t0C0802]
theorem n8t0Check1502 : check n8t0C1502 n8t0H1502 = true := by rfl
theorem n8t0S1502 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1502.eval a = true := by
  have hh : CNF.eval a n8t0H1502 = true :=
    (n8t0_hint_cons (n8t0S1491 a h) (n8t0_hint_cons (n8t0S1457 a h) (n8t0_hint_cons (n8t0S0802 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1502 n8t0H1502 n8t0Check1502 a hh2

def n8t0C1504 : Clause := [(166, true)]
def n8t0H1504 : List Clause := [n8t0C1494, n8t0C1435, n8t0C1478, n8t0C1456, n8t0C1427, n8t0C1434, n8t0C1433, n8t0C1432, n8t0C1431, n8t0C1430, n8t0C1472, n8t0C1429, n8t0C1428, n8t0C1356]
theorem n8t0Check1504 : check n8t0C1504 n8t0H1504 = true := by rfl
theorem n8t0S1504 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1504.eval a = true := by
  have hh : CNF.eval a n8t0H1504 = true :=
    (n8t0_hint_cons (n8t0S1494 a h) (n8t0_hint_cons (n8t0S1435 a h) (n8t0_hint_cons (n8t0S1478 a h) (n8t0_hint_cons (n8t0S1456 a h) (n8t0_hint_cons (n8t0S1427 a h) (n8t0_hint_cons (n8t0S1434 a h) (n8t0_hint_cons (n8t0S1433 a h) (n8t0_hint_cons (n8t0S1432 a h) (n8t0_hint_cons (n8t0S1431 a h) (n8t0_hint_cons (n8t0S1430 a h) (n8t0_hint_cons (n8t0S1472 a h) (n8t0_hint_cons (n8t0S1429 a h) (n8t0_hint_cons (n8t0S1428 a h) (n8t0_hint_cons (n8t0S1356 a h) (show CNF.eval a [] = true from rfl)))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1504 n8t0H1504 n8t0Check1504 a hh2

abbrev n8t0C1511 : Clause := example1511Target
def n8t0H1511 : List Clause := [n8t0C1502, n8t0C1504, n8t0C1492, n8t0C0821]
theorem n8t0S1511 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1511.eval a = true := by
  have hh : CNF.eval a n8t0H1511 = true :=
    (n8t0_hint_cons (n8t0S1502 a h) (n8t0_hint_cons (n8t0S1504 a h) (n8t0_hint_cons (n8t0S1492 a h) (n8t0_hint_cons (n8t0S0821 a h) (show CNF.eval a [] = true from rfl)))))
  have hh2 := n8t0_hint_all hh
  exact example1511_sound a hh2

#print axioms n8t0S1511
end CampaignII.Berge.RUP
