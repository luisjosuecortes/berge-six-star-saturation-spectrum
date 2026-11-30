import CampaignII.BergeRUPN8InputProofs03

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

abbrev n8t0C1153 : Clause := example1153Target
def n8t0H1153 : List Clause := [n8t0C0656, n8t0C0657, n8t0C0060, n8t0C0639]
theorem n8t0S1153 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1153.eval a = true := by
  have hh : CNF.eval a n8t0H1153 = true :=
    (n8t0_hint_cons (n8t0S0656 a h) (n8t0_hint_cons (n8t0S0657 a h) (n8t0_hint_cons (n8t0S0060 a h) (n8t0_hint_cons (n8t0S0639 a h) (show CNF.eval a [] = true from rfl)))))
  have hh2 := n8t0_hint_all hh
  exact example1153_sound a hh2

def n8t0C1154 : Clause := [(89, false)]
def n8t0H1154 : List Clause := [n8t0C1153, n8t0C0676]
theorem n8t0Check1154 : check n8t0C1154 n8t0H1154 = true := by rfl
theorem n8t0S1154 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1154.eval a = true := by
  have hh : CNF.eval a n8t0H1154 = true :=
    (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S0676 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1154 n8t0H1154 n8t0Check1154 a hh2

def n8t0C1155 : Clause := [(99, false)]
def n8t0H1155 : List Clause := [n8t0C1154, n8t0C1153, n8t0C0694, n8t0C0695, n8t0C0081, n8t0C0673]
theorem n8t0Check1155 : check n8t0C1155 n8t0H1155 = true := by rfl
theorem n8t0S1155 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1155.eval a = true := by
  have hh : CNF.eval a n8t0H1155 = true :=
    (n8t0_hint_cons (n8t0S1154 a h) (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S0694 a h) (n8t0_hint_cons (n8t0S0695 a h) (n8t0_hint_cons (n8t0S0081 a h) (n8t0_hint_cons (n8t0S0673 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1155 n8t0H1155 n8t0Check1155 a hh2

def n8t0C1156 : Clause := [(109, false)]
def n8t0H1156 : List Clause := [n8t0C1155, n8t0C1153, n8t0C0713, n8t0C0714, n8t0C0082, n8t0C0097, n8t0C0673, n8t0C0692]
theorem n8t0Check1156 : check n8t0C1156 n8t0H1156 = true := by rfl
theorem n8t0S1156 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1156.eval a = true := by
  have hh : CNF.eval a n8t0H1156 = true :=
    (n8t0_hint_cons (n8t0S1155 a h) (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S0713 a h) (n8t0_hint_cons (n8t0S0714 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0097 a h) (n8t0_hint_cons (n8t0S0673 a h) (n8t0_hint_cons (n8t0S0692 a h) (show CNF.eval a [] = true from rfl)))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1156 n8t0H1156 n8t0Check1156 a hh2

def n8t0C1157 : Clause := [(119, false)]
def n8t0H1157 : List Clause := [n8t0C1156, n8t0C1153, n8t0C0732, n8t0C0733, n8t0C0019, n8t0C0046, n8t0C0083, n8t0C0584, n8t0C0624, n8t0C0673, n8t0C0592, n8t0C0640, n8t0C0601, n8t0C0612, n8t0C0622, n8t0C0638, n8t0C0655, n8t0C0671, n8t0C0693, n8t0C0711, n8t0C0712, n8t0C0097, n8t0C0690]
theorem n8t0Check1157 : check n8t0C1157 n8t0H1157 = true := by rfl
theorem n8t0S1157 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1157.eval a = true := by
  have hh : CNF.eval a n8t0H1157 = true :=
    (n8t0_hint_cons (n8t0S1156 a h) (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S0732 a h) (n8t0_hint_cons (n8t0S0733 a h) (n8t0_hint_cons (n8t0S0019 a h) (n8t0_hint_cons (n8t0S0046 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0624 a h) (n8t0_hint_cons (n8t0S0673 a h) (n8t0_hint_cons (n8t0S0592 a h) (n8t0_hint_cons (n8t0S0640 a h) (n8t0_hint_cons (n8t0S0601 a h) (n8t0_hint_cons (n8t0S0612 a h) (n8t0_hint_cons (n8t0S0622 a h) (n8t0_hint_cons (n8t0S0638 a h) (n8t0_hint_cons (n8t0S0655 a h) (n8t0_hint_cons (n8t0S0671 a h) (n8t0_hint_cons (n8t0S0693 a h) (n8t0_hint_cons (n8t0S0711 a h) (n8t0_hint_cons (n8t0S0712 a h) (n8t0_hint_cons (n8t0S0097 a h) (n8t0_hint_cons (n8t0S0690 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1157 n8t0H1157 n8t0Check1157 a hh2

def n8t0C1158 : Clause := [(129, false)]
def n8t0H1158 : List Clause := [n8t0C1157, n8t0C1153, n8t0C0751, n8t0C0752, n8t0C0020, n8t0C0047, n8t0C0084, n8t0C0118, n8t0C0584, n8t0C0624, n8t0C0673, n8t0C0730, n8t0C0592, n8t0C0640, n8t0C0601, n8t0C0612, n8t0C0622, n8t0C0638, n8t0C0655, n8t0C0671, n8t0C0693, n8t0C0711, n8t0C0712, n8t0C0097, n8t0C0690]
theorem n8t0Check1158 : check n8t0C1158 n8t0H1158 = true := by rfl
theorem n8t0S1158 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1158.eval a = true := by
  have hh : CNF.eval a n8t0H1158 = true :=
    (n8t0_hint_cons (n8t0S1157 a h) (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S0751 a h) (n8t0_hint_cons (n8t0S0752 a h) (n8t0_hint_cons (n8t0S0020 a h) (n8t0_hint_cons (n8t0S0047 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0118 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0624 a h) (n8t0_hint_cons (n8t0S0673 a h) (n8t0_hint_cons (n8t0S0730 a h) (n8t0_hint_cons (n8t0S0592 a h) (n8t0_hint_cons (n8t0S0640 a h) (n8t0_hint_cons (n8t0S0601 a h) (n8t0_hint_cons (n8t0S0612 a h) (n8t0_hint_cons (n8t0S0622 a h) (n8t0_hint_cons (n8t0S0638 a h) (n8t0_hint_cons (n8t0S0655 a h) (n8t0_hint_cons (n8t0S0671 a h) (n8t0_hint_cons (n8t0S0693 a h) (n8t0_hint_cons (n8t0S0711 a h) (n8t0_hint_cons (n8t0S0712 a h) (n8t0_hint_cons (n8t0S0097 a h) (n8t0_hint_cons (n8t0S0690 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1158 n8t0H1158 n8t0Check1158 a hh2

def n8t0C1159 : Clause := [(98, true), (108, false), (14, false)]
def n8t0H1159 : List Clause := [n8t0C0711, n8t0C0712, n8t0C0082, n8t0C0097, n8t0C0546, n8t0C0553, n8t0C0690, n8t0C0639, n8t0C0654, n8t0C0671]
theorem n8t0Check1159 : check n8t0C1159 n8t0H1159 = true := by rfl
theorem n8t0S1159 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1159.eval a = true := by
  have hh : CNF.eval a n8t0H1159 = true :=
    (n8t0_hint_cons (n8t0S0711 a h) (n8t0_hint_cons (n8t0S0712 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0097 a h) (n8t0_hint_cons (n8t0S0546 a h) (n8t0_hint_cons (n8t0S0553 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0639 a h) (n8t0_hint_cons (n8t0S0654 a h) (n8t0_hint_cons (n8t0S0671 a h) (show CNF.eval a [] = true from rfl)))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1159 n8t0H1159 n8t0Check1159 a hh2

def n8t0C1160 : Clause := [(78, true), (87, false), (98, false)]
def n8t0H1160 : List Clause := [n8t0C1153, n8t0C0674, n8t0C0671, n8t0C0692, n8t0C0081]
theorem n8t0Check1160 : check n8t0C1160 n8t0H1160 = true := by rfl
theorem n8t0S1160 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1160.eval a = true := by
  have hh : CNF.eval a n8t0H1160 = true :=
    (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S0674 a h) (n8t0_hint_cons (n8t0S0671 a h) (n8t0_hint_cons (n8t0S0692 a h) (n8t0_hint_cons (n8t0S0081 a h) (show CNF.eval a [] = true from rfl))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1160 n8t0H1160 n8t0Check1160 a hh2

def n8t0C1161 : Clause := [(10, false), (78, false), (14, false)]
def n8t0H1161 : List Clause := [n8t0C0543, n8t0C0551, n8t0C0639, n8t0C0654]
theorem n8t0Check1161 : check n8t0C1161 n8t0H1161 = true := by rfl
theorem n8t0S1161 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1161.eval a = true := by
  have hh : CNF.eval a n8t0H1161 = true :=
    (n8t0_hint_cons (n8t0S0543 a h) (n8t0_hint_cons (n8t0S0551 a h) (n8t0_hint_cons (n8t0S0639 a h) (n8t0_hint_cons (n8t0S0654 a h) (show CNF.eval a [] = true from rfl)))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1161 n8t0H1161 n8t0Check1161 a hh2

def n8t0C1162 : Clause := [(78, false), (98, false), (14, false)]
def n8t0H1162 : List Clause := [n8t0C1153, n8t0C1161, n8t0C0692, n8t0C0673, n8t0C0519, n8t0C0541, n8t0C0600, n8t0C0639, n8t0C0612, n8t0C0655, n8t0C0625, n8t0C0637]
theorem n8t0Check1162 : check n8t0C1162 n8t0H1162 = true := by rfl
theorem n8t0S1162 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1162.eval a = true := by
  have hh : CNF.eval a n8t0H1162 = true :=
    (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S1161 a h) (n8t0_hint_cons (n8t0S0692 a h) (n8t0_hint_cons (n8t0S0673 a h) (n8t0_hint_cons (n8t0S0519 a h) (n8t0_hint_cons (n8t0S0541 a h) (n8t0_hint_cons (n8t0S0600 a h) (n8t0_hint_cons (n8t0S0639 a h) (n8t0_hint_cons (n8t0S0612 a h) (n8t0_hint_cons (n8t0S0655 a h) (n8t0_hint_cons (n8t0S0625 a h) (n8t0_hint_cons (n8t0S0637 a h) (show CNF.eval a [] = true from rfl)))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1162 n8t0H1162 n8t0Check1162 a hh2

def n8t0C1163 : Clause := [(98, false), (14, false)]
def n8t0H1163 : List Clause := [n8t0C1153, n8t0C1162, n8t0C0674, n8t0C1160, n8t0C0693]
theorem n8t0Check1163 : check n8t0C1163 n8t0H1163 = true := by rfl
theorem n8t0S1163 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1163.eval a = true := by
  have hh : CNF.eval a n8t0H1163 = true :=
    (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S1162 a h) (n8t0_hint_cons (n8t0S0674 a h) (n8t0_hint_cons (n8t0S1160 a h) (n8t0_hint_cons (n8t0S0693 a h) (show CNF.eval a [] = true from rfl))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1163 n8t0H1163 n8t0Check1163 a hh2

def n8t0C1164 : Clause := [(118, false), (14, false)]
def n8t0H1164 : List Clause := [n8t0C1163, n8t0C1159, n8t0C0730, n8t0C0731, n8t0C0083, n8t0C0556, n8t0C0558, n8t0C0547, n8t0C0554, n8t0C0709, n8t0C0639, n8t0C0690, n8t0C0654, n8t0C0671]
theorem n8t0Check1164 : check n8t0C1164 n8t0H1164 = true := by rfl
theorem n8t0S1164 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1164.eval a = true := by
  have hh : CNF.eval a n8t0H1164 = true :=
    (n8t0_hint_cons (n8t0S1163 a h) (n8t0_hint_cons (n8t0S1159 a h) (n8t0_hint_cons (n8t0S0730 a h) (n8t0_hint_cons (n8t0S0731 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0556 a h) (n8t0_hint_cons (n8t0S0558 a h) (n8t0_hint_cons (n8t0S0547 a h) (n8t0_hint_cons (n8t0S0554 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0639 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0654 a h) (n8t0_hint_cons (n8t0S0671 a h) (show CNF.eval a [] = true from rfl)))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1164 n8t0H1164 n8t0Check1164 a hh2

def n8t0C1165 : Clause := [(139, false)]
def n8t0H1165 : List Clause := [n8t0C1158, n8t0C0770, n8t0C0771, n8t0C1164, n8t0C0749, n8t0C0750, n8t0C0084, n8t0C0118, n8t0C0557, n8t0C0559, n8t0C0548, n8t0C0555, n8t0C0728, n8t0C0709, n8t0C0639, n8t0C0690, n8t0C0654, n8t0C0671]
theorem n8t0Check1165 : check n8t0C1165 n8t0H1165 = true := by rfl
theorem n8t0S1165 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1165.eval a = true := by
  have hh : CNF.eval a n8t0H1165 = true :=
    (n8t0_hint_cons (n8t0S1158 a h) (n8t0_hint_cons (n8t0S0770 a h) (n8t0_hint_cons (n8t0S0771 a h) (n8t0_hint_cons (n8t0S1164 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S0750 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0118 a h) (n8t0_hint_cons (n8t0S0557 a h) (n8t0_hint_cons (n8t0S0559 a h) (n8t0_hint_cons (n8t0S0548 a h) (n8t0_hint_cons (n8t0S0555 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0639 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0654 a h) (n8t0_hint_cons (n8t0S0671 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1165 n8t0H1165 n8t0Check1165 a hh2

def n8t0C1166 : Clause := [(87, false), (108, true), (8, true), (7, true), (138, false)]
def n8t0H1166 : List Clause := [n8t0C0639, n8t0C0654, n8t0C0671, n8t0C0672, n8t0C0083, n8t0C0084, n8t0C0652, n8t0C0730, n8t0C0637, n8t0C0749, n8t0C0624, n8t0C0625, n8t0C0768, n8t0C0507, n8t0C0612, n8t0C0600]
theorem n8t0Check1166 : check n8t0C1166 n8t0H1166 = true := by rfl
theorem n8t0S1166 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1166.eval a = true := by
  have hh : CNF.eval a n8t0H1166 = true :=
    (n8t0_hint_cons (n8t0S0639 a h) (n8t0_hint_cons (n8t0S0654 a h) (n8t0_hint_cons (n8t0S0671 a h) (n8t0_hint_cons (n8t0S0672 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S0730 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S0624 a h) (n8t0_hint_cons (n8t0S0625 a h) (n8t0_hint_cons (n8t0S0768 a h) (n8t0_hint_cons (n8t0S0507 a h) (n8t0_hint_cons (n8t0S0612 a h) (n8t0_hint_cons (n8t0S0600 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1166 n8t0H1166 n8t0Check1166 a hh2

def n8t0C1167 : Clause := [(9, false), (118, true), (107, true), (138, false)]
def n8t0H1167 : List Clause := [n8t0C0083, n8t0C0084, n8t0C0728, n8t0C0749, n8t0C0747, n8t0C0769]
theorem n8t0Check1167 : check n8t0C1167 n8t0H1167 = true := by rfl
theorem n8t0S1167 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1167.eval a = true := by
  have hh : CNF.eval a n8t0H1167 = true :=
    (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0769 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1167 n8t0H1167 n8t0Check1167 a hh2

def n8t0C1168 : Clause := [(12, true), (11, true), (10, true), (8, true), (7, true), (138, false)]
def n8t0H1168 : List Clause := [n8t0C1153, n8t0C0639, n8t0C0654, n8t0C0674, n8t0C0692, n8t0C0711, n8t0C1166, n8t0C0690, n8t0C0709, n8t0C0731, n8t0C1167, n8t0C0728, n8t0C0750, n8t0C0769, n8t0C0747, n8t0C0748, n8t0C0047, n8t0C0726, n8t0C0624, n8t0C0707, n8t0C0637, n8t0C0688, n8t0C0652, n8t0C0669]
theorem n8t0Check1168 : check n8t0C1168 n8t0H1168 = true := by rfl
theorem n8t0S1168 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1168.eval a = true := by
  have hh : CNF.eval a n8t0H1168 = true :=
    (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S0639 a h) (n8t0_hint_cons (n8t0S0654 a h) (n8t0_hint_cons (n8t0S0674 a h) (n8t0_hint_cons (n8t0S0692 a h) (n8t0_hint_cons (n8t0S0711 a h) (n8t0_hint_cons (n8t0S1166 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0731 a h) (n8t0_hint_cons (n8t0S1167 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0750 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0748 a h) (n8t0_hint_cons (n8t0S0047 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0624 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S0669 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1168 n8t0H1168 n8t0Check1168 a hh2

def n8t0C1169 : Clause := [(149, false)]
def n8t0H1169 : List Clause := [n8t0C1165, n8t0C1153, n8t0C0789, n8t0C0790, n8t0C0061, n8t0C0071, n8t0C0098, n8t0C0108, n8t0C0639, n8t0C0654, n8t0C0674, n8t0C0692, n8t0C0711, n8t0C1166, n8t0C0690, n8t0C0709, n8t0C0731, n8t0C1167, n8t0C1168, n8t0C0046, n8t0C0118, n8t0C0624, n8t0C0749, n8t0C0637, n8t0C0769, n8t0C0652, n8t0C0747, n8t0C0669, n8t0C0729, n8t0C0688, n8t0C0707]
theorem n8t0Check1169 : check n8t0C1169 n8t0H1169 = true := by rfl
theorem n8t0S1169 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1169.eval a = true := by
  have hh : CNF.eval a n8t0H1169 = true :=
    (n8t0_hint_cons (n8t0S1165 a h) (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S0789 a h) (n8t0_hint_cons (n8t0S0790 a h) (n8t0_hint_cons (n8t0S0061 a h) (n8t0_hint_cons (n8t0S0071 a h) (n8t0_hint_cons (n8t0S0098 a h) (n8t0_hint_cons (n8t0S0108 a h) (n8t0_hint_cons (n8t0S0639 a h) (n8t0_hint_cons (n8t0S0654 a h) (n8t0_hint_cons (n8t0S0674 a h) (n8t0_hint_cons (n8t0S0692 a h) (n8t0_hint_cons (n8t0S0711 a h) (n8t0_hint_cons (n8t0S1166 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0731 a h) (n8t0_hint_cons (n8t0S1167 a h) (n8t0_hint_cons (n8t0S1168 a h) (n8t0_hint_cons (n8t0S0046 a h) (n8t0_hint_cons (n8t0S0118 a h) (n8t0_hint_cons (n8t0S0624 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0669 a h) (n8t0_hint_cons (n8t0S0729 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0707 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1169 n8t0H1169 n8t0Check1169 a hh2

def n8t0C1170 : Clause := [(138, false), (11, true), (9, true), (13, true), (12, true), (8, true), (7, true)]
def n8t0H1170 : List Clause := [n8t0C1153, n8t0C0639, n8t0C0654, n8t0C0671, n8t0C0674, n8t0C0693, n8t0C0711, n8t0C0730, n8t0C0749, n8t0C1168, n8t0C0768, n8t0C0769, n8t0C0540, n8t0C0747, n8t0C0624, n8t0C0728, n8t0C0637, n8t0C0709, n8t0C0652, n8t0C0691, n8t0C0669]
theorem n8t0Check1170 : check n8t0C1170 n8t0H1170 = true := by rfl
theorem n8t0S1170 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1170.eval a = true := by
  have hh : CNF.eval a n8t0H1170 = true :=
    (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S0639 a h) (n8t0_hint_cons (n8t0S0654 a h) (n8t0_hint_cons (n8t0S0671 a h) (n8t0_hint_cons (n8t0S0674 a h) (n8t0_hint_cons (n8t0S0693 a h) (n8t0_hint_cons (n8t0S0711 a h) (n8t0_hint_cons (n8t0S0730 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S1168 a h) (n8t0_hint_cons (n8t0S0768 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0540 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0624 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S0691 a h) (n8t0_hint_cons (n8t0S0669 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1170 n8t0H1170 n8t0Check1170 a hh2

def n8t0C1171 : Clause := [(11, true), (9, true), (13, true), (12, true), (8, true), (7, true), (148, false)]
def n8t0H1171 : List Clause := [n8t0C0639, n8t0C0654, n8t0C0671, n8t0C1170, n8t0C0787, n8t0C0788, n8t0C0098, n8t0C0690, n8t0C0709, n8t0C0728, n8t0C0747, n8t0C0766, n8t0C0767, n8t0C0745, n8t0C0726, n8t0C0707, n8t0C0688, n8t0C0669, n8t0C0652, n8t0C0637, n8t0C0624, n8t0C0625, n8t0C0507, n8t0C0612, n8t0C0600]
theorem n8t0Check1171 : check n8t0C1171 n8t0H1171 = true := by rfl
theorem n8t0S1171 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1171.eval a = true := by
  have hh : CNF.eval a n8t0H1171 = true :=
    (n8t0_hint_cons (n8t0S0639 a h) (n8t0_hint_cons (n8t0S0654 a h) (n8t0_hint_cons (n8t0S0671 a h) (n8t0_hint_cons (n8t0S1170 a h) (n8t0_hint_cons (n8t0S0787 a h) (n8t0_hint_cons (n8t0S0788 a h) (n8t0_hint_cons (n8t0S0098 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0766 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0669 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S0624 a h) (n8t0_hint_cons (n8t0S0625 a h) (n8t0_hint_cons (n8t0S0507 a h) (n8t0_hint_cons (n8t0S0612 a h) (n8t0_hint_cons (n8t0S0600 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1171 n8t0H1171 n8t0Check1171 a hh2

def n8t0C1172 : Clause := [(9, true), (13, true), (12, true), (8, true), (7, true), (148, false)]
def n8t0H1172 : List Clause := [n8t0C1153, n8t0C0639, n8t0C0654, n8t0C0674, n8t0C0671, n8t0C0693, n8t0C1171, n8t0C0031, n8t0C0097, n8t0C0108, n8t0C0611, n8t0C0690, n8t0C0787, n8t0C0625, n8t0C0712, n8t0C0637, n8t0C0730, n8t0C0652, n8t0C0749, n8t0C0669, n8t0C0769, n8t0C0688, n8t0C0747, n8t0C0710, n8t0C0728]
theorem n8t0Check1172 : check n8t0C1172 n8t0H1172 = true := by rfl
theorem n8t0S1172 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1172.eval a = true := by
  have hh : CNF.eval a n8t0H1172 = true :=
    (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S0639 a h) (n8t0_hint_cons (n8t0S0654 a h) (n8t0_hint_cons (n8t0S0674 a h) (n8t0_hint_cons (n8t0S0671 a h) (n8t0_hint_cons (n8t0S0693 a h) (n8t0_hint_cons (n8t0S1171 a h) (n8t0_hint_cons (n8t0S0031 a h) (n8t0_hint_cons (n8t0S0097 a h) (n8t0_hint_cons (n8t0S0108 a h) (n8t0_hint_cons (n8t0S0611 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0787 a h) (n8t0_hint_cons (n8t0S0625 a h) (n8t0_hint_cons (n8t0S0712 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S0730 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S0669 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0710 a h) (n8t0_hint_cons (n8t0S0728 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1172 n8t0H1172 n8t0Check1172 a hh2

def n8t0C1173 : Clause := [(127, true), (137, false), (9, false), (13, true), (12, true), (8, true), (7, true)]
def n8t0H1173 : List Clause := [n8t0C0081, n8t0C0082, n8t0C0766, n8t0C0767, n8t0C0482, n8t0C0519, n8t0C0745, n8t0C0591, n8t0C0600, n8t0C0598, n8t0C0726, n8t0C0612, n8t0C0610, n8t0C0707, n8t0C0625, n8t0C0623, n8t0C0688, n8t0C0637, n8t0C0635, n8t0C0652, n8t0C0650, n8t0C0670]
theorem n8t0Check1173 : check n8t0C1173 n8t0H1173 = true := by rfl
theorem n8t0S1173 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1173.eval a = true := by
  have hh : CNF.eval a n8t0H1173 = true :=
    (n8t0_hint_cons (n8t0S0081 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0766 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0482 a h) (n8t0_hint_cons (n8t0S0519 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0591 a h) (n8t0_hint_cons (n8t0S0600 a h) (n8t0_hint_cons (n8t0S0598 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0612 a h) (n8t0_hint_cons (n8t0S0610 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0625 a h) (n8t0_hint_cons (n8t0S0623 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S0635 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S0650 a h) (n8t0_hint_cons (n8t0S0670 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1173 n8t0H1173 n8t0Check1173 a hh2

def n8t0C1174 : Clause := [(55, false)]
def n8t0H1174 : List Clause := [n8t0C0611, n8t0C0612, n8t0C0600, n8t0C0601, n8t0C0456, n8t0C0591]
theorem n8t0Check1174 : check n8t0C1174 n8t0H1174 = true := by rfl
theorem n8t0S1174 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1174.eval a = true := by
  have hh : CNF.eval a n8t0H1174 = true :=
    (n8t0_hint_cons (n8t0S0611 a h) (n8t0_hint_cons (n8t0S0612 a h) (n8t0_hint_cons (n8t0S0600 a h) (n8t0_hint_cons (n8t0S0601 a h) (n8t0_hint_cons (n8t0S0456 a h) (n8t0_hint_cons (n8t0S0591 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1174 n8t0H1174 n8t0Check1174 a hh2

def n8t0C1175 : Clause := [(62, false)]
def n8t0H1175 : List Clause := [n8t0C1174, n8t0C0625]
theorem n8t0Check1175 : check n8t0C1175 n8t0H1175 = true := by rfl
theorem n8t0S1175 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1175.eval a = true := by
  have hh : CNF.eval a n8t0H1175 = true :=
    (n8t0_hint_cons (n8t0S1174 a h) (n8t0_hint_cons (n8t0S0625 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1175 n8t0H1175 n8t0Check1175 a hh2

def n8t0C1176 : Clause := [(70, false)]
def n8t0H1176 : List Clause := [n8t0C1175, n8t0C0640]
theorem n8t0Check1176 : check n8t0C1176 n8t0H1176 = true := by rfl
theorem n8t0S1176 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1176.eval a = true := by
  have hh : CNF.eval a n8t0H1176 = true :=
    (n8t0_hint_cons (n8t0S1175 a h) (n8t0_hint_cons (n8t0S0640 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1176 n8t0H1176 n8t0Check1176 a hh2

def n8t0C1177 : Clause := [(7, true), (87, false)]
def n8t0H1177 : List Clause := [n8t0C1175, n8t0C1176, n8t0C1174, n8t0C0637, n8t0C0655, n8t0C0672, n8t0C0652, n8t0C0653, n8t0C0045, n8t0C0635, n8t0C0622]
theorem n8t0Check1177 : check n8t0C1177 n8t0H1177 = true := by rfl
theorem n8t0S1177 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1177.eval a = true := by
  have hh : CNF.eval a n8t0H1177 = true :=
    (n8t0_hint_cons (n8t0S1175 a h) (n8t0_hint_cons (n8t0S1176 a h) (n8t0_hint_cons (n8t0S1174 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S0655 a h) (n8t0_hint_cons (n8t0S0672 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S0653 a h) (n8t0_hint_cons (n8t0S0045 a h) (n8t0_hint_cons (n8t0S0635 a h) (n8t0_hint_cons (n8t0S0622 a h) (show CNF.eval a [] = true from rfl))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1177 n8t0H1177 n8t0Check1177 a hh2

def n8t0C1178 : Clause := [(7, false), (169, false)]
def n8t0H1178 : List Clause := [n8t0C1169, n8t0C0062, n8t0C0063, n8t0C0808, n8t0C0827]
theorem n8t0Check1178 : check n8t0C1178 n8t0H1178 = true := by rfl
theorem n8t0S1178 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1178.eval a = true := by
  have hh : CNF.eval a n8t0H1178 = true :=
    (n8t0_hint_cons (n8t0S1169 a h) (n8t0_hint_cons (n8t0S0062 a h) (n8t0_hint_cons (n8t0S0063 a h) (n8t0_hint_cons (n8t0S0808 a h) (n8t0_hint_cons (n8t0S0827 a h) (show CNF.eval a [] = true from rfl))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1178 n8t0H1178 n8t0Check1178 a hh2

def n8t0C1179 : Clause := [(16, true), (138, true), (169, false)]
def n8t0H1179 : List Clause := [n8t0C1169, n8t0C0808, n8t0C0827, n8t0C0828, n8t0C0139, n8t0C0806, n8t0C0787]
theorem n8t0Check1179 : check n8t0C1179 n8t0H1179 = true := by rfl
theorem n8t0S1179 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1179.eval a = true := by
  have hh : CNF.eval a n8t0H1179 = true :=
    (n8t0_hint_cons (n8t0S1169 a h) (n8t0_hint_cons (n8t0S0808 a h) (n8t0_hint_cons (n8t0S0827 a h) (n8t0_hint_cons (n8t0S0828 a h) (n8t0_hint_cons (n8t0S0139 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S0787 a h) (show CNF.eval a [] = true from rfl))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1179 n8t0H1179 n8t0Check1179 a hh2

def n8t0C1180 : Clause := [(138, true), (9, false), (169, false)]
def n8t0H1180 : List Clause := [n8t0C1169, n8t0C0083, n8t0C0084, n8t0C1178, n8t0C0082, n8t0C0081, n8t0C1177, n8t0C0690, n8t0C0709, n8t0C0728, n8t0C0747, n8t0C1179, n8t0C0072, n8t0C0151, n8t0C1173, n8t0C0827, n8t0C0788, n8t0C0809]
theorem n8t0Check1180 : check n8t0C1180 n8t0H1180 = true := by rfl
theorem n8t0S1180 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1180.eval a = true := by
  have hh : CNF.eval a n8t0H1180 = true :=
    (n8t0_hint_cons (n8t0S1169 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0084 a h) (n8t0_hint_cons (n8t0S1178 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0081 a h) (n8t0_hint_cons (n8t0S1177 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S1179 a h) (n8t0_hint_cons (n8t0S0072 a h) (n8t0_hint_cons (n8t0S0151 a h) (n8t0_hint_cons (n8t0S1173 a h) (n8t0_hint_cons (n8t0S0827 a h) (n8t0_hint_cons (n8t0S0788 a h) (n8t0_hint_cons (n8t0S0809 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1180 n8t0H1180 n8t0Check1180 a hh2

def n8t0C1181 : Clause := [(9, false), (169, false)]
def n8t0H1181 : List Clause := [n8t0C1175, n8t0C1176, n8t0C1153, n8t0C1178, n8t0C1177, n8t0C0637, n8t0C0655, n8t0C0674, n8t0C0081, n8t0C0082, n8t0C0083, n8t0C0690, n8t0C0709, n8t0C0692, n8t0C0711, n8t0C0730, n8t0C1180, n8t0C1167]
theorem n8t0Check1181 : check n8t0C1181 n8t0H1181 = true := by rfl
theorem n8t0S1181 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1181.eval a = true := by
  have hh : CNF.eval a n8t0H1181 = true :=
    (n8t0_hint_cons (n8t0S1175 a h) (n8t0_hint_cons (n8t0S1176 a h) (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S1178 a h) (n8t0_hint_cons (n8t0S1177 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S0655 a h) (n8t0_hint_cons (n8t0S0674 a h) (n8t0_hint_cons (n8t0S0081 a h) (n8t0_hint_cons (n8t0S0082 a h) (n8t0_hint_cons (n8t0S0083 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0692 a h) (n8t0_hint_cons (n8t0S0711 a h) (n8t0_hint_cons (n8t0S0730 a h) (n8t0_hint_cons (n8t0S1180 a h) (n8t0_hint_cons (n8t0S1167 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1181 n8t0H1181 n8t0Check1181 a hh2

def n8t0C1182 : Clause := [(8, false), (169, false)]
def n8t0H1182 : List Clause := [n8t0C1169, n8t0C0072, n8t0C0073, n8t0C0808, n8t0C0827]
theorem n8t0Check1182 : check n8t0C1182 n8t0H1182 = true := by rfl
theorem n8t0S1182 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1182.eval a = true := by
  have hh : CNF.eval a n8t0H1182 = true :=
    (n8t0_hint_cons (n8t0S1169 a h) (n8t0_hint_cons (n8t0S0072 a h) (n8t0_hint_cons (n8t0S0073 a h) (n8t0_hint_cons (n8t0S0808 a h) (n8t0_hint_cons (n8t0S0827 a h) (show CNF.eval a [] = true from rfl))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1182 n8t0H1182 n8t0Check1182 a hh2

def n8t0C1183 : Clause := [(10, true), (12, true), (138, false), (86, true), (8, true), (7, true)]
def n8t0H1183 : List Clause := [n8t0C1175, n8t0C1176, n8t0C1153, n8t0C1177, n8t0C0691, n8t0C0637, n8t0C0655, n8t0C0674, n8t0C0693, n8t0C0712, n8t0C0730, n8t0C1168, n8t0C0688, n8t0C0710, n8t0C0728, n8t0C0750, n8t0C0768, n8t0C0769, n8t0C0559, n8t0C0747]
theorem n8t0Check1183 : check n8t0C1183 n8t0H1183 = true := by rfl
theorem n8t0S1183 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1183.eval a = true := by
  have hh : CNF.eval a n8t0H1183 = true :=
    (n8t0_hint_cons (n8t0S1175 a h) (n8t0_hint_cons (n8t0S1176 a h) (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S1177 a h) (n8t0_hint_cons (n8t0S0691 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S0655 a h) (n8t0_hint_cons (n8t0S0674 a h) (n8t0_hint_cons (n8t0S0693 a h) (n8t0_hint_cons (n8t0S0712 a h) (n8t0_hint_cons (n8t0S0730 a h) (n8t0_hint_cons (n8t0S1168 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0710 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0750 a h) (n8t0_hint_cons (n8t0S0768 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0559 a h) (n8t0_hint_cons (n8t0S0747 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1183 n8t0H1183 n8t0Check1183 a hh2

#print axioms n8t0S1183
end CampaignII.Berge.RUP
