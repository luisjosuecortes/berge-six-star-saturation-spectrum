import CampaignII.BergeRUPN8Derive00

namespace CampaignII.Berge.RUP
open Std.Sat
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

def n8t0C1184 : Clause := [(12, true), (138, false), (8, true), (9, true), (7, true)]
def n8t0H1184 : List Clause := [n8t0C1176, n8t0C1153, n8t0C1175, n8t0C0637, n8t0C0652, n8t0C0669, n8t0C1177, n8t0C0691, n8t0C0655, n8t0C0674, n8t0C0693, n8t0C0712, n8t0C0730, n8t0C1183, n8t0C0097, n8t0C0709, n8t0C1170, n8t0C0728, n8t0C0557, n8t0C0750, n8t0C0768]
theorem n8t0Check1184 : check n8t0C1184 n8t0H1184 = true := by rfl
theorem n8t0S1184 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1184.eval a = true := by
  have hh : CNF.eval a n8t0H1184 = true :=
    (n8t0_hint_cons (n8t0S1176 a h) (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S1175 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S0669 a h) (n8t0_hint_cons (n8t0S1177 a h) (n8t0_hint_cons (n8t0S0691 a h) (n8t0_hint_cons (n8t0S0655 a h) (n8t0_hint_cons (n8t0S0674 a h) (n8t0_hint_cons (n8t0S0693 a h) (n8t0_hint_cons (n8t0S0712 a h) (n8t0_hint_cons (n8t0S0730 a h) (n8t0_hint_cons (n8t0S1183 a h) (n8t0_hint_cons (n8t0S0097 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S1170 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0557 a h) (n8t0_hint_cons (n8t0S0750 a h) (n8t0_hint_cons (n8t0S0768 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1184 n8t0H1184 n8t0Check1184 a hh2

def n8t0C1185 : Clause := [(138, false), (169, false)]
def n8t0H1185 : List Clause := [n8t0C1176, n8t0C1153, n8t0C1175, n8t0C1174, n8t0C1169, n8t0C1178, n8t0C1181, n8t0C1182, n8t0C0637, n8t0C0652, n8t0C0669, n8t0C1177, n8t0C0691, n8t0C0655, n8t0C0674, n8t0C0693, n8t0C0712, n8t0C1184, n8t0C0019, n8t0C0046, n8t0C0118, n8t0C0119, n8t0C0584, n8t0C0622, n8t0C0808, n8t0C0592, n8t0C0635, n8t0C0827, n8t0C0601, n8t0C0650, n8t0C0032, n8t0C0609, n8t0C0667, n8t0C0620, n8t0C0689, n8t0C0633, n8t0C0710, n8t0C0648, n8t0C0731, n8t0C0665, n8t0C0749, n8t0C0687, n8t0C0769, n8t0C0708, n8t0C0747, n8t0C0729]
theorem n8t0Check1185 : check n8t0C1185 n8t0H1185 = true := by rfl
theorem n8t0S1185 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1185.eval a = true := by
  have hh : CNF.eval a n8t0H1185 = true :=
    (n8t0_hint_cons (n8t0S1176 a h) (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S1175 a h) (n8t0_hint_cons (n8t0S1174 a h) (n8t0_hint_cons (n8t0S1169 a h) (n8t0_hint_cons (n8t0S1178 a h) (n8t0_hint_cons (n8t0S1181 a h) (n8t0_hint_cons (n8t0S1182 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S0669 a h) (n8t0_hint_cons (n8t0S1177 a h) (n8t0_hint_cons (n8t0S0691 a h) (n8t0_hint_cons (n8t0S0655 a h) (n8t0_hint_cons (n8t0S0674 a h) (n8t0_hint_cons (n8t0S0693 a h) (n8t0_hint_cons (n8t0S0712 a h) (n8t0_hint_cons (n8t0S1184 a h) (n8t0_hint_cons (n8t0S0019 a h) (n8t0_hint_cons (n8t0S0046 a h) (n8t0_hint_cons (n8t0S0118 a h) (n8t0_hint_cons (n8t0S0119 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0622 a h) (n8t0_hint_cons (n8t0S0808 a h) (n8t0_hint_cons (n8t0S0592 a h) (n8t0_hint_cons (n8t0S0635 a h) (n8t0_hint_cons (n8t0S0827 a h) (n8t0_hint_cons (n8t0S0601 a h) (n8t0_hint_cons (n8t0S0650 a h) (n8t0_hint_cons (n8t0S0032 a h) (n8t0_hint_cons (n8t0S0609 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0710 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0731 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0708 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0729 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1185 n8t0H1185 n8t0Check1185 a hh2

def n8t0C1186 : Clause := [(169, false)]
def n8t0H1186 : List Clause := [n8t0C1169, n8t0C1178, n8t0C1181, n8t0C1182, n8t0C1185, n8t0C1179, n8t0C0119, n8t0C0129, n8t0C0151, n8t0C1172, n8t0C0827, n8t0C0809]
theorem n8t0Check1186 : check n8t0C1186 n8t0H1186 = true := by rfl
theorem n8t0S1186 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1186.eval a = true := by
  have hh : CNF.eval a n8t0H1186 = true :=
    (n8t0_hint_cons (n8t0S1169 a h) (n8t0_hint_cons (n8t0S1178 a h) (n8t0_hint_cons (n8t0S1181 a h) (n8t0_hint_cons (n8t0S1182 a h) (n8t0_hint_cons (n8t0S1185 a h) (n8t0_hint_cons (n8t0S1179 a h) (n8t0_hint_cons (n8t0S0119 a h) (n8t0_hint_cons (n8t0S0129 a h) (n8t0_hint_cons (n8t0S0151 a h) (n8t0_hint_cons (n8t0S1172 a h) (n8t0_hint_cons (n8t0S0827 a h) (n8t0_hint_cons (n8t0S0809 a h) (show CNF.eval a [] = true from rfl)))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1186 n8t0H1186 n8t0Check1186 a hh2

def n8t0C1187 : Clause := [(179, false)]
def n8t0H1187 : List Clause := [n8t0C1186, n8t0C1174, n8t0C1175, n8t0C1176, n8t0C1153, n8t0C0846, n8t0C0847, n8t0C0004, n8t0C0033, n8t0C0049, n8t0C0064, n8t0C0074, n8t0C0140, n8t0C0152, n8t0C0163, n8t0C0577, n8t0C0622, n8t0C0637, n8t0C1177, n8t0C0654, n8t0C0652, n8t0C0825, n8t0C0580, n8t0C0635, n8t0C0674, n8t0C0806, n8t0C0585, n8t0C0650, n8t0C0693, n8t0C0787, n8t0C0592, n8t0C0670, n8t0C0601, n8t0C0691, n8t0C0609, n8t0C0712, n8t0C0620, n8t0C0633, n8t0C0648, n8t0C0668, n8t0C0689, n8t0C0710, n8t0C0731, n8t0C1167, n8t0C1184, n8t0C0665, n8t0C0118, n8t0C0687, n8t0C0749, n8t0C0708, n8t0C0769, n8t0C0729, n8t0C0747]
theorem n8t0Check1187 : check n8t0C1187 n8t0H1187 = true := by rfl
theorem n8t0S1187 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1187.eval a = true := by
  have hh : CNF.eval a n8t0H1187 = true :=
    (n8t0_hint_cons (n8t0S1186 a h) (n8t0_hint_cons (n8t0S1174 a h) (n8t0_hint_cons (n8t0S1175 a h) (n8t0_hint_cons (n8t0S1176 a h) (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S0846 a h) (n8t0_hint_cons (n8t0S0847 a h) (n8t0_hint_cons (n8t0S0004 a h) (n8t0_hint_cons (n8t0S0033 a h) (n8t0_hint_cons (n8t0S0049 a h) (n8t0_hint_cons (n8t0S0064 a h) (n8t0_hint_cons (n8t0S0074 a h) (n8t0_hint_cons (n8t0S0140 a h) (n8t0_hint_cons (n8t0S0152 a h) (n8t0_hint_cons (n8t0S0163 a h) (n8t0_hint_cons (n8t0S0577 a h) (n8t0_hint_cons (n8t0S0622 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S1177 a h) (n8t0_hint_cons (n8t0S0654 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S0825 a h) (n8t0_hint_cons (n8t0S0580 a h) (n8t0_hint_cons (n8t0S0635 a h) (n8t0_hint_cons (n8t0S0674 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S0585 a h) (n8t0_hint_cons (n8t0S0650 a h) (n8t0_hint_cons (n8t0S0693 a h) (n8t0_hint_cons (n8t0S0787 a h) (n8t0_hint_cons (n8t0S0592 a h) (n8t0_hint_cons (n8t0S0670 a h) (n8t0_hint_cons (n8t0S0601 a h) (n8t0_hint_cons (n8t0S0691 a h) (n8t0_hint_cons (n8t0S0609 a h) (n8t0_hint_cons (n8t0S0712 a h) (n8t0_hint_cons (n8t0S0620 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S0689 a h) (n8t0_hint_cons (n8t0S0710 a h) (n8t0_hint_cons (n8t0S0731 a h) (n8t0_hint_cons (n8t0S1167 a h) (n8t0_hint_cons (n8t0S1184 a h) (n8t0_hint_cons (n8t0S0665 a h) (n8t0_hint_cons (n8t0S0118 a h) (n8t0_hint_cons (n8t0S0687 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S0708 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0729 a h) (n8t0_hint_cons (n8t0S0747 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1187 n8t0H1187 n8t0Check1187 a hh2

def n8t0C1188 : Clause := [(7, true), (138, false), (13, true), (12, true), (11, true), (10, true)]
def n8t0H1188 : List Clause := [n8t0C1175, n8t0C1176, n8t0C1153, n8t0C0637, n8t0C1177, n8t0C0655, n8t0C0690, n8t0C0674, n8t0C0709, n8t0C0693, n8t0C0728, n8t0C0711, n8t0C0747, n8t0C0730, n8t0C0769, n8t0C0749]
theorem n8t0Check1188 : check n8t0C1188 n8t0H1188 = true := by rfl
theorem n8t0S1188 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1188.eval a = true := by
  have hh : CNF.eval a n8t0H1188 = true :=
    (n8t0_hint_cons (n8t0S1175 a h) (n8t0_hint_cons (n8t0S1176 a h) (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S1177 a h) (n8t0_hint_cons (n8t0S0655 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0674 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0693 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0711 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0730 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0749 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1188 n8t0H1188 n8t0Check1188 a hh2

def n8t0C1189 : Clause := [(138, false), (10, true), (13, true), (12, true), (11, true)]
def n8t0H1189 : List Clause := [n8t0C1153, n8t0C1175, n8t0C1176, n8t0C1174, n8t0C1188, n8t0C0044, n8t0C0060, n8t0C0622, n8t0C0654, n8t0C0638, n8t0C0674, n8t0C0652, n8t0C0692, n8t0C0672, n8t0C0711, n8t0C0690, n8t0C0730, n8t0C0709, n8t0C0749, n8t0C0728, n8t0C0769, n8t0C0747]
theorem n8t0Check1189 : check n8t0C1189 n8t0H1189 = true := by rfl
theorem n8t0S1189 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1189.eval a = true := by
  have hh : CNF.eval a n8t0H1189 = true :=
    (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S1175 a h) (n8t0_hint_cons (n8t0S1176 a h) (n8t0_hint_cons (n8t0S1174 a h) (n8t0_hint_cons (n8t0S1188 a h) (n8t0_hint_cons (n8t0S0044 a h) (n8t0_hint_cons (n8t0S0060 a h) (n8t0_hint_cons (n8t0S0622 a h) (n8t0_hint_cons (n8t0S0654 a h) (n8t0_hint_cons (n8t0S0638 a h) (n8t0_hint_cons (n8t0S0674 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S0692 a h) (n8t0_hint_cons (n8t0S0672 a h) (n8t0_hint_cons (n8t0S0711 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0730 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0749 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0769 a h) (n8t0_hint_cons (n8t0S0747 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1189 n8t0H1189 n8t0Check1189 a hh2

def n8t0C1190 : Clause := [(7, false), (138, true), (178, false)]
def n8t0H1190 : List Clause := [n8t0C0061, n8t0C0062, n8t0C0063, n8t0C0064, n8t0C0787, n8t0C0844, n8t0C0806, n8t0C0825]
theorem n8t0Check1190 : check n8t0C1190 n8t0H1190 = true := by rfl
theorem n8t0S1190 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1190.eval a = true := by
  have hh : CNF.eval a n8t0H1190 = true :=
    (n8t0_hint_cons (n8t0S0061 a h) (n8t0_hint_cons (n8t0S0062 a h) (n8t0_hint_cons (n8t0S0063 a h) (n8t0_hint_cons (n8t0S0064 a h) (n8t0_hint_cons (n8t0S0787 a h) (n8t0_hint_cons (n8t0S0844 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S0825 a h) (show CNF.eval a [] = true from rfl)))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1190 n8t0H1190 n8t0Check1190 a hh2

def n8t0C1191 : Clause := [(168, true), (17, true), (16, true), (13, true), (12, true), (11, true), (10, true), (178, false)]
def n8t0H1191 : List Clause := [n8t0C1175, n8t0C1174, n8t0C1189, n8t0C1190, n8t0C0637, n8t0C1177, n8t0C0690, n8t0C0709, n8t0C0728, n8t0C0747, n8t0C0844, n8t0C0845, n8t0C0049, n8t0C0074, n8t0C0140, n8t0C0823, n8t0C0622, n8t0C0652, n8t0C0804, n8t0C0635, n8t0C0785, n8t0C0650, n8t0C0767, n8t0C0670, n8t0C0745, n8t0C0688, n8t0C0726, n8t0C0707]
theorem n8t0Check1191 : check n8t0C1191 n8t0H1191 = true := by rfl
theorem n8t0S1191 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1191.eval a = true := by
  have hh : CNF.eval a n8t0H1191 = true :=
    (n8t0_hint_cons (n8t0S1175 a h) (n8t0_hint_cons (n8t0S1174 a h) (n8t0_hint_cons (n8t0S1189 a h) (n8t0_hint_cons (n8t0S1190 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S1177 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0844 a h) (n8t0_hint_cons (n8t0S0845 a h) (n8t0_hint_cons (n8t0S0049 a h) (n8t0_hint_cons (n8t0S0074 a h) (n8t0_hint_cons (n8t0S0140 a h) (n8t0_hint_cons (n8t0S0823 a h) (n8t0_hint_cons (n8t0S0622 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0635 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0650 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0670 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0707 a h) (show CNF.eval a [] = true from rfl)))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1191 n8t0H1191 n8t0Check1191 a hh2

def n8t0C1192 : Clause := [(148, false), (127, true), (7, true), (138, true), (13, true), (12, true)]
def n8t0H1192 : List Clause := [n8t0C0787, n8t0C0788, n8t0C0071, n8t0C1173, n8t0C1172]
theorem n8t0Check1192 : check n8t0C1192 n8t0H1192 = true := by rfl
theorem n8t0S1192 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1192.eval a = true := by
  have hh : CNF.eval a n8t0H1192 = true :=
    (n8t0_hint_cons (n8t0S0787 a h) (n8t0_hint_cons (n8t0S0788 a h) (n8t0_hint_cons (n8t0S0071 a h) (n8t0_hint_cons (n8t0S1173 a h) (n8t0_hint_cons (n8t0S1172 a h) (show CNF.eval a [] = true from rfl))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1192 n8t0H1192 n8t0Check1192 a hh2

def n8t0C1193 : Clause := [(17, true), (16, true), (13, true), (12, true), (11, true), (10, true), (178, false)]
def n8t0H1193 : List Clause := [n8t0C1189, n8t0C1190, n8t0C1177, n8t0C0690, n8t0C0709, n8t0C0728, n8t0C0747, n8t0C1192, n8t0C0806, n8t0C1191, n8t0C0825]
theorem n8t0Check1193 : check n8t0C1193 n8t0H1193 = true := by rfl
theorem n8t0S1193 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1193.eval a = true := by
  have hh : CNF.eval a n8t0H1193 = true :=
    (n8t0_hint_cons (n8t0S1189 a h) (n8t0_hint_cons (n8t0S1190 a h) (n8t0_hint_cons (n8t0S1177 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S1192 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S1191 a h) (n8t0_hint_cons (n8t0S0825 a h) (show CNF.eval a [] = true from rfl))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1193 n8t0H1193 n8t0Check1193 a hh2

def n8t0C1194 : Clause := [(16, true), (13, true), (12, true), (11, true), (10, true), (178, false)]
def n8t0H1194 : List Clause := [n8t0C1175, n8t0C1174, n8t0C1189, n8t0C1190, n8t0C0637, n8t0C1177, n8t0C0690, n8t0C0709, n8t0C0728, n8t0C0747, n8t0C1192, n8t0C0806, n8t0C1193, n8t0C0048, n8t0C0073, n8t0C0139, n8t0C0163, n8t0C0622, n8t0C0652, n8t0C0844, n8t0C0635, n8t0C0826, n8t0C0650, n8t0C0804, n8t0C0670, n8t0C0785, n8t0C0688, n8t0C0767, n8t0C0707, n8t0C0745, n8t0C0726]
theorem n8t0Check1194 : check n8t0C1194 n8t0H1194 = true := by rfl
theorem n8t0S1194 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1194.eval a = true := by
  have hh : CNF.eval a n8t0H1194 = true :=
    (n8t0_hint_cons (n8t0S1175 a h) (n8t0_hint_cons (n8t0S1174 a h) (n8t0_hint_cons (n8t0S1189 a h) (n8t0_hint_cons (n8t0S1190 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S1177 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S1192 a h) (n8t0_hint_cons (n8t0S0806 a h) (n8t0_hint_cons (n8t0S1193 a h) (n8t0_hint_cons (n8t0S0048 a h) (n8t0_hint_cons (n8t0S0073 a h) (n8t0_hint_cons (n8t0S0139 a h) (n8t0_hint_cons (n8t0S0163 a h) (n8t0_hint_cons (n8t0S0622 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S0844 a h) (n8t0_hint_cons (n8t0S0635 a h) (n8t0_hint_cons (n8t0S0826 a h) (n8t0_hint_cons (n8t0S0650 a h) (n8t0_hint_cons (n8t0S0804 a h) (n8t0_hint_cons (n8t0S0670 a h) (n8t0_hint_cons (n8t0S0785 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0726 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1194 n8t0H1194 n8t0Check1194 a hh2

def n8t0C1195 : Clause := [(137, false), (8, true), (7, true), (13, true), (12, true), (11, true), (10, true)]
def n8t0H1195 : List Clause := [n8t0C1175, n8t0C1177, n8t0C0690, n8t0C0709, n8t0C0728, n8t0C0747, n8t0C0637, n8t0C0652, n8t0C1173, n8t0C0767, n8t0C0669, n8t0C0745, n8t0C0688, n8t0C0726, n8t0C0707]
theorem n8t0Check1195 : check n8t0C1195 n8t0H1195 = true := by rfl
theorem n8t0S1195 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1195.eval a = true := by
  have hh : CNF.eval a n8t0H1195 = true :=
    (n8t0_hint_cons (n8t0S1175 a h) (n8t0_hint_cons (n8t0S1177 a h) (n8t0_hint_cons (n8t0S0690 a h) (n8t0_hint_cons (n8t0S0709 a h) (n8t0_hint_cons (n8t0S0728 a h) (n8t0_hint_cons (n8t0S0747 a h) (n8t0_hint_cons (n8t0S0637 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S1173 a h) (n8t0_hint_cons (n8t0S0767 a h) (n8t0_hint_cons (n8t0S0669 a h) (n8t0_hint_cons (n8t0S0745 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S0707 a h) (show CNF.eval a [] = true from rfl))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1195 n8t0H1195 n8t0Check1195 a hh2

def n8t0C1196 : Clause := [(61, false), (14, false)]
def n8t0H1196 : List Clause := [n8t0C1174, n8t0C0622, n8t0C0623, n8t0C0470, n8t0C0507, n8t0C0591, n8t0C0600, n8t0C0598, n8t0C0610]
theorem n8t0Check1196 : check n8t0C1196 n8t0H1196 = true := by rfl
theorem n8t0S1196 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1196.eval a = true := by
  have hh : CNF.eval a n8t0H1196 = true :=
    (n8t0_hint_cons (n8t0S1174 a h) (n8t0_hint_cons (n8t0S0622 a h) (n8t0_hint_cons (n8t0S0623 a h) (n8t0_hint_cons (n8t0S0470 a h) (n8t0_hint_cons (n8t0S0507 a h) (n8t0_hint_cons (n8t0S0591 a h) (n8t0_hint_cons (n8t0S0600 a h) (n8t0_hint_cons (n8t0S0598 a h) (n8t0_hint_cons (n8t0S0610 a h) (show CNF.eval a [] = true from rfl))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1196 n8t0H1196 n8t0Check1196 a hh2

def n8t0C1197 : Clause := [(126, true), (136, false), (8, true), (7, true), (13, true), (12, true), (11, true), (10, true)]
def n8t0H1197 : List Clause := [n8t0C0764, n8t0C0765, n8t0C0743, n8t0C0724, n8t0C0705, n8t0C0686, n8t0C1196, n8t0C0635, n8t0C0650, n8t0C0667, n8t0C0668, n8t0C0440, n8t0C0482, n8t0C0519, n8t0C0648, n8t0C0584, n8t0C0591, n8t0C0600, n8t0C0598, n8t0C0633, n8t0C0589, n8t0C0610, n8t0C0621, n8t0C0596, n8t0C0608]
theorem n8t0Check1197 : check n8t0C1197 n8t0H1197 = true := by rfl
theorem n8t0S1197 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1197.eval a = true := by
  have hh : CNF.eval a n8t0H1197 = true :=
    (n8t0_hint_cons (n8t0S0764 a h) (n8t0_hint_cons (n8t0S0765 a h) (n8t0_hint_cons (n8t0S0743 a h) (n8t0_hint_cons (n8t0S0724 a h) (n8t0_hint_cons (n8t0S0705 a h) (n8t0_hint_cons (n8t0S0686 a h) (n8t0_hint_cons (n8t0S1196 a h) (n8t0_hint_cons (n8t0S0635 a h) (n8t0_hint_cons (n8t0S0650 a h) (n8t0_hint_cons (n8t0S0667 a h) (n8t0_hint_cons (n8t0S0668 a h) (n8t0_hint_cons (n8t0S0440 a h) (n8t0_hint_cons (n8t0S0482 a h) (n8t0_hint_cons (n8t0S0519 a h) (n8t0_hint_cons (n8t0S0648 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0591 a h) (n8t0_hint_cons (n8t0S0600 a h) (n8t0_hint_cons (n8t0S0598 a h) (n8t0_hint_cons (n8t0S0633 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0610 a h) (n8t0_hint_cons (n8t0S0621 a h) (n8t0_hint_cons (n8t0S0596 a h) (n8t0_hint_cons (n8t0S0608 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1197 n8t0H1197 n8t0Check1197 a hh2

def n8t0C1198 : Clause := [(44, true), (48, false), (5, false)]
def n8t0H1198 : List Clause := [n8t0C0598, n8t0C0599, n8t0C0412, n8t0C0456, n8t0C0589, n8t0C0584]
theorem n8t0Check1198 : check n8t0C1198 n8t0H1198 = true := by rfl
theorem n8t0S1198 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1198.eval a = true := by
  have hh : CNF.eval a n8t0H1198 = true :=
    (n8t0_hint_cons (n8t0S0598 a h) (n8t0_hint_cons (n8t0S0599 a h) (n8t0_hint_cons (n8t0S0412 a h) (n8t0_hint_cons (n8t0S0456 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0584 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1198 n8t0H1198 n8t0Check1198 a hh2

def n8t0C1199 : Clause := [(48, false), (5, false)]
def n8t0H1199 : List Clause := [n8t0C1198, n8t0C0591, n8t0C0592, n8t0C0396, n8t0C0584]
theorem n8t0Check1199 : check n8t0C1199 n8t0H1199 = true := by rfl
theorem n8t0S1199 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1199.eval a = true := by
  have hh : CNF.eval a n8t0H1199 = true :=
    (n8t0_hint_cons (n8t0S1198 a h) (n8t0_hint_cons (n8t0S0591 a h) (n8t0_hint_cons (n8t0S0592 a h) (n8t0_hint_cons (n8t0S0396 a h) (n8t0_hint_cons (n8t0S0584 a h) (show CNF.eval a [] = true from rfl))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1199 n8t0H1199 n8t0Check1199 a hh2

def n8t0C1200 : Clause := [(49, true), (54, false)]
def n8t0H1200 : List Clause := [n8t0C0609, n8t0C0610, n8t0C1199]
theorem n8t0Check1200 : check n8t0C1200 n8t0H1200 = true := by rfl
theorem n8t0S1200 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1200.eval a = true := by
  have hh : CNF.eval a n8t0H1200 = true :=
    (n8t0_hint_cons (n8t0S0609 a h) (n8t0_hint_cons (n8t0S0610 a h) (n8t0_hint_cons (n8t0S1199 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1200 n8t0H1200 n8t0Check1200 a hh2

def n8t0C1201 : Clause := [(61, false)]
def n8t0H1201 : List Clause := [n8t0C1174, n8t0C0622, n8t0C0623, n8t0C1200, n8t0C0600, n8t0C0601, n8t0C0457, n8t0C0591]
theorem n8t0Check1201 : check n8t0C1201 n8t0H1201 = true := by rfl
theorem n8t0S1201 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1201.eval a = true := by
  have hh : CNF.eval a n8t0H1201 = true :=
    (n8t0_hint_cons (n8t0S1174 a h) (n8t0_hint_cons (n8t0S0622 a h) (n8t0_hint_cons (n8t0S0623 a h) (n8t0_hint_cons (n8t0S1200 a h) (n8t0_hint_cons (n8t0S0600 a h) (n8t0_hint_cons (n8t0S0601 a h) (n8t0_hint_cons (n8t0S0457 a h) (n8t0_hint_cons (n8t0S0591 a h) (show CNF.eval a [] = true from rfl)))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1201 n8t0H1201 n8t0Check1201 a hh2

def n8t0C1202 : Clause := [(69, false)]
def n8t0H1202 : List Clause := [n8t0C1201, n8t0C1175, n8t0C0638]
theorem n8t0Check1202 : check n8t0C1202 n8t0H1202 = true := by rfl
theorem n8t0S1202 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1202.eval a = true := by
  have hh : CNF.eval a n8t0H1202 = true :=
    (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S1175 a h) (n8t0_hint_cons (n8t0S0638 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1202 n8t0H1202 n8t0Check1202 a hh2

def n8t0C1203 : Clause := [(78, false)]
def n8t0H1203 : List Clause := [n8t0C1202, n8t0C1176, n8t0C0655]
theorem n8t0Check1203 : check n8t0C1203 n8t0H1203 = true := by rfl
theorem n8t0S1203 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1203.eval a = true := by
  have hh : CNF.eval a n8t0H1203 = true :=
    (n8t0_hint_cons (n8t0S1202 a h) (n8t0_hint_cons (n8t0S1176 a h) (n8t0_hint_cons (n8t0S0655 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1203 n8t0H1203 n8t0Check1203 a hh2

def n8t0C1204 : Clause := [(88, false)]
def n8t0H1204 : List Clause := [n8t0C1203, n8t0C1153, n8t0C0674]
theorem n8t0Check1204 : check n8t0C1204 n8t0H1204 = true := by rfl
theorem n8t0S1204 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1204.eval a = true := by
  have hh : CNF.eval a n8t0H1204 = true :=
    (n8t0_hint_cons (n8t0S1203 a h) (n8t0_hint_cons (n8t0S1153 a h) (n8t0_hint_cons (n8t0S0674 a h) (show CNF.eval a [] = true from rfl))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1204 n8t0H1204 n8t0Check1204 a hh2

def n8t0C1205 : Clause := [(49, false)]
def n8t0H1205 : List Clause := [n8t0C0600, n8t0C0601, n8t0C0591, n8t0C0592, n8t0C0395, n8t0C0584]
theorem n8t0Check1205 : check n8t0C1205 n8t0H1205 = true := by rfl
theorem n8t0S1205 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1205.eval a = true := by
  have hh : CNF.eval a n8t0H1205 = true :=
    (n8t0_hint_cons (n8t0S0600 a h) (n8t0_hint_cons (n8t0S0601 a h) (n8t0_hint_cons (n8t0S0591 a h) (n8t0_hint_cons (n8t0S0592 a h) (n8t0_hint_cons (n8t0S0395 a h) (n8t0_hint_cons (n8t0S0584 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1205 n8t0H1205 n8t0Check1205 a hh2

def n8t0C1206 : Clause := [(54, false)]
def n8t0H1206 : List Clause := [n8t0C1205, n8t0C1200]
theorem n8t0Check1206 : check n8t0C1206 n8t0H1206 = true := by rfl
theorem n8t0S1206 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1206.eval a = true := by
  have hh : CNF.eval a n8t0H1206 = true :=
    (n8t0_hint_cons (n8t0S1205 a h) (n8t0_hint_cons (n8t0S1200 a h) (show CNF.eval a [] = true from rfl)))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1206 n8t0H1206 n8t0Check1206 a hh2

def n8t0C1207 : Clause := [(44, false)]
def n8t0H1207 : List Clause := [n8t0C0591, n8t0C0592, n8t0C0584, n8t0C0585, n8t0C0326, n8t0C0579]
theorem n8t0Check1207 : check n8t0C1207 n8t0H1207 = true := by rfl
theorem n8t0S1207 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1207.eval a = true := by
  have hh : CNF.eval a n8t0H1207 = true :=
    (n8t0_hint_cons (n8t0S0591 a h) (n8t0_hint_cons (n8t0S0592 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0585 a h) (n8t0_hint_cons (n8t0S0326 a h) (n8t0_hint_cons (n8t0S0579 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1207 n8t0H1207 n8t0Check1207 a hh2

def n8t0C1208 : Clause := [(3, false), (43, false), (4, false)]
def n8t0H1208 : List Clause := [n8t0C0334, n8t0C0395, n8t0C0579, n8t0C0584, n8t0C0582, n8t0C0590]
theorem n8t0Check1208 : check n8t0C1208 n8t0H1208 = true := by rfl
theorem n8t0S1208 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1208.eval a = true := by
  have hh : CNF.eval a n8t0H1208 = true :=
    (n8t0_hint_cons (n8t0S0334 a h) (n8t0_hint_cons (n8t0S0395 a h) (n8t0_hint_cons (n8t0S0579 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0582 a h) (n8t0_hint_cons (n8t0S0590 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1208 n8t0H1208 n8t0Check1208 a hh2

def n8t0C1209 : Clause := [(43, false), (4, false)]
def n8t0H1209 : List Clause := [n8t0C1208, n8t0C0589, n8t0C0584, n8t0C0585, n8t0C0327, n8t0C0579]
theorem n8t0Check1209 : check n8t0C1209 n8t0H1209 = true := by rfl
theorem n8t0S1209 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1209.eval a = true := by
  have hh : CNF.eval a n8t0H1209 = true :=
    (n8t0_hint_cons (n8t0S1208 a h) (n8t0_hint_cons (n8t0S0589 a h) (n8t0_hint_cons (n8t0S0584 a h) (n8t0_hint_cons (n8t0S0585 a h) (n8t0_hint_cons (n8t0S0327 a h) (n8t0_hint_cons (n8t0S0579 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1209 n8t0H1209 n8t0Check1209 a hh2

def n8t0C1210 : Clause := [(48, false)]
def n8t0H1210 : List Clause := [n8t0C1207, n8t0C0598, n8t0C0599, n8t0C1209]
theorem n8t0Check1210 : check n8t0C1210 n8t0H1210 = true := by rfl
theorem n8t0S1210 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1210.eval a = true := by
  have hh : CNF.eval a n8t0H1210 = true :=
    (n8t0_hint_cons (n8t0S1207 a h) (n8t0_hint_cons (n8t0S0598 a h) (n8t0_hint_cons (n8t0S0599 a h) (n8t0_hint_cons (n8t0S1209 a h) (show CNF.eval a [] = true from rfl)))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1210 n8t0H1210 n8t0Check1210 a hh2

def n8t0C1214 : Clause := [(11, false), (199, false)]
def n8t0H1214 : List Clause := [n8t0C1187, n8t0C0109, n8t0C0110, n8t0C0865, n8t0C0884]
theorem n8t0Check1214 : check n8t0C1214 n8t0H1214 = true := by rfl
theorem n8t0S1214 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1214.eval a = true := by
  have hh : CNF.eval a n8t0H1214 = true :=
    (n8t0_hint_cons (n8t0S1187 a h) (n8t0_hint_cons (n8t0S0109 a h) (n8t0_hint_cons (n8t0S0110 a h) (n8t0_hint_cons (n8t0S0865 a h) (n8t0_hint_cons (n8t0S0884 a h) (show CNF.eval a [] = true from rfl))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1214 n8t0H1214 n8t0Check1214 a hh2

def n8t0C1215 : Clause := [(10, false), (199, false)]
def n8t0H1215 : List Clause := [n8t0C1187, n8t0C0099, n8t0C0100, n8t0C0865, n8t0C0884]
theorem n8t0Check1215 : check n8t0C1215 n8t0H1215 = true := by rfl
theorem n8t0S1215 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1215.eval a = true := by
  have hh : CNF.eval a n8t0H1215 = true :=
    (n8t0_hint_cons (n8t0S1187 a h) (n8t0_hint_cons (n8t0S0099 a h) (n8t0_hint_cons (n8t0S0100 a h) (n8t0_hint_cons (n8t0S0865 a h) (n8t0_hint_cons (n8t0S0884 a h) (show CNF.eval a [] = true from rfl))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1215 n8t0H1215 n8t0Check1215 a hh2

def n8t0C1219 : Clause := [(178, true), (199, false)]
def n8t0H1219 : List Clause := [n8t0C1187, n8t0C0866, n8t0C0884, n8t0C0885, n8t0C0176, n8t0C0863]
theorem n8t0Check1219 : check n8t0C1219 n8t0H1219 = true := by rfl
theorem n8t0S1219 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1219.eval a = true := by
  have hh : CNF.eval a n8t0H1219 = true :=
    (n8t0_hint_cons (n8t0S1187 a h) (n8t0_hint_cons (n8t0S0866 a h) (n8t0_hint_cons (n8t0S0884 a h) (n8t0_hint_cons (n8t0S0885 a h) (n8t0_hint_cons (n8t0S0176 a h) (n8t0_hint_cons (n8t0S0863 a h) (show CNF.eval a [] = true from rfl)))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1219 n8t0H1219 n8t0Check1219 a hh2

def n8t0C1220 : Clause := [(13, true), (12, true), (178, false), (10, true), (11, true)]
def n8t0H1220 : List Clause := [n8t0C1201, n8t0C1202, n8t0C1189, n8t0C1194, n8t0C1190, n8t0C0072, n8t0C0151, n8t0C0152, n8t0C0635, n8t0C0652, n8t0C1195, n8t0C0650, n8t0C0844, n8t0C0788, n8t0C0670, n8t0C0825, n8t0C0688, n8t0C0807, n8t0C0707, n8t0C0786, n8t0C0726, n8t0C1197, n8t0C0745]
theorem n8t0Check1220 : check n8t0C1220 n8t0H1220 = true := by rfl
theorem n8t0S1220 (a : Nat → Bool) (h : CNF.Sat a n8t0CoreCNF) :
    n8t0C1220.eval a = true := by
  have hh : CNF.eval a n8t0H1220 = true :=
    (n8t0_hint_cons (n8t0S1201 a h) (n8t0_hint_cons (n8t0S1202 a h) (n8t0_hint_cons (n8t0S1189 a h) (n8t0_hint_cons (n8t0S1194 a h) (n8t0_hint_cons (n8t0S1190 a h) (n8t0_hint_cons (n8t0S0072 a h) (n8t0_hint_cons (n8t0S0151 a h) (n8t0_hint_cons (n8t0S0152 a h) (n8t0_hint_cons (n8t0S0635 a h) (n8t0_hint_cons (n8t0S0652 a h) (n8t0_hint_cons (n8t0S1195 a h) (n8t0_hint_cons (n8t0S0650 a h) (n8t0_hint_cons (n8t0S0844 a h) (n8t0_hint_cons (n8t0S0788 a h) (n8t0_hint_cons (n8t0S0670 a h) (n8t0_hint_cons (n8t0S0825 a h) (n8t0_hint_cons (n8t0S0688 a h) (n8t0_hint_cons (n8t0S0807 a h) (n8t0_hint_cons (n8t0S0707 a h) (n8t0_hint_cons (n8t0S0786 a h) (n8t0_hint_cons (n8t0S0726 a h) (n8t0_hint_cons (n8t0S1197 a h) (n8t0_hint_cons (n8t0S0745 a h) (show CNF.eval a [] = true from rfl))))))))))))))))))))))))
  have hh2 := n8t0_hint_all hh
  exact checked_rup n8t0C1220 n8t0H1220 n8t0Check1220 a hh2

#print axioms n8t0S1220
end CampaignII.Berge.RUP
