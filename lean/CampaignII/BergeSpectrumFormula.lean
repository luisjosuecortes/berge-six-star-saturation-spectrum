import Mathlib.Data.Nat.Choose.Basic

namespace CampaignII.Berge

/-- The upper-end condition, expressed using total degree defect D. -/
def SpectrumUpper (r D : ℕ) : Prop :=
  (r=0 ∧ (D=0 ∨ D=21 ∨ 27≤D)) ∨
  (r=1 ∧ (D=10 ∨ 19≤D)) ∨
  (r=2 ∧ (D=20 ∨ 26≤D)) ∨
  (r=3 ∧ (D=27 ∨ 33≤D)) ∨
  (r=4 ∧ 28≤D) ∨
  (r=5 ∧ (D=20 ∨ 26≤D))

def SpectrumLowException (n m : ℕ) : Prop :=
  (n=7 ∧ (m=8 ∨ m=9)) ∨ (n=8 ∧ m=10) ∨ (n=9 ∧ m=11)

/-- The explicit proposed spectrum for every order, including zero. -/
def SpectrumFormula (n m D : ℕ) : Prop :=
  (n≤6 ∧ m=n.choose 3) ∨
  (7≤n ∧ 5*n≤3*m+12 ∧ SpectrumUpper (n%6) D ∧
    ¬ SpectrumLowException n m)

def SpectrumOpenHigh (r D : ℕ) : Prop :=
  (r=2 ∧ D=23) ∨
  (r=3 ∧ (D=21 ∨ D=24 ∨ D=30)) ∨
  (r=4 ∧ (D=22 ∨ D=25)) ∨
  (r=5 ∧ D=23)

def SpectrumHighObligation (n m : ℕ) : Prop :=
  (n=8 ∧ m=19) ∨ (n=14 ∧ m=39) ∨
  (n=9 ∧ (m=20 ∨ m=22 ∨ m=23)) ∨
  (n=15 ∧ (m=40 ∨ m=42 ∨ m=43)) ∨
  (n=21 ∧ m=60) ∨
  (n=10 ∧ (m=25 ∨ m=26)) ∨
  (n=16 ∧ m=45) ∨
  (n=11 ∧ m=29)

def SpectrumObligation (n m : ℕ) : Prop :=
  SpectrumLowException n m ∨ SpectrumHighObligation n m


instance (r D : ℕ) : Decidable (SpectrumUpper r D) := by
  unfold SpectrumUpper
  infer_instance

instance (n m : ℕ) : Decidable (SpectrumLowException n m) := by
  unfold SpectrumLowException
  infer_instance

instance (n m D : ℕ) : Decidable (SpectrumFormula n m D) := by
  unfold SpectrumFormula
  infer_instance

end CampaignII.Berge
