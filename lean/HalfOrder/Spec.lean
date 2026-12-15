import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Data.Real.Sqrt

open scoped BigOperators

namespace HalfOrder

abbrev Cube (n : ℕ) := Fin n → Bool

noncomputable def avg {n : ℕ} (u : Cube n → ℝ) : ℝ :=
  (∑ x : Cube n, u x) / (2 : ℝ)^n

noncomputable def indicator {n : ℕ} (f : Cube n → Bool) (x : Cube n) : ℝ :=
  if f x then 1 else 0

noncomputable def kernel {n : ℕ} (p : ℝ) (x y : Cube n) : ℝ :=
  ∏ i : Fin n, if x i = y i then 1 - p else p

noncomputable def noise {n : ℕ} (p : ℝ) (u : Cube n → ℝ)
    (x : Cube n) : ℝ :=
  ∑ y : Cube n, kernel p x y * u y

def Balanced {n : ℕ} (f : Cube n → Bool) : Prop :=
  avg (indicator f) = 1 / 2

def SignedDictator {n : ℕ} (f : Cube n → Bool) : Prop :=
  ∃ i : Fin n, ∃ b : Bool, ∀ x : Cube n, f x = decide (x i = b)

noncomputable def dictatorValue (p : ℝ) : ℝ :=
  (Real.sqrt p + Real.sqrt (1 - p)) / 2

noncomputable def gap {n : ℕ} (p : ℝ) (f : Cube n → Bool) : ℝ :=
  avg (fun x => Real.sqrt (noise p (indicator f) x)) - dictatorValue p

def HalfOrderClaim : Prop :=
  ∀ (n : ℕ) (f : Cube n → Bool) (p : ℝ),
    0 < n → Balanced f → 0 ≤ p → p ≤ 1 / 2 →
    0 ≤ gap p f ∧
    ((0 < p ∧ p < 1 / 2) → (gap p f = 0 ↔ SignedDictator f)) ∧
    ((p = 0 ∨ p = 1 / 2) → gap p f = 0)


def StrictOn (a b : ℝ) : Prop :=
  ∀ (n : ℕ) (f : Cube n → Bool) (p : ℝ),
    0 < n → Balanced f → ¬ SignedDictator f →
    a ≤ p → p ≤ b → 0 < p → p < 1 / 2 → 0 < gap p f

def MiddleClaim : Prop := StrictOn (1 / 500) (1 / 20)
def ContactClaim : Prop := StrictOn (1 / 20) (1 / 2)
def NearClaim : Prop := StrictOn 0 ((4473 / 100000 : ℝ)^2)


noncomputable def flipProbability (ρ : ℝ) : ℝ := (1 - ρ) / 2

noncomputable def noiseRho {n : ℕ} (ρ : ℝ) (u : Cube n → ℝ) : Cube n → ℝ :=
  noise (flipProbability ρ) u

noncomputable def gapRho {n : ℕ} (ρ : ℝ) (f : Cube n → Bool) : ℝ :=
  gap (flipProbability ρ) f

/-- Theorem 1.1, with correlation as parameter. -/
def HalfOrderRhoClaim : Prop :=
  ∀ (n : ℕ) (f : Cube n → Bool) (ρ : ℝ),
    0 < n → Balanced f → 0 ≤ ρ → ρ ≤ 1 →
    0 ≤ gapRho ρ f ∧
    ((0 < ρ ∧ ρ < 1) → (gapRho ρ f = 0 ↔ SignedDictator f)) ∧
    ((ρ = 0 ∨ ρ = 1) → gapRho ρ f = 0)

end HalfOrder
