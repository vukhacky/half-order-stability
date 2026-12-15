import HalfOrder.Cert.PointwiseCore
import HalfOrder.Cert.Rectangle

namespace HalfOrder.Cert.PointwiseCore

abbrev CoreInt := Banded.Core.Zsqrt2

def toMath (x : CoreInt) : Zsqrt2 := ⟨x.re, x.im⟩

@[simp] theorem toMath_zero : toMath 0 = 0 := rfl
@[simp] theorem toMath_add (a b : CoreInt) : toMath (a+b) = toMath a + toMath b := rfl
@[simp] theorem toMath_mul (a b : CoreInt) : toMath (a*b) = toMath a * toMath b := rfl
@[simp] theorem toMath_fromInt (a : ℤ) : toMath (Banded.Core.Zsqrt2.fromInt a) = Zsqrt2.fromInt a := rfl
@[simp] theorem toMath_checkPos (a : CoreInt) : (toMath a).checkPos = a.checkPos := rfl

private theorem factorial_eq (n : ℕ) : factorial n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [factorial, Nat.factorial_succ, ih]

theorem choose_eq (n k : ℕ) : choose n k = n.choose k := by
  unfold choose
  by_cases h : k ≤ n
  · simp only [h, if_true, factorial_eq, Nat.choose_eq_factorial_div_factorial h]
  · rw [if_neg h, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

theorem sum_toMath (n : ℕ) (a : ℕ → CoreInt) : toMath (sum n a) = zsum n (fun i => toMath (a i)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum, zsum, toMath_add, ih]

theorem elevated_toMath (n r d : ℕ) (a : ℕ → CoreInt) (j : ℕ) :
    toMath (elevated n r d a j) = elevatedControl n r d (fun k => toMath (a k)) j := by
  unfold elevated elevatedControl
  rw [sum_toMath]
  congr 1
  funext k
  split_ifs <;> simp [choose_eq]

theorem affine_toMath (n l d : ℕ) (a : ℕ → CoreInt) (j : ℕ) :
    toMath (affine n l d a j) = affinePowerCoeff n l 1 d (fun k => toMath (a k)) j := by
  unfold affine affinePowerCoeff
  rw [sum_toMath]
  congr 1
  funext k
  split_ifs <;> simp [choose_eq]

theorem interval_toMath (n l d : ℕ) (a : ℕ → CoreInt) (j : ℕ) :
    toMath (interval n l d a j) = intervalControl n l d (fun k => toMath (a k)) j := by
  simp only [interval, intervalControl, elevated_toMath, affine_toMath]

theorem rectangle_toMath (nx ny lx dx ly dy : ℕ) (a : Coefficients) (i j : ℕ) :
    toMath (rectangle nx ny lx dx ly dy a i j) =
      rectControls nx ny lx dx ly dy (fun i j => toMath (a i j)) i j := by
  simp only [rectangle, rectControls, interval_toMath]

theorem leaf_toMath (nx ny lx dx ly dy : ℕ) (a : Coefficients) :
    checkRectangleLeaf nx ny lx dx ly dy a =
      checkRectangle nx ny (fun i j => toMath (a i j)) .leaf lx dx ly dy := by
  simp only [checkRectangleLeaf, checkRectangle, checkRectCoefficients, ← rectangle_toMath,
    toMath_checkPos]

end HalfOrder.Cert.PointwiseCore
