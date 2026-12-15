import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace HalfOrder.Cert

/-- Exact arithmetic for numbers a + b√2, with a and b rational. -/
structure Qsqrt2 where
  re : ℚ
  im : ℚ
  deriving DecidableEq, Repr

namespace Qsqrt2

def ofRat (a : ℚ) : Qsqrt2 := ⟨a, 0⟩
def sqrtTwo : Qsqrt2 := ⟨0, 1⟩

instance : Add Qsqrt2 where add x y := ⟨x.re + y.re, x.im + y.im⟩
instance : Neg Qsqrt2 where neg x := ⟨-x.re, -x.im⟩
instance : Sub Qsqrt2 where sub x y := x + -y
instance : Mul Qsqrt2 where
  mul x y := ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩

noncomputable def eval (x : Qsqrt2) : ℝ := (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 2

@[simp] theorem eval_ofRat (x : ℚ) : (ofRat x).eval = (x : ℝ) := by
  simp [eval, ofRat]

@[simp] theorem eval_sqrtTwo : sqrtTwo.eval = Real.sqrt 2 := by
  simp [eval, sqrtTwo]

@[simp] theorem eval_add (x y : Qsqrt2) : (x + y).eval = x.eval + y.eval := by
  change (↑(x.re + y.re) : ℝ) + ↑(x.im + y.im) * Real.sqrt 2 = x.eval + y.eval
  push_cast
  unfold eval
  ring

@[simp] theorem eval_neg (x : Qsqrt2) : (-x).eval = -x.eval := by
  change (↑(-x.re) : ℝ) + ↑(-x.im) * Real.sqrt 2 = -x.eval
  push_cast
  unfold eval
  ring

@[simp] theorem eval_sub (x y : Qsqrt2) : (x - y).eval = x.eval - y.eval := by
  change (x + -y).eval = _
  rw [eval_add, eval_neg, sub_eq_add_neg]

@[simp] theorem eval_mul (x y : Qsqrt2) : (x * y).eval = x.eval * y.eval := by
  change (↑(x.re * y.re + 2 * x.im * y.im) : ℝ) +
    ↑(x.re * y.im + x.im * y.re) * Real.sqrt 2 = x.eval * y.eval
  push_cast
  unfold eval
  have hs : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  calc
    _ = ((x.re : ℝ) * (y.re : ℝ) +
          (Real.sqrt 2)^2 * (x.im : ℝ) * (y.im : ℝ)) +
        ((x.re : ℝ) * (y.im : ℝ) + (x.im : ℝ) * (y.re : ℝ)) * Real.sqrt 2 := by
          rw [hs]
    _ = _ := by ring

/-- Exact strict sign comparison using squared magnitudes when the signs differ. -/
def checkPos (x : Qsqrt2) : Bool :=
  if 0 ≤ x.re then
    if 0 ≤ x.im then decide (0 < x.re + x.im)
    else decide (2 * x.im ^ 2 < x.re ^ 2)
  else if 0 ≤ x.im then decide (x.re ^ 2 < 2 * x.im ^ 2)
  else false

theorem checkPos_iff (x : Qsqrt2) : checkPos x = true ↔ 0 < x.eval := by
  have hs : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsquare : ((x.im : ℝ) * Real.sqrt 2) ^ 2 = 2 * (x.im : ℝ) ^ 2 := by
    rw [mul_pow, hs2, mul_comm]
  by_cases ha : 0 ≤ x.re <;> by_cases hb : 0 ≤ x.im
  · have ha' : 0 ≤ (x.re : ℝ) := by exact_mod_cast ha
    have hb' : 0 ≤ (x.im : ℝ) := by exact_mod_cast hb
    simp only [checkPos, if_pos ha, if_pos hb, decide_eq_true_eq, eval]
    have hcast : 0 < x.re + x.im ↔ 0 < (x.re : ℝ) + (x.im : ℝ) := by
      constructor <;> intro h <;> exact_mod_cast h
    rw [hcast]
    constructor
    · intro h
      by_cases hpos : 0 < (x.re : ℝ)
      · exact add_pos_of_pos_of_nonneg hpos (mul_nonneg hb' hs.le)
      · have hi : 0 < (x.im : ℝ) := by linarith
        exact add_pos_of_nonneg_of_pos ha' (mul_pos hi hs)
    · intro h
      by_contra! hn
      have hzero : (x.im : ℝ) = 0 := by linarith
      rw [hzero, zero_mul, add_zero] at h
      linarith
  · have ha' : 0 ≤ (x.re : ℝ) := by exact_mod_cast ha
    have hb' : (x.im : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hb)
    simp only [checkPos, if_pos ha, if_neg hb, decide_eq_true_eq, eval]
    have hcast : 2 * x.im ^ 2 < x.re ^ 2 ↔ 2 * (x.im : ℝ) ^ 2 < (x.re : ℝ) ^ 2 := by
      constructor <;> intro h <;> exact_mod_cast h
    have hsq : (-((x.im : ℝ) * Real.sqrt 2)) ^ 2 = 2 * (x.im : ℝ) ^ 2 := by
      simpa using hsquare
    have hnonneg : 0 ≤ -((x.im : ℝ) * Real.sqrt 2) :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hb'.le hs.le)
    rw [hcast, ← hsq, sq_lt_sq₀ hnonneg ha']
    constructor <;> intro h <;> linarith
  · have ha' : (x.re : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge ha)
    have hb' : 0 ≤ (x.im : ℝ) := by exact_mod_cast hb
    simp only [checkPos, if_neg ha, if_pos hb, decide_eq_true_eq, eval]
    have hcast : x.re ^ 2 < 2 * x.im ^ 2 ↔ (x.re : ℝ) ^ 2 < 2 * (x.im : ℝ) ^ 2 := by
      constructor <;> intro h <;> exact_mod_cast h
    have hsq : (-(x.re : ℝ)) ^ 2 = (x.re : ℝ) ^ 2 := by ring
    rw [hcast, ← hsquare, ← hsq,
      sq_lt_sq₀ (neg_nonneg.mpr ha'.le) (mul_nonneg hb' hs.le)]
    constructor <;> intro h <;> linarith
  · have ha' : (x.re : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge ha)
    have hb' : (x.im : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge hb)
    have hn : ¬ 0 < x.eval := by
      unfold eval
      exact not_lt.mpr (add_nonpos ha'.le (mul_nonpos_of_nonpos_of_nonneg hb'.le hs.le))
    simp [checkPos, ha, hb, hn]

theorem checkPos_sound {x : Qsqrt2} (h : checkPos x = true) : 0 < x.eval :=
  (checkPos_iff x).mp h

def checkNonneg (x : Qsqrt2) : Bool := !(checkPos (-x))

theorem checkNonneg_sound {x : Qsqrt2} (h : checkNonneg x = true) : 0 ≤ x.eval := by
  by_contra! hneg
  have hpos : 0 < (-x).eval := by simpa only [eval_neg, neg_pos] using hneg
  have hcheck := (checkPos_iff (-x)).mpr hpos
  simp [checkNonneg, hcheck] at h

end Qsqrt2

end HalfOrder.Cert
