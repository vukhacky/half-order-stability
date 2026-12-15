import HalfOrder.Cert.QuadraticIntCore
import HalfOrder.Cert.Qsqrt2

namespace HalfOrder.Cert

namespace Zsqrt2

instance : One Zsqrt2 := ⟨1⟩

def toQsqrt2 (x : Zsqrt2) : Qsqrt2 := ⟨x.re, x.im⟩
noncomputable def eval (x : Zsqrt2) : ℝ := x.toQsqrt2.eval

@[simp] theorem eval_fromInt (a : ℤ) : (fromInt a).eval = (a : ℝ) := by
  simp [eval, toQsqrt2, fromInt, Qsqrt2.eval]

@[simp] theorem eval_zero : (0 : Zsqrt2).eval = 0 := by
  change (fromInt 0).eval = 0
  simp

@[simp] theorem eval_one : (1 : Zsqrt2).eval = 1 := by
  change (fromInt 1).eval = 1
  simp

@[simp] theorem eval_add (x y : Zsqrt2) : (x + y).eval = x.eval + y.eval := by
  rw [eval, eval, eval, ← Qsqrt2.eval_add]
  congr 1
  change (⟨(↑(x.re + y.re) : ℚ), ↑(x.im + y.im)⟩ : Qsqrt2) =
    ⟨↑x.re + ↑y.re, ↑x.im + ↑y.im⟩
  push_cast
  rfl

@[simp] theorem eval_sub (x y : Zsqrt2) : (x - y).eval = x.eval - y.eval := by
  rw [eval, eval, eval, ← Qsqrt2.eval_sub]
  congr 1
  change (⟨(↑(x.re - y.re) : ℚ), ↑(x.im - y.im)⟩ : Qsqrt2) =
    ⟨↑x.re + -↑y.re, ↑x.im + -↑y.im⟩
  push_cast
  simp only [sub_eq_add_neg]

@[simp] theorem eval_mul (x y : Zsqrt2) : (x * y).eval = x.eval * y.eval := by
  rw [eval, eval, eval, ← Qsqrt2.eval_mul]
  congr 1
  change (⟨(↑(x.re * y.re + 2 * x.im * y.im) : ℚ), ↑(x.re * y.im + x.im * y.re)⟩ : Qsqrt2) =
    ⟨↑x.re * ↑y.re + 2 * ↑x.im * ↑y.im, ↑x.re * ↑y.im + ↑x.im * ↑y.re⟩
  push_cast
  rfl

theorem checkPos_sound {x : Zsqrt2} (h : x.checkPos = true) : 0 < x.eval := by
  apply Qsqrt2.checkPos_sound
  have har : (0 : ℚ) ≤ (x.re : ℚ) ↔ 0 ≤ x.re := by norm_cast
  have hai : (0 : ℚ) ≤ (x.im : ℚ) ↔ 0 ≤ x.im := by norm_cast
  simp only [Qsqrt2.checkPos, toQsqrt2, har, hai]
  by_cases ha : 0 ≤ x.re <;> by_cases hb : 0 ≤ x.im
  all_goals simp [checkPos, ha, hb] at h ⊢ <;> exact_mod_cast h

end Zsqrt2

end HalfOrder.Cert
