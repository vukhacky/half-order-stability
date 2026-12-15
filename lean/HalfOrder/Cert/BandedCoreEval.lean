import HalfOrder.Cert.BandedCore
import HalfOrder.Cert.QuadraticInt

namespace HalfOrder.Cert.Banded.Core

noncomputable section

namespace Zsqrt2

private def toMath (x : Zsqrt2) : HalfOrder.Cert.Zsqrt2 := ⟨x.re, x.im⟩

def eval (x : Zsqrt2) : ℝ := x.toMath.eval

@[simp] theorem eval_zero : (0 : Zsqrt2).eval = 0 :=
  HalfOrder.Cert.Zsqrt2.eval_zero

@[simp] theorem eval_one : (1 : Zsqrt2).eval = 1 :=
  HalfOrder.Cert.Zsqrt2.eval_one

@[simp] theorem eval_fromInt (a : Int) : (fromInt a).eval = (a : ℝ) :=
  HalfOrder.Cert.Zsqrt2.eval_fromInt a

@[simp] theorem eval_add (x y : Zsqrt2) : (x + y).eval = x.eval + y.eval :=
  HalfOrder.Cert.Zsqrt2.eval_add x.toMath y.toMath

@[simp] theorem eval_sub (x y : Zsqrt2) : (x - y).eval = x.eval - y.eval :=
  HalfOrder.Cert.Zsqrt2.eval_sub x.toMath y.toMath

@[simp] theorem eval_mul (x y : Zsqrt2) : (x * y).eval = x.eval * y.eval :=
  HalfOrder.Cert.Zsqrt2.eval_mul x.toMath y.toMath

theorem checkPos_sound {x : Zsqrt2} (h : x.checkPos = true) : 0 < x.eval :=
  HalfOrder.Cert.Zsqrt2.checkPos_sound (x := x.toMath) h

end Zsqrt2

def quadratic (a b c x y : ℝ) : ℝ := a * x ^ 2 + 2 * b * x * y + c * y ^ 2


def blockQuad (m : Sym2) (z : ℝ × ℝ) : ℝ :=
  quadratic m.a.eval m.b.eval m.c.eval z.1 z.2

def blockPair (m : Rect2) (x z : ℝ × ℝ) : ℝ :=
  x.1 * (m.a.eval * z.1 + m.b.eval * z.2) +
    x.2 * (m.c.eval * z.1 + m.d.eval * z.2)

def chainValue : Zsqrt2 → Sym2 → List (Rect2 × Sym2) → (ℕ → ℝ × ℝ) → ℝ
  | d, x, [], z => blockQuad x (z 0) / d.eval
  | d, x, (y, next) :: tail, z =>
      blockQuad x (z 0) / d.eval + 2 * blockPair y (z 0) (z 1) +
        chainValue 1 next tail (fun j => z (j + 1))

theorem det2_eval (x : Sym2) :
    (det2 x).eval = x.a.eval * x.c.eval - x.b.eval * x.b.eval := by
  simp [det2]

theorem blockQuad_pos {x : Sym2} (ha : 0 < x.a.eval) (hd : 0 < (det2 x).eval)
    {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < blockQuad x z := by
  by_cases h₂ : z.2 = 0
  · have h₁ : z.1 ≠ 0 := fun h₁ => hz (Prod.ext h₁ h₂)
    simpa [blockQuad, quadratic, h₂] using mul_pos ha (sq_pos_of_ne_zero h₁)
  · have hp := add_pos_of_nonneg_of_pos
      (sq_nonneg (x.a.eval * z.1 + x.b.eval * z.2)) (mul_pos hd (sq_pos_of_ne_zero h₂))
    have heq : x.a.eval * blockQuad x z =
        (x.a.eval * z.1 + x.b.eval * z.2) ^ 2 + (det2 x).eval * z.2 ^ 2 := by
      simp only [det2_eval, blockQuad, quadratic]
      ring
    rw [← heq] at hp
    exact pos_of_mul_pos_right hp ha.le

theorem blockQuad_nonneg {x : Sym2} (ha : 0 < x.a.eval) (hd : 0 < (det2 x).eval)
    (z : ℝ × ℝ) : 0 ≤ blockQuad x z := by
  by_cases hz : z = 0
  · simp [hz, blockQuad, quadratic]
  · exact (blockQuad_pos ha hd hz).le

end
end HalfOrder.Cert.Banded.Core
