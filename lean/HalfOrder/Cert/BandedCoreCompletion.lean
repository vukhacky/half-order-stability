import HalfOrder.Cert.BandedCoreEval
import Mathlib.Tactic.FieldSimp

namespace HalfOrder.Cert.Banded.Core

noncomputable section

private def shift (d : Zsqrt2) (x : Sym2) (y : Rect2) (z w : ℝ × ℝ) : ℝ × ℝ :=
  let e := y.a.eval * w.1 + y.b.eval * w.2
  let f := y.c.eval * w.1 + y.d.eval * w.2
  ⟨z.1 + d.eval * (x.c.eval * e - x.b.eval * f) / (det2 x).eval,
   z.2 + d.eval * (x.a.eval * f - x.b.eval * e) / (det2 x).eval⟩

private theorem shift_zero (d : Zsqrt2) (x : Sym2) (y : Rect2) (z : ℝ × ℝ) :
    shift d x y z 0 = z := by
  ext <;> simp [shift]

private theorem scalar_completion (a b c d e f x y : ℝ) (hd : d ≠ 0)
    (hΔ : a * c - b * b ≠ 0) :
    quadratic a b c x y / d + 2 * (x * e + y * f) =
      quadratic a b c (x + d * (c * e - b * f) / (a * c - b * b))
          (y + d * (a * f - b * e) / (a * c - b * b)) / d -
        d * quadratic c (-b) a e f / (a * c - b * b) := by
  unfold quadratic
  field_simp [hd, hΔ]
  ring

private theorem square_completion (d : Zsqrt2) (x next : Sym2) (y : Rect2)
    (z w : ℝ × ℝ) (hd : d.eval ≠ 0) (hΔ : (det2 x).eval ≠ 0) :
    blockQuad x z / d.eval + 2 * blockPair y z w + blockQuad next w =
      blockQuad x (shift d x y z w) / d.eval +
        blockQuad (reduce2 d (det2 x) x y next) w / (det2 x).eval := by
  have hA : x.a.eval * x.c.eval - x.b.eval * x.b.eval ≠ 0 := by
    simpa only [det2_eval] using hΔ
  let e := y.a.eval * w.1 + y.b.eval * w.2
  let f := y.c.eval * w.1 + y.d.eval * w.2
  have hReduce :
      blockQuad (reduce2 d (det2 x) x y next) w / (det2 x).eval =
        blockQuad next w -
          d.eval * quadratic x.c.eval (-x.b.eval) x.a.eval e f / (det2 x).eval := by
    simp only [blockQuad, quadratic, reduce2, correction, det2_eval,
      Zsqrt2.eval_add, Zsqrt2.eval_sub, Zsqrt2.eval_mul, Zsqrt2.eval_fromInt, Int.cast_ofNat, e, f]
    field_simp [hA]
    ring
  have h := scalar_completion x.a.eval x.b.eval x.c.eval d.eval e f z.1 z.2 hd hA
  rw [hReduce]
  simp only [blockQuad, shift, blockPair, det2_eval]
  change quadratic x.a.eval x.b.eval x.c.eval z.1 z.2 / d.eval + 2 * (z.1 * e + z.2 * f) +
      blockQuad next w = _
  rw [h]
  simp only [blockQuad, e, f]
  ring

private theorem chain_completion (d : Zsqrt2) (x next : Sym2) (y : Rect2)
    (tail : List (Rect2 × Sym2)) (z : ℕ → ℝ × ℝ)
    (hd : d.eval ≠ 0) (hΔ : (det2 x).eval ≠ 0) :
    chainValue d x ((y, next) :: tail) z =
      blockQuad x (shift d x y (z 0) (z 1)) / d.eval +
        chainValue (det2 x) (reduce2 d (det2 x) x y next) tail (fun i => z (i + 1)) := by
  have h := square_completion d x next y (z 0) (z 1) hd hΔ
  cases tail with
  | nil => simpa only [chainValue, Zsqrt2.eval_one, div_one, zero_add] using h
  | cons head tail =>
    rcases head with ⟨y', next'⟩
    simp only [chainValue, Zsqrt2.eval_one, div_one, zero_add]
    linarith only [h]

theorem chain_of_tail {d : Zsqrt2} {x next : Sym2} {y : Rect2}
    {tail : List (Rect2 × Sym2)} {z : ℕ → ℝ × ℝ}
    (hd : 0 < d.eval) (ha : 0 < x.a.eval) (hΔ : 0 < (det2 x).eval)
    (ht : let f := chainValue (det2 x) (reduce2 d (det2 x) x y next) tail (fun i => z (i + 1))
      0 ≤ f ∧ ((∃ i ≤ tail.length, z (i + 1) ≠ 0) → 0 < f)) :
    0 ≤ chainValue d x ((y, next) :: tail) z ∧
      ((∃ i ≤ ((y, next) :: tail).length, z i ≠ 0) →
        0 < chainValue d x ((y, next) :: tail) z) := by
  have hweak : 0 ≤ blockQuad x (shift d x y (z 0) (z 1)) / d.eval :=
    div_nonneg (blockQuad_nonneg ha hΔ _) hd.le
  rw [chain_completion _ _ _ _ _ _ hd.ne' hΔ.ne']
  refine ⟨add_nonneg hweak ht.1, ?_⟩
  rintro ⟨i, hi, hz⟩
  cases i with
  | zero =>
    by_cases h1 : z 1 = 0
    · rw [h1, shift_zero]
      exact add_pos_of_pos_of_nonneg (div_pos (blockQuad_pos ha hΔ hz) hd) ht.1
    · exact add_pos_of_nonneg_of_pos hweak (ht.2 ⟨0, Nat.zero_le _, h1⟩)
  | succ i =>
    have hi' : i ≤ tail.length := by simpa only [List.length_cons, Nat.succ_le_succ_iff] using hi
    exact add_pos_of_nonneg_of_pos hweak (ht.2 ⟨i, hi', hz⟩)

end
end HalfOrder.Cert.Banded.Core
