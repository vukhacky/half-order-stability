import HalfOrder.Cert.Matrix
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace HalfOrder.Cert

/-- A matrix polynomial of degree at most two. -/
noncomputable def quadraticMatrixEval {n : ℕ}
    (p : Fin 3 → Fin n → Fin n → ℝ) (t : ℝ) (i j : Fin n) : ℝ :=
  p 0 i j + t * p 1 i j + t ^ 2 * p 2 i j

/-- The coefficient of the local Bernstein expansion after multiplication by
`d²`, on the interval `[l/d, r/d]`. -/
noncomputable def quadraticIntervalControl {n : ℕ}
    (p : Fin 3 → Fin n → Fin n → ℝ) (l r d : ℝ)
    (k : Fin 3) (i j : Fin n) : ℝ :=
  if k = 0 then d ^ 2 * p 0 i j + d * l * p 1 i j + l ^ 2 * p 2 i j
  else if k = 1 then 2 * d ^ 2 * p 0 i j + d * (l + r) * p 1 i j + 2 * l * r * p 2 i j
  else d ^ 2 * p 0 i j + d * r * p 1 i j + r ^ 2 * p 2 i j

theorem quadraticIntervalControl_eval {n : ℕ}
    (p : Fin 3 → Fin n → Fin n → ℝ) (l r d t : ℝ) (hd : d ≠ 0)
    (i j : Fin n) :
    (∑ k, basis 2 k t * quadraticIntervalControl p l r d k i j) =
      d ^ 2 * quadraticMatrixEval p ((l * (1 - t) + r * t) / d) i j := by
  have h₂₁ : (2 : Fin 3) ≠ 1 := by decide
  norm_num [basis, quadraticIntervalControl, quadraticMatrixEval, Fin.sum_univ_succ, h₂₁]
  field_simp [hd]
  ring

/-- Local positivity from the three exactly checked coefficient matrices. -/
theorem quadraticMatrix_pos_on_interval {n : ℕ}
    {p q : Fin 3 → Fin n → Fin n → ℝ} {l r d t : ℝ} (hd : d ≠ 0)
    (scale : Fin 3 → ℝ) (hscale : ∀ k, 0 < scale k)
    (he : ∀ k i j, quadraticIntervalControl p l r d k i j = scale k * q k i j)
    (hp : ∀ k, PositiveDefinite (q k)) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    PositiveDefinite (quadraticMatrixEval p ((l * (1 - t) + r * t) / d)) := by
  have hctrl (k : Fin 3) : PositiveDefinite (quadraticIntervalControl p l r d k) := by
    intro z hz
    have heq : quadraticIntervalControl p l r d k = fun i j => scale k * q k i j :=
      funext fun i => funext fun j => he k i j
    rw [heq, quad_smul]
    exact mul_pos (hscale k) (hp k z hz)
  have hblend := homogeneous_matrix_pos _ hctrl ht₀ ht₁
  have heq :
      (fun i j => ∑ k, basis 2 k t * quadraticIntervalControl p l r d k i j) =
        fun i j => d ^ 2 * quadraticMatrixEval p ((l * (1 - t) + r * t) / d) i j :=
    funext fun i => funext fun j => quadraticIntervalControl_eval p l r d t hd i j
  rw [heq] at hblend
  intro z hz
  have hq := hblend z hz
  rw [quad_smul] at hq
  exact pos_of_mul_pos_right hq (sq_nonneg d)

end HalfOrder.Cert
