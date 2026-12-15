import HalfOrder.Cert.Matrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open scoped BigOperators

namespace HalfOrder.Cert

inductive IntervalTree where
  | leaf
  | split (left right : IntervalTree)

abbrev MatrixControls (n : ℕ) := Fin 3 → ZMatrix n

noncomputable def matrixBlend {n : ℕ} (m : MatrixControls n) (t : ℝ) :
    Fin n → Fin n → ℝ := fun i j => ∑ k, basis 2 k t * zeval (m k) i j

def leftControls {n : ℕ} (m : MatrixControls n) : MatrixControls n :=
  ![fun i j => Zsqrt2.fromInt 4 * m 0 i j,
    fun i j => Zsqrt2.fromInt 4 * m 0 i j + Zsqrt2.fromInt 2 * m 1 i j,
    fun i j => m 0 i j + m 1 i j + m 2 i j]

def rightControls {n : ℕ} (m : MatrixControls n) : MatrixControls n :=
  ![fun i j => m 0 i j + m 1 i j + m 2 i j,
    fun i j => Zsqrt2.fromInt 2 * m 1 i j + Zsqrt2.fromInt 4 * m 2 i j,
    fun i j => Zsqrt2.fromInt 4 * m 2 i j]

private theorem left_sym {n : ℕ} (m : MatrixControls n) (hm : ∀ k, Symmetric (zeval (m k))) :
    ∀ k, Symmetric (zeval (leftControls m k)) := by
  intro k i j
  have h (k : Fin 3) : (m k i j).eval = (m k j i).eval := hm k i j
  fin_cases k <;> simp only [leftControls, zeval, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ,
    Matrix.cons_val_succ', Zsqrt2.eval_mul, Zsqrt2.eval_fromInt, Zsqrt2.eval_add, h]

private theorem right_sym {n : ℕ} (m : MatrixControls n) (hm : ∀ k, Symmetric (zeval (m k))) :
    ∀ k, Symmetric (zeval (rightControls m k)) := by
  intro k i j
  have h (k : Fin 3) : (m k i j).eval = (m k j i).eval := hm k i j
  fin_cases k <;> simp only [rightControls, zeval, Matrix.cons_val_zero, Matrix.cons_val_zero', Matrix.cons_val_succ,
    Matrix.cons_val_succ', Zsqrt2.eval_mul, Zsqrt2.eval_fromInt, Zsqrt2.eval_add, h]

private theorem matrixBlend_left {n : ℕ} (m : MatrixControls n) (t : ℝ) :
    matrixBlend (leftControls m) t = fun i j => 4 * matrixBlend m (t / 2) i j := by
  funext i j
  norm_num [matrixBlend, leftControls, basis, Fin.sum_univ_succ, zeval]
  ring

private theorem matrixBlend_right {n : ℕ} (m : MatrixControls n) (t : ℝ) :
    matrixBlend (rightControls m) t = fun i j => 4 * matrixBlend m ((1 + t) / 2) i j := by
  funext i j
  norm_num [matrixBlend, rightControls, basis, Fin.sum_univ_succ, zeval]
  ring

def checkMatrixInterval {n : ℕ} : IntervalTree → MatrixControls n → Bool
  | .leaf, m => (List.ofFn m).all checkPD
  | .split left right, m =>
      checkMatrixInterval left (leftControls m) && checkMatrixInterval right (rightControls m)

private theorem positiveDefinite_of_four_smul {n : ℕ} (m : Fin n → Fin n → ℝ)
    (h : PositiveDefinite (fun i j => 4 * m i j)) : PositiveDefinite m := by
  intro x hx
  have hp := h x hx
  rw [quad_smul] at hp
  exact pos_of_mul_pos_right hp (by norm_num)

theorem checkMatrixInterval_sound {n : ℕ} (tree : IntervalTree) (m : MatrixControls n)
    (hm : ∀ k, Symmetric (zeval (m k))) (hc : checkMatrixInterval tree m = true)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) : PositiveDefinite (matrixBlend m t) := by
  induction tree generalizing m t with
  | leaf =>
    have h : (List.ofFn m).all checkPD = true := hc
    exact homogeneous_matrix_pos _ (fun k =>
      checkPD_sound (hm k) ((List.all_eq_true.mp h) _ (List.mem_ofFn.mpr ⟨k, rfl⟩))) ht₀ ht₁
  | split left right ihL ihR =>
    have h : (checkMatrixInterval left (leftControls m) &&
        checkMatrixInterval right (rightControls m)) = true := hc
    obtain ⟨hL, hR⟩ := (Bool.and_eq_true _ _).mp h
    apply positiveDefinite_of_four_smul
    by_cases h : t ≤ 1 / 2
    · have hp := ihL (leftControls m) (left_sym m hm) hL
        (show 0 ≤ 2 * t by linarith) (show 2 * t ≤ 1 by linarith)
      rwa [matrixBlend_left, show 2 * t / 2 = t by ring] at hp
    · have hp := ihR (rightControls m) (right_sym m hm) hR
        (show 0 ≤ 2 * t - 1 by linarith) (show 2 * t - 1 ≤ 1 by linarith)
      rwa [matrixBlend_right, show (1 + (2 * t - 1)) / 2 = t by ring] at hp

end HalfOrder.Cert
