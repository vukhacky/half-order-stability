import HalfOrder.Cert.DensePolyCore
import HalfOrder.Cert.QuadraticInt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped BigOperators

namespace HalfOrder.Cert

namespace DensePoly

instance {R : Type} [One R] : One (DensePoly R) := ⟨constant 1⟩

def indeterminate {R : Type} [Zero R] [One R] : DensePoly R := indeterminateCore

noncomputable def evalList {R : Type} (f : R → ℝ) (x : ℝ) : List R → ℝ
  | [] => 0
  | a :: p => f a + x * evalList f x p

noncomputable def eval {R : Type} (f : R → ℝ) (x : ℝ) (p : DensePoly R) : ℝ :=
  evalList f x p.coeffs

@[simp] theorem eval_zero {R : Type} (f : R → ℝ) (x : ℝ) :
    eval f x (0 : DensePoly R) = 0 := rfl

@[simp] theorem eval_constant {R : Type} (f : R → ℝ) (x : ℝ) (a : R) :
    eval f x (constant a) = f a := by
  simp [eval, constant, evalList]

@[simp] theorem eval_one {R : Type} [One R] (f : R → ℝ) (x : ℝ)
    (hf : f 1 = 1) : eval f x (1 : DensePoly R) = 1 := by
  change eval f x (constant 1) = 1
  rw [eval_constant, hf]

theorem eval_variableCore {R : Type} [Zero R] [OfNat R 1] (f : R → ℝ) (x : ℝ)
    (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) : eval f x (indeterminateCore : DensePoly R) = x := by
  simp [eval, indeterminateCore, evalList, hf₀, hf₁]

@[simp] theorem eval_variable {R : Type} [Zero R] [One R] (f : R → ℝ) (x : ℝ)
    (hf₀ : f 0 = 0) (hf₁ : f 1 = 1) : eval f x (indeterminate : DensePoly R) = x :=
  eval_variableCore f x hf₀ hf₁

private theorem eval_addList {R : Type} [Add R] (f : R → ℝ)
    (hf : ∀ a b, f (a + b) = f a + f b) (x : ℝ) (p q : List R) :
    evalList f x (addList p q) = evalList f x p + evalList f x q := by
  induction p generalizing q with
  | nil => simp [addList, evalList]
  | cons a p ih =>
    cases q with
    | nil => simp [addList, evalList]
    | cons b q =>
      simp only [addList, evalList, hf, ih q]
      ring

theorem eval_add {R : Type} [Add R] (f : R → ℝ)
    (hf : ∀ a b, f (a + b) = f a + f b) (x : ℝ) (p q : DensePoly R) :
    eval f x (p + q) = eval f x p + eval f x q :=
  eval_addList f hf x p.coeffs q.coeffs

private theorem eval_map_mul {R : Type} [Mul R] (f : R → ℝ)
    (hf : ∀ a b, f (a * b) = f a * f b) (x : ℝ) (a : R) (p : List R) :
    evalList f x (p.map (a * ·)) = f a * evalList f x p := by
  induction p with
  | nil => simp [evalList]
  | cons b p ih =>
    simp [evalList, hf, ih]
    ring

theorem eval_scale {R : Type} [Mul R] (f : R → ℝ)
    (hf : ∀ a b, f (a * b) = f a * f b) (x : ℝ) (a : R) (p : DensePoly R) :
    eval f x (scale a p) = f a * eval f x p :=
  eval_map_mul f hf x a p.coeffs

private theorem eval_mulList {R : Type} [Zero R] [Add R] [Mul R] (f : R → ℝ)
    (hf₀ : f 0 = 0) (hAdd : ∀ a b, f (a + b) = f a + f b)
    (hMul : ∀ a b, f (a * b) = f a * f b) (x : ℝ) (p q : List R) :
    evalList f x (mulList p q) = evalList f x p * evalList f x q := by
  induction p with
  | nil => simp [evalList, mulList]
  | cons a p ih =>
    rw [mulList, eval_addList f hAdd, eval_map_mul f hMul]
    simp only [evalList, hf₀, zero_add, ih]
    ring

theorem eval_mul {R : Type} [Zero R] [Add R] [Mul R] (f : R → ℝ)
    (hf₀ : f 0 = 0) (hAdd : ∀ a b, f (a + b) = f a + f b)
    (hMul : ∀ a b, f (a * b) = f a * f b) (x : ℝ) (p q : DensePoly R) :
    eval f x (p * q) = eval f x p * eval f x q :=
  eval_mulList f hf₀ hAdd hMul x p.coeffs q.coeffs

private theorem eval_trimList {R : Type} [Zero R] [DecidableEq R]
    (f : R → ℝ) (hf₀ : f 0 = 0) (x : ℝ) (p : List R) :
    evalList f x (trimList p) = evalList f x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    unfold trimList
    dsimp only
    split
    · rename_i h
      have hh := (Bool.and_eq_true _ _).mp h
      have hp : trimList p = [] := by
        cases hq : trimList p with
        | nil => rfl
        | cons a q =>
          have hbad := hh.1
          simp [hq] at hbad
      have ha : a = 0 := of_decide_eq_true hh.2
      simp only [evalList, ← ih, hp, ha, hf₀, mul_zero, zero_add]
    · rw [evalList, evalList, ih]

theorem eval_trim {R : Type} [Zero R] [DecidableEq R]
    (f : R → ℝ) (hf₀ : f 0 = 0) (x : ℝ) (p : DensePoly R) :
    eval f x p.trim = eval f x p := eval_trimList f hf₀ x p.coeffs

private theorem eval_mapList {R S : Type} (f : R → S) (g : S → ℝ) (x : ℝ) (p : List R) :
    evalList g x (p.map f) = evalList (fun a => g (f a)) x p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [evalList, ih]

theorem eval_map {R S : Type} (f : R → S) (g : S → ℝ) (x : ℝ) (p : DensePoly R) :
    eval g x (p.map f) = eval (fun a => g (f a)) x p :=
  eval_mapList f g x p.coeffs

private theorem evalList_append {R : Type} (f : R → ℝ) (x : ℝ) (p q : List R) :
    evalList f x (p ++ q) =
      evalList f x p + x ^ p.length * evalList f x q := by
  induction p with
  | nil => simp [evalList]
  | cons a p ih =>
    simp [evalList, ih, pow_succ]
    ring

theorem evalList_range {R : Type} (f : R → ℝ) (a : ℕ → R) (x : ℝ) (n : ℕ) :
    evalList f x ((List.range n).map a) = ∑ i ∈ Finset.range n, f (a i) * x ^ i := by
  induction n with
  | zero => simp [evalList]
  | succ n ih =>
    rw [List.range_succ, List.map_append, evalList_append, ih, Finset.sum_range_succ]
    simp [evalList, mul_comm]

end DensePoly

namespace DenseBiPoly
open DensePoly

noncomputable def eval₂ (u v : ℝ) (p : DenseBiPoly) : ℝ :=
  eval (eval Zsqrt2.eval v) u p

@[simp] theorem eval_c (u v : ℝ) (a : Zsqrt2) : eval₂ u v (c a) = a.eval := by
  simp [eval₂, c]

@[simp] theorem eval_x (u v : ℝ) : eval₂ u v x = u := by
  unfold eval₂ x
  apply eval_variableCore
  · simp
  · exact eval_one _ _ Zsqrt2.eval_one

@[simp] theorem eval_y (u v : ℝ) : eval₂ u v y = v := by
  unfold eval₂ y
  rw [eval_constant, eval_variableCore _ _ Zsqrt2.eval_zero Zsqrt2.eval_one]

@[simp] theorem eval_add₂ (u v : ℝ) (p q : DenseBiPoly) :
    eval₂ u v (p + q) = eval₂ u v p + eval₂ u v q :=
  eval_add _ (eval_add _ Zsqrt2.eval_add _) _ _ _

@[simp] theorem eval_mul₂ (u v : ℝ) (p q : DenseBiPoly) :
    eval₂ u v (p * q) = eval₂ u v p * eval₂ u v q :=
  eval_mul _ (eval_zero _ _) (eval_add _ Zsqrt2.eval_add _)
    (eval_mul _ Zsqrt2.eval_zero Zsqrt2.eval_add Zsqrt2.eval_mul _) _ _ _

theorem eval_normalize (u v : ℝ) (p : DenseBiPoly) : eval₂ u v p.normalize = eval₂ u v p := by
  unfold eval₂ normalize
  rw [eval_trim _ (eval_zero _ _), eval_map]
  simp only [eval_trim _ Zsqrt2.eval_zero]

end DenseBiPoly

end HalfOrder.Cert
