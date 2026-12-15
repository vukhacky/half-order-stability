import HalfOrder.Cert.Bernstein
import HalfOrder.Cert.QuadraticInt
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace HalfOrder.Cert

/-- Quadratic form of a finite real matrix. -/
noncomputable def quad {n : ℕ} (m : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * m i j * x j

def Symmetric {n : ℕ} (m : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, m i j = m j i

def PositiveDefinite {n : ℕ} (m : Fin n → Fin n → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → 0 < quad m x

/-- Schur completion with the first pivot multiplied into the remaining block. -/
noncomputable def schur {n : ℕ} (m : Fin (n + 1) → Fin (n + 1) → ℝ) :
    Fin n → Fin n → ℝ :=
  fun i j => m 0 0 * m i.succ j.succ - m 0 i.succ * m 0 j.succ

private theorem quad_split {n : ℕ} {m : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hm : Symmetric m) (x : Fin (n + 1) → ℝ) :
    quad m x =
      m 0 0 * (x 0) ^ 2 + 2 * x 0 * (∑ j : Fin n, m 0 j.succ * x j.succ) +
        quad (fun i j : Fin n => m i.succ j.succ) (fun i => x i.succ) := by
  unfold quad
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ, Finset.sum_add_distrib]
  have h0 (i : Fin n) : x 0 * m 0 i.succ * x i.succ = x 0 * (m 0 i.succ * x i.succ) := by
    ring
  have h (i : Fin n) : x i.succ * m i.succ 0 * x 0 = x 0 * (m 0 i.succ * x i.succ) := by
    rw [hm i.succ 0]
    ring
  simp_rw [h0, h, ← Finset.mul_sum]
  ring

private theorem quad_schur {n : ℕ} (m : Fin (n + 1) → Fin (n + 1) → ℝ)
    (x : Fin (n + 1) → ℝ) :
    quad (schur m) (fun i => x i.succ) =
      m 0 0 * quad (fun i j : Fin n => m i.succ j.succ) (fun i => x i.succ) -
        (∑ i : Fin n, m 0 i.succ * x i.succ) ^ 2 := by
  unfold quad schur
  rw [sq, Finset.sum_mul_sum]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem schur_pos {n : ℕ} {m : Fin (n + 1) → Fin (n + 1) → ℝ}
    (hm : Symmetric m) (h00 : 0 < m 0 0) (hs : PositiveDefinite (schur m)) :
    PositiveDefinite m := by
  intro x hx
  by_cases ht : (fun i : Fin n => x i.succ) = 0
  · have hg (i : Fin n) : x i.succ = 0 := congrFun ht i
    have hx₀ : x 0 ≠ 0 := by
      intro hz
      apply hx
      funext i
      exact Fin.cases hz hg i
    rw [quad_split hm]
    simp only [hg, mul_zero, Finset.sum_const_zero, add_zero, quad]
    exact mul_pos h00 (sq_pos_of_ne_zero hx₀)
  · have hcomp :
        m 0 0 * quad m x =
          (m 0 0 * x 0 + ∑ j : Fin n, m 0 j.succ * x j.succ) ^ 2 +
            quad (schur m) (fun i => x i.succ) := by
      rw [quad_split hm, quad_schur]
      ring
    have hpos := add_pos_of_nonneg_of_pos
      (sq_nonneg (m 0 0 * x 0 + ∑ j : Fin n, m 0 j.succ * x j.succ)) (hs _ ht)
    rw [← hcomp] at hpos
    exact pos_of_mul_pos_right hpos h00.le

theorem quad_smul {n : ℕ} (m : Fin n → Fin n → ℝ) (a : ℝ) (x : Fin n → ℝ) :
    quad (fun i j => a * m i j) x = a * quad m x := by
  unfold quad
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- At every parameter at least one homogeneous Bernstein weight is strictly positive. -/
theorem homogeneous_matrix_pos {n k : ℕ}
    (m : Fin (n + 1) → Fin k → Fin k → ℝ) (hm : ∀ i, PositiveDefinite (m i))
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    PositiveDefinite (fun i j => ∑ l, basis n l t * m l i j) := by
  intro x hx
  have hid :
      quad (fun i j => ∑ l, basis n l t * m l i j) x =
        ∑ l, basis n l t * quad (m l) x := by
    unfold quad
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc
      ∑ i : Fin k, ∑ j : Fin k, ∑ l : Fin (n + 1), x i * (basis n l t * m l i j) * x j =
          ∑ i : Fin k, ∑ l : Fin (n + 1), ∑ j : Fin k, x i * (basis n l t * m l i j) * x j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l : Fin (n + 1), ∑ i : Fin k, ∑ j : Fin k, x i * (basis n l t * m l i j) * x j :=
        Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => ?_
        ring
  rw [hid]
  obtain ⟨l, hl⟩ := exists_basis_pos n ht₀ ht₁
  exact Finset.sum_pos' (fun i _ =>
    mul_nonneg (basis_nonneg n i ht₀ ht₁) (hm i x hx).le)
    ⟨l, Finset.mem_univ _, mul_pos hl (hm l x hx)⟩

/-- Materialize a finite function to share values between successive elimination steps. -/
def tabulate {n : ℕ} {α : Type} (f : Fin n → α) : Fin n → α :=
  let values := (List.ofFn f).toArray
  fun i => values[i.val]'(by simp [values])

@[simp] theorem tabulate_apply {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) :
    tabulate f i = f i := by
  simp [tabulate]

abbrev ZMatrix (n : ℕ) := Fin n → Fin n → Zsqrt2

noncomputable def zeval {n : ℕ} (m : ZMatrix n) : Fin n → Fin n → ℝ :=
  fun i j => (m i j).eval

def upperTriangle {n : ℕ} (m : ZMatrix n) : ZMatrix n :=
  fun i j => m (min i j) (max i j)

theorem upperTriangle_symmetric {n : ℕ} (m : ZMatrix n) :
    Symmetric (zeval (upperTriangle m)) := by
  intro i j
  unfold zeval upperTriangle
  rw [min_comm i j, max_comm i j]

def integerSchur {n : ℕ} (m : ZMatrix (n + 1)) (i j : Fin n) : Zsqrt2 :=
  m 0 0 * m i.succ j.succ - m 0 i.succ * m 0 j.succ

def reduceMatrix {n : ℕ} (p : Zsqrt2) (m : ZMatrix (n + 1)) : ZMatrix n :=
  tabulate fun i => tabulate fun j => (integerSchur m i j).quot p

def exactReduction {n : ℕ} (p : Zsqrt2) (m : ZMatrix (n + 1)) (next : ZMatrix n) : Bool :=
  (List.ofFn fun i : Fin n =>
    (List.ofFn fun j : Fin n => decide (p * next i j = integerSchur m i j)).all id).all id

theorem exactReduction_sound {n : ℕ} {p : Zsqrt2} {m : ZMatrix (n + 1)} {next : ZMatrix n}
    (h : exactReduction p m next = true) (i j : Fin n) :
    p.eval * zeval next i j = schur (zeval m) i j := by
  have hh := (List.all_eq_true.mp h) _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have he := (List.all_eq_true.mp hh) _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hhEval := congrArg Zsqrt2.eval (of_decide_eq_true he)
  simpa only [zeval, schur, integerSchur, Zsqrt2.eval_mul, Zsqrt2.eval_sub] using hhEval

/-- Fraction-free elimination. Every computed quotient is checked for exactness. -/
def checkPDRec : (n : ℕ) → Zsqrt2 → ZMatrix n → Bool
  | 0, _, _ => true
  | n + 1, prev, m =>
    let next := reduceMatrix prev m
    (m 0 0).checkPos && exactReduction prev m next && checkPDRec n (m 0 0) next

def checkPD {n : ℕ} (m : ZMatrix n) : Bool := checkPDRec n 1 m

theorem checkPDRec_sound {n : ℕ} {prev : Zsqrt2} {m : ZMatrix n}
    (hprev : 0 < prev.eval) (hs : Symmetric (zeval m)) (hc : checkPDRec n prev m = true) :
    PositiveDefinite (zeval m) := by
  induction n generalizing prev with
  | zero =>
    intro x hx
    exfalso
    apply hx
    funext i
    exact i.elim0
  | succ n ih =>
    let next := reduceMatrix prev m
    have h : ((m 0 0).checkPos && exactReduction prev m next &&
        checkPDRec n (m 0 0) next) = true := hc
    obtain ⟨hleft, hright⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨hpiv, hred⟩ := (Bool.and_eq_true _ _).mp hleft
    have h00 := Zsqrt2.checkPos_sound hpiv
    have hEq := exactReduction_sound hred
    have hsNext : Symmetric (zeval next) := by
      intro i j
      apply mul_left_cancel₀ hprev.ne'
      rw [hEq i j, hEq j i]
      unfold schur
      rw [hs i.succ j.succ, mul_comm (zeval m 0 j.succ)]
    have hp := ih h00 hsNext hright
    refine schur_pos hs h00 (fun x hx => ?_)
    have hfun : schur (zeval m) = fun i j => prev.eval * zeval next i j :=
      funext fun i => funext fun j => (hEq i j).symm
    rw [hfun, quad_smul]
    exact mul_pos hprev (hp x hx)

theorem checkPD_sound {n : ℕ} {m : ZMatrix n}
    (hs : Symmetric (zeval m)) (hc : checkPD m = true) : PositiveDefinite (zeval m) :=
  checkPDRec_sound (by simp) hs hc

/-- An optional fraction-free elimination trace supplied as exact data. -/
inductive EliminationTrace : ℕ → Type
  | done : EliminationTrace 0
  | step {n : ℕ} (next : ZMatrix n) (tail : EliminationTrace n) : EliminationTrace (n + 1)

def checkElimination : {n : ℕ} → Zsqrt2 → ZMatrix n → EliminationTrace n → Bool
  | _, _, _, .done => true
  | _, prev, m, .step next tail =>
    (m 0 0).checkPos && exactReduction prev m next && checkElimination (m 0 0) next tail

theorem checkElimination_sound {n : ℕ} (tr : EliminationTrace n) {prev : Zsqrt2}
    {m : ZMatrix n} (hprev : 0 < prev.eval) (hs : Symmetric (zeval m))
    (hc : checkElimination prev m tr = true) : PositiveDefinite (zeval m) := by
  induction tr generalizing prev with
  | done =>
    intro x hx
    exact False.elim (hx (funext fun i => i.elim0))
  | step next tail ih =>
    have h : ((m 0 0).checkPos && exactReduction prev m next &&
        checkElimination (m 0 0) next tail) = true := hc
    obtain ⟨hleft, hright⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨hpiv, hred⟩ := (Bool.and_eq_true _ _).mp hleft
    have h00 := Zsqrt2.checkPos_sound hpiv
    have hEq := exactReduction_sound hred
    have hsNext : Symmetric (zeval next) := by
      intro i j
      apply mul_left_cancel₀ hprev.ne'
      rw [hEq i j, hEq j i]
      unfold schur
      rw [hs i.succ j.succ, mul_comm (zeval m 0 j.succ)]
    have hp := ih h00 hsNext hright
    have hfun : schur (zeval m) = fun i j => prev.eval * zeval next i j :=
      funext fun i => funext fun j => (hEq i j).symm
    apply schur_pos hs h00
    rw [hfun]
    intro x hx
    rw [quad_smul]
    exact mul_pos hprev (hp x hx)

end HalfOrder.Cert
