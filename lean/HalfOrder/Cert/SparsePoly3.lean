import HalfOrder.Cert.SparsePoly3Core
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace HalfOrder.Cert

noncomputable def Poly3Term.eval (t : Poly3Term) (x y z : ℝ) : ℝ :=
  (t.coefficient : ℝ)*x^t.powers.1*y^t.powers.2.1*z^t.powers.2.2

namespace SparsePoly3

noncomputable def eval (p : SparsePoly3) (x y z : ℝ) : ℝ := (p.map (fun t => t.eval x y z)).sum

@[simp] theorem eval_nil (x y z : ℝ) : eval [] x y z = 0 := rfl

@[simp] theorem eval_cons (t : Poly3Term) (p : SparsePoly3) (x y z : ℝ) :
    eval (t::p) x y z = t.eval x y z+eval p x y z := rfl

@[simp] theorem eval_append (p q : SparsePoly3) (x y z : ℝ) :
    eval (p++q) x y z = eval p x y z+eval q x y z := by
  induction p with
  | nil => simp
  | cons t p ih => simp [ih,add_assoc]

private theorem eval_insert (t : Poly3Term) (p : SparsePoly3) (x y z : ℝ) :
    eval (insert t p) x y z = t.eval x y z+eval p x y z := by
  induction p with
  | nil =>
    unfold insert
    split_ifs with hc
    · simp [Poly3Term.eval,hc]
    · simp
  | cons u p ih =>
    unfold insert
    by_cases he : t.powers = u.powers
    · rw [if_pos he]
      by_cases hc : t.coefficient+u.coefficient=0
      · rw [if_pos hc]
        have hcast := congrArg (fun v : Rat => (v : ℝ)) hc
        simp only [Rat.cast_add,Rat.cast_zero] at hcast
        simp only [eval_cons,Poly3Term.eval,he]
        linarith only [congrArg (fun s : ℝ => s*x^u.powers.1*y^u.powers.2.1*z^u.powers.2.2) hcast]
      · rw [if_neg hc]
        simp only [eval_cons,Poly3Term.eval,Rat.cast_add,he]
        ring
    · rw [if_neg he]
      split_ifs with hkey hzero
      · simp only [eval_cons,Poly3Term.eval,hzero,Rat.cast_zero,zero_mul,zero_add]
      · rfl
      · rw [eval_cons,ih,eval_cons]
        ring

@[simp] theorem eval_add (p q : SparsePoly3) (x y z : ℝ) :
    eval (add p q) x y z = eval p x y z+eval q x y z := by
  induction p generalizing q with
  | nil => simp [add]
  | cons t p ih =>
    change eval (add p (insert t q)) x y z = _
    rw [ih,eval_insert,eval_cons]
    ring

@[simp] theorem eval_neg (p : SparsePoly3) (x y z : ℝ) :
    eval (neg p) x y z = -eval p x y z := by
  induction p with
  | nil => simp [neg]
  | cons t p ih =>
    change eval (⟨t.powers,-t.coefficient⟩::neg p) x y z = _
    simp only [eval_cons,ih,Poly3Term.eval,Rat.cast_neg]
    ring

private theorem eval_times_term (p q : Poly3Term) (x y z : ℝ) :
    (multiplyTerm p q).eval x y z = p.eval x y z*q.eval x y z := by
  simp only [multiplyTerm,Poly3Term.eval,Rat.cast_mul,pow_add]
  ring

private theorem eval_times_row (p : Poly3Term) (q : SparsePoly3) (x y z : ℝ) :
    eval (q.map (multiplyTerm p)) x y z = p.eval x y z*eval q x y z := by
  induction q with
  | nil => simp
  | cons t q ih => simp only [List.map_cons,eval_cons,eval_times_term,ih,mul_add]

@[simp] theorem eval_multiply (p q : SparsePoly3) (x y z : ℝ) :
    eval (multiply p q) x y z = eval p x y z*eval q x y z := by
  have h : eval (p.flatMap fun a => q.map (multiplyTerm a)) x y z = eval p x y z*eval q x y z := by
    induction p with
    | nil => simp
    | cons t p ih => simp only [List.flatMap_cons,eval_append,eval_times_row,ih,eval_cons,add_mul]
  simpa [multiply] using h

private theorem eval_mergeTerms (n : ℕ) (p q : SparsePoly3) (x y z : ℝ) :
    eval (mergeTerms n p q) x y z = eval p x y z+eval q x y z := by
  induction n generalizing p q with
  | zero => exact eval_append p q x y z
  | succ n ih =>
    cases p with
    | nil => simp [mergeTerms]
    | cons a p =>
      cases q with
      | nil => simp [mergeTerms]
      | cons b q =>
        simp only [mergeTerms]
        by_cases he : a.powers=b.powers
        · rw [if_pos he]
          by_cases hc : a.coefficient+b.coefficient=0
          · rw [if_pos hc,ih]
            have hcast := congrArg (fun v : Rat => (v : ℝ)) hc
            simp only [Rat.cast_add,Rat.cast_zero] at hcast
            simp only [eval_cons,Poly3Term.eval,he]
            linarith only [congrArg (fun s : ℝ => s*x^b.powers.1*y^b.powers.2.1*z^b.powers.2.2) hcast]
          · rw [if_neg hc,eval_cons,ih]
            simp only [eval_cons,Poly3Term.eval,he,Rat.cast_add]
            ring
        · rw [if_neg he]
          split_ifs <;> rw [eval_cons,ih] <;> simp only [eval_cons] <;> ring

@[simp] theorem eval_addSorted (p q : SparsePoly3) (x y z : ℝ) :
    eval (addSorted p q) x y z = eval p x y z+eval q x y z :=
  eval_mergeTerms _ p q x y z

@[simp] theorem eval_multiplySorted (p q : SparsePoly3) (x y z : ℝ) :
    eval (multiplySorted p q) x y z = eval p x y z*eval q x y z := by
  have h (p a : SparsePoly3) :
      eval (p.foldl (fun acc t => addSorted (q.map (multiplyTerm t)) acc) a) x y z =
        eval p x y z*eval q x y z+eval a x y z := by
    induction p generalizing a with
    | nil => simp
    | cons t p ih =>
      rw [List.foldl_cons,ih,eval_addSorted,eval_cons,eval_times_row]
      ring
  simpa [multiplySorted] using h p []

@[simp] theorem eval_constant (r : Rat) (x y z : ℝ) : eval (constant r) x y z = (r : ℝ) := by
  rw [constant,eval_insert,eval_nil]
  simp [Poly3Term.eval]

@[simp] theorem eval_varX (x y z : ℝ) : eval varX x y z = x := by simp [varX,Poly3Term.eval]
@[simp] theorem eval_varY (x y z : ℝ) : eval varY x y z = y := by simp [varY,Poly3Term.eval]
@[simp] theorem eval_varZ (x y z : ℝ) : eval varZ x y z = z := by simp [varZ,Poly3Term.eval]

@[simp] theorem eval_scaleShiftY (f : Rat) (degree : ℕ) (p : SparsePoly3) (x y z : ℝ) :
    eval (scaleShiftY f degree p) x y z = (f : ℝ)*y^degree*eval p x y z := by
  induction p with
  | nil => simp [scaleShiftY]
  | cons a p ih =>
    unfold scaleShiftY at ih ⊢
    rw [List.filterMap_cons]
    split_ifs with hz
    · simp only [eval_cons,Poly3Term.eval,hz,Rat.cast_zero,zero_mul,zero_add,ih]
    · simp only [eval_cons,Poly3Term.eval,Rat.cast_mul,pow_add,ih]
      ring

theorem equal_sound {p q : SparsePoly3} (h : equal p q = true) (x y z : ℝ) : eval p x y z = eval q x y z := by
  have he : p=q := of_decide_eq_true h
  rw [he]

/-- A product can be checked in chunks of its left factor. The final sum
uses only the already checked product coefficients. -/
theorem eval_multiplySorted_of_chunks {p q r : SparsePoly3} {pieces : List (SparsePoly3 × SparsePoly3)}
    (hinput : p = pieces.flatMap Prod.fst)
    (hpieces : pieces.all (fun (source,product) => equal (multiplySorted source q) product) = true)
    (hsum : equal (pieces.foldl (fun acc row => addSorted row.2 acc) []) r = true)
    (x y z : ℝ) : eval (multiplySorted p q) x y z = eval r x y z := by
  have hfold (rows : List (SparsePoly3 × SparsePoly3)) (acc : SparsePoly3)
      (hrows : rows.all (fun (source,product) => equal (multiplySorted source q) product) = true) :
      eval (rows.foldl (fun acc row => addSorted row.2 acc) acc) x y z =
        eval (rows.flatMap Prod.fst) x y z*eval q x y z+eval acc x y z := by
    induction rows generalizing acc with
    | nil => simp
    | cons first rest ih =>
      rcases first with ⟨a,b⟩
      obtain ⟨ha,hr⟩ := Bool.and_eq_true_iff.mp hrows
      have hv := (equal_sound ha x y z).symm
      rw [List.foldl_cons,ih _ hr,eval_addSorted,hv,eval_multiplySorted,List.flatMap_cons,eval_append]
      ring
  have h := hfold pieces [] hpieces
  rw [← hinput,eval_nil,add_zero,← eval_multiplySorted] at h
  exact h.symm.trans (equal_sound hsum x y z)

end SparsePoly3

end HalfOrder.Cert
