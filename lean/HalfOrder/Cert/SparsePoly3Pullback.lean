import HalfOrder.Cert.SparsePoly3
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum

open scoped BigOperators

namespace HalfOrder.Cert.SparsePoly3

set_option Elab.async false

/-- Expand the complement of one coordinate with exact binomial coefficients. -/
def complementTerms (second : Bool) (term : Poly3Term) : SparsePoly3 :=
  let (i,j,k) := term.powers
  let degree := if second then j else i
  List.ofFn fun a : Fin (degree+1) =>
    let powers := if second then (i,a.val,k) else (a.val,j,k)
    ⟨powers,term.coefficient*(-1)^a.val*(degree.choose a.val : ℚ)⟩

private theorem complementTerms_sum (n : ℕ) (x : ℝ) :
    (∑ i : Fin (n+1), (-1 : ℝ)^i.val*(n.choose i.val : ℝ)*x^i.val) = (1-x)^n := by
  rw [show 1-x = -x+1 by ring,add_pow,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show -x=(-1)*x by ring,mul_pow,one_pow]
  ring

theorem eval_complementTerms (second : Bool) (t : Poly3Term) (x y z : ℝ) :
    eval (complementTerms second t) x y z =
      if second then t.eval x (1-y) z else t.eval (1-x) y z := by
  obtain ⟨⟨i,j,k⟩,c⟩ := t
  cases second
  · simp only [complementTerms, Bool.false_eq_true, if_false, eval, List.map_ofFn,
      List.sum_ofFn, Poly3Term.eval, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
      Rat.cast_natCast, Function.comp_apply, Fin.coe_cast]
    rw [← complementTerms_sum i x]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · simp only [complementTerms, if_true, eval, List.map_ofFn, List.sum_ofFn,
      Poly3Term.eval, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast,
      Function.comp_apply, Fin.coe_cast]
    rw [← complementTerms_sum j y]
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

def complement (second : Bool) (p : SparsePoly3) : SparsePoly3 :=
  p.foldl (fun acc term => addSorted (complementTerms second term) acc) []

theorem eval_complement (second : Bool) (p : SparsePoly3) (x y z : ℝ) :
    eval (complement second p) x y z =
      if second then eval p x (1-y) z else eval p (1-x) y z := by
  let u := if second then x else 1-x
  let v := if second then 1-y else y
  have h (p acc : SparsePoly3) :
      eval (p.foldl (fun a t => addSorted (complementTerms second t) a) acc) x y z =
      eval p u v z + eval acc x y z := by
    induction p generalizing acc with
    | nil => simp
    | cons t p ih =>
      rw [List.foldl_cons,ih,eval_addSorted,eval_complementTerms,eval_cons]
      cases second <;> simp [u,v,add_assoc,add_left_comm]
  cases second <;> simpa [complement,u,v] using h p []

def productChart (swap : Bool) (p : SparsePoly3) : SparsePoly3 :=
  add (p.map fun t =>
    let (i,j,k) := t.powers
    ⟨(i+j,if swap then i else j,k),t.coefficient⟩) []

theorem eval_productChart (swap : Bool) (p : SparsePoly3) (x y z : ℝ) :
    eval (productChart swap p) x y z = if swap then eval p (x*y) x z else eval p x (x*y) z := by
  simp only [productChart,eval_add,eval_nil,add_zero]
  induction p with
  | nil => simp
  | cons t p ih =>
    obtain ⟨⟨i,j,k⟩,c⟩ := t
    cases swap <;> simp only [List.map_cons,eval_cons,Poly3Term.eval,if_true,if_false,
      Bool.false_eq_true,pow_add,mul_pow] at ih ⊢ <;> rw [ih] <;> ring

/-- Independent sparse blocks can be transformed and checked before their sum is linked. -/
theorem eval_transform_of_chunks {transform : SparsePoly3 → SparsePoly3}
    {p q : SparsePoly3} {parts : List (SparsePoly3 × SparsePoly3)} {x y z u v w : ℝ}
    (htransform : ∀ s, eval (transform s) x y z = eval s u v w)
    (hcover : p = parts.flatMap Prod.fst)
    (hparts : parts.all (fun (s,t) => equal (transform s) t) = true)
    (hsum : equal (parts.foldl (fun acc row => addSorted row.2 acc) []) q = true) :
    eval q x y z = eval p u v w := by
  have hfold (xs : List (SparsePoly3 × SparsePoly3)) (acc : SparsePoly3)
      (hx : xs.all (fun (s,t) => equal (transform s) t) = true) :
      eval (xs.foldl (fun a row => addSorted row.2 a) acc) x y z =
        eval (xs.flatMap Prod.fst) u v w+eval acc x y z := by
    induction xs generalizing acc with
    | nil => simp
    | cons row xs ih =>
      rcases row with ⟨s,t⟩
      obtain ⟨ht,hs⟩ := Bool.and_eq_true_iff.mp hx
      rw [List.foldl_cons,ih _ hs,eval_addSorted,← equal_sound ht x y z,
        htransform,List.flatMap_cons,eval_append]
      ring
  rw [← equal_sound hsum x y z,hfold parts [] hparts,← hcover,eval_nil,add_zero]

def nonzeroTerms (p : SparsePoly3) : SparsePoly3 := p.filter fun t => !decide (t.coefficient = 0)

theorem eval_nonzeroTerms (p : SparsePoly3) (x y z : ℝ) : eval (nonzeroTerms p) x y z = eval p x y z := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    unfold nonzeroTerms at ih ⊢
    by_cases h : t.coefficient = 0
    · simp [h,eval_cons,Poly3Term.eval,ih]
    · simp [h,eval_cons,ih]

end HalfOrder.Cert.SparsePoly3
