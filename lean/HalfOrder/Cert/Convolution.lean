import HalfOrder.Cert.ConvolutionCore
import HalfOrder.Cert.DenseTriPoly

open scoped BigOperators

namespace HalfOrder.Cert

namespace DensePoly

/-- Horner evaluation equals the finite power sum with zero padding. -/
theorem evalList_getD {R : Type} [Zero R]
    (f : R → ℝ) (hf : f 0 = 0) (x : ℝ)
    (p : List R) (n : ℕ) (hn : p.length ≤ n) :
    evalList f x p = ∑ i ∈ Finset.range n, f ((p[i]?).getD 0) * x ^ i := by
  induction n generalizing p with
  | zero =>
      have hp : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
      simp [hp, evalList]
  | succ n ih =>
      cases p with
      | nil => simp [evalList, hf]
      | cons a p =>
          rw [Finset.sum_range_succ']
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            pow_zero, mul_one, evalList]
          rw [ih _ (Nat.le_of_succ_le_succ hn), Finset.mul_sum, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [pow_succ]
          ring

private theorem eval_productCoefficient_cons {R : Type} [Zero R] [Add R] [Mul R]
    (f : R → ℝ) (ha : ∀ a b, f (a+b) = f a + f b)
    (hm : ∀ a b, f (a*b) = f a * f b) (a : R) (p q : List R) (i : ℕ) :
    f (productCoefficient q (a::p) i) =
      f a * f ((q[i]?).getD 0) +
        (if i = 0 then 0 else f (productCoefficient q p (i-1))) := by
  cases i <;> simp [productCoefficient, ha, hm]

/-- Evaluating any zero-padded list of all product coefficients recovers the product. -/
theorem eval_productCoefficient {R : Type} [Zero R] [Add R] [Mul R]
    (f : R → ℝ) (hf : f 0 = 0) (ha : ∀ a b, f (a+b) = f a + f b)
    (hm : ∀ a b, f (a*b) = f a * f b)
    (x : ℝ) (p q : List R) (n : ℕ) (hn : p.length + q.length ≤ n+1) :
    (∑ k ∈ Finset.range n, f (productCoefficient q p k) * x^k) =
      evalList f x p * evalList f x q := by
  induction p generalizing n with
  | nil => simp [productCoefficient, hf, evalList]
  | cons a p ih =>
      cases n with
      | zero =>
          have hq : q = [] := List.length_eq_zero_iff.mp (by simp at hn; omega)
          simp [hq, evalList]
      | succ n =>
          have hq : q.length ≤ n+1 := by simp at hn; omega
          have hp : p.length + q.length ≤ n+1 := by simp at hn; omega
          simp_rw [eval_productCoefficient_cons f ha hm, add_mul]
          rw [Finset.sum_add_distrib]
          have hmain : (∑ i ∈ Finset.range (n+1), f a * f ((q[i]?).getD 0) * x^i) =
              f a * evalList f x q := by
            rw [evalList_getD f hf x q (n+1) hq, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            ring
          rw [hmain, Finset.sum_range_succ']
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_mul, add_zero, pow_succ]
          have hshift :
              (∑ k ∈ Finset.range n, f (productCoefficient q p k) * (x ^ k * x)) =
                (∑ k ∈ Finset.range n, f (productCoefficient q p k) * x ^ k) * x := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _
            ring
          rw [hshift, ih n hp, evalList]
          ring

end DensePoly

namespace DenseTriPoly

theorem productRowCheck_sound {p q r : DenseTriPoly} {k : ℕ} (h : productRowCheck p q r k = true)
    (y u : ℝ) :
    DenseBiPoly.eval₂ y u (DensePoly.productCoefficient q.coeffs p.coeffs k) =
      DenseBiPoly.eval₂ y u ((r.coeffs[k]?).getD 0) := by
  have h' := congrArg (DenseBiPoly.eval₂ y u) (of_decide_eq_true h)
  simpa only [DenseBiPoly.eval_normalize] using h'

theorem productRows_eval {p q r : DenseTriPoly} {n : ℕ}
    (hpq : p.coeffs.length + q.coeffs.length ≤ n+1) (hr : r.coeffs.length ≤ n)
    (hc : ∀ k < n, productRowCheck p q r k = true) (z y u : ℝ) :
    eval₃ z y u r = eval₃ z y u p * eval₃ z y u q := by
  have hz : DenseBiPoly.eval₂ y u 0 = 0 := by simp [DenseBiPoly.eval₂]
  unfold eval₃ DensePoly.eval
  rw [DensePoly.evalList_getD _ hz _ _ _ hr,
    ← DensePoly.eval_productCoefficient _ hz (DenseBiPoly.eval_add₂ _ _) (DenseBiPoly.eval_mul₂ _ _)
      _ _ _ _ hpq]
  apply Finset.sum_congr rfl
  intro k hk
  rw [productRowCheck_sound (hc _ (Finset.mem_range.mp hk))]

end DenseTriPoly
end HalfOrder.Cert

namespace HalfOrder.Cert.DenseTriPoly

theorem equalRows_eval {p q : DenseTriPoly} {n : ℕ}
    (hp : p.coeffs.length ≤ n) (hq : q.coeffs.length ≤ n)
    (hc : ∀ k < n, equalRowCheck p q k = true) (z y u : ℝ) :
    eval₃ z y u p = eval₃ z y u q := by
  have hz : DenseBiPoly.eval₂ y u 0 = 0 := by simp [DenseBiPoly.eval₂]
  unfold eval₃ DensePoly.eval
  rw [DensePoly.evalList_getD _ hz _ _ _ hp, DensePoly.evalList_getD _ hz _ _ _ hq]
  apply Finset.sum_congr rfl
  intro k hk
  have h := congrArg (DenseBiPoly.eval₂ y u) (of_decide_eq_true (hc k (Finset.mem_range.mp hk)))
  simp only [DenseBiPoly.eval_normalize] at h
  rw [h]

end HalfOrder.Cert.DenseTriPoly
