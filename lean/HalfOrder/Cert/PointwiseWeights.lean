import HalfOrder.Cert.PointwiseWeightsCore
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace HalfOrder.Cert.PointwiseCore

local notation "CoreInt" => Banded.Core.Zsqrt2

private theorem sum_congr (n : ℕ) {f g : ℕ → CoreInt} (h : ∀ k < n, f k = g k) :
    sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

private theorem scale_zero (a : CoreInt) : Banded.Core.Zsqrt2.fromInt 0 * a = 0 := by
  change (⟨0 * a.re + 2 * 0 * a.im, 0 * a.im + 0 * a.re⟩ : CoreInt) = ⟨0, 0⟩
  simp

theorem elevated_weighted (n r d j : ℕ) (a : ℕ → CoreInt) :
    elevated n r d a j = weighted n (elevationWeight n r d j) a := by
  unfold elevated weighted
  apply sum_congr
  intro k _
  by_cases h : k ≤ j
  · simp [elevationWeight, h]
  · simp [elevationWeight, h, scale_zero]

theorem affine_weighted (n l d j : ℕ) (a : ℕ → CoreInt) :
    affine n l d a j = weighted n (affineWeight n l d j) a := by
  unfold affine weighted
  apply sum_congr
  intro k _
  by_cases h : j ≤ k
  · simp [affineWeight, h]
  · simp [affineWeight, h, scale_zero]

theorem weighted_congr (n : ℕ) {w w' : ℕ → ℕ} {a a' : ℕ → CoreInt}
    (hw : ∀ k < n+1, w k = w' k) (ha : ∀ k < n+1, a k = a' k) :
    weighted n w a = weighted n w' a' := by
  unfold weighted
  apply sum_congr
  intro k hk
  rw [hw k hk, ha k hk]

private theorem natSum_eq (n : ℕ) (a : ℕ → ℕ) :
    natSum n a = ∑ j ∈ Finset.range n, a j := by
  induction n with
  | zero => simp [natSum]
  | succ n ih => rw [natSum, ih, Finset.sum_range_succ]

private theorem sum_component (comp : CoreInt → ℤ) (hz : comp 0 = 0)
    (ha : ∀ p q, comp (p+q) = comp p + comp q) (n : ℕ) (a : ℕ → CoreInt) :
    comp (sum n a) = ∑ j ∈ Finset.range n, comp (a j) := by
  induction n with
  | zero => simp [sum, hz]
  | succ n ih => rw [sum, ha, ih, Finset.sum_range_succ]

private theorem weighted_component (comp : CoreInt → ℤ) (hz : comp 0 = 0)
    (ha : ∀ p q, comp (p+q) = comp p + comp q)
    (hm : ∀ (c : ℤ) p, comp (Banded.Core.Zsqrt2.fromInt c * p) = c * comp p)
    (n : ℕ) (w : ℕ → ℕ) (a : ℕ → CoreInt) :
    comp (weighted n w a) = ∑ j ∈ Finset.range (n+1), (w j : ℤ) * comp (a j) := by
  unfold weighted
  simp only [sum_component comp hz ha, hm, Int.ofNat_eq_coe]

private theorem interval_component (comp : CoreInt → ℤ) (hz : comp 0 = 0)
    (ha : ∀ p q, comp (p+q) = comp p + comp q)
    (hm : ∀ (c : ℤ) p, comp (Banded.Core.Zsqrt2.fromInt c * p) = c * comp p)
    (n l d i : ℕ) (a : ℕ → CoreInt) :
    comp (interval n l d a i) = comp (weighted n (intervalWeight n l d i) a) := by
  let wc := weighted_component comp hz ha hm
  simp only [interval, elevated_weighted, affine_weighted, wc, intervalWeight, natSum_eq,
    Int.ofNat_eq_coe, Nat.cast_sum, Nat.cast_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem interval_weighted (n l d i : ℕ) (a : ℕ → CoreInt) :
    interval n l d a i = weighted n (intervalWeight n l d i) a := by
  have hr := interval_component Banded.Core.Zsqrt2.re rfl (fun _ _ => rfl) (by
    intro c p
    change c * p.re + 2 * 0 * p.im = c * p.re
    simp) n l d i a
  have hi := interval_component Banded.Core.Zsqrt2.im rfl (fun _ _ => rfl) (by
    intro c p
    change c * p.im + 0 * p.re = c * p.im
    simp) n l d i a
  have h : ((interval n l d a i).re, (interval n l d a i).im) =
      ((weighted n (intervalWeight n l d i) a).re, (weighted n (intervalWeight n l d i) a).im) :=
    Prod.ext hr hi
  exact congrArg (fun t : ℤ × ℤ => (⟨t.1, t.2⟩ : CoreInt)) h

private theorem all_congr {α : Type} (l : List α) {f g : α → Bool}
    (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem checkWeightedLeaf_eq {nx ny lx dx ly dy : ℕ} {wx wy : ℕ → ℕ → ℕ}
    (hx : ∀ i < nx+1, ∀ k < nx+1, wx i k = intervalWeight nx lx dx i k)
    (hy : ∀ j < ny+1, ∀ k < ny+1, wy j k = intervalWeight ny ly dy j k)
    (a : Coefficients) :
    checkWeightedLeaf nx ny wx wy a = checkRectangleLeaf nx ny lx dx ly dy a := by
  unfold checkWeightedLeaf checkRectangleLeaf
  apply all_congr
  intro i hi
  apply all_congr
  intro j hj
  congr 1
  unfold weightedRectangle rectangle
  rw [interval_weighted]
  refine weighted_congr _ (hx _ (List.mem_range.mp hi)) fun k _ => ?_
  rw [interval_weighted]
  exact weighted_congr _ (hy _ (List.mem_range.mp hj)) (fun _ _ => rfl)

end HalfOrder.Cert.PointwiseCore
