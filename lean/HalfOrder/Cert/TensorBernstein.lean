import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace HalfOrder.Cert

set_option Elab.async false

private noncomputable def weightedEval (n : ℕ) (f weights : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), f i*weights i

private noncomputable def bernsteinWeight (n : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  x^i*(1-x)^(n-i)

private def elevationWord (n i k : ℕ) : ℤ :=
  if k ≤ i then ((n-k).choose (i-k) : ℤ) else 0

private def elevateInt (n : ℕ) (f : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n+1), f k*elevationWord n i k

private noncomputable def elevateReal (n : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  weightedEval n f (fun k => elevationWord n i k)

private theorem elevateInt_cast (n : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    (elevateInt n f i : ℝ) = elevateReal n (fun k => (f k : ℝ)) i := by
  simp only [elevateInt,elevateReal,weightedEval,Int.cast_sum,Int.cast_mul]

private theorem weightedEval_comm (n m : ℕ) (f : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) :
    weightedEval n (fun i => weightedEval m (f i) y) x =
      weightedEval m (fun j => weightedEval n (fun i => f i j) x) y := by
  unfold weightedEval
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring

private theorem weightedEval_rotate (n m l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (x y z : ℕ → ℝ) :
    weightedEval n (fun i => weightedEval m (fun j => weightedEval l (f i j) z) y) x =
      weightedEval m (fun j => weightedEval l (fun k => weightedEval n (fun i => f i j k) x) z) y := by
  rw [weightedEval_comm]
  congr 1
  funext j
  exact weightedEval_comm n l (fun i k => f i j k) x z

private theorem tensor_reproduce_monomial {n k : ℕ} (hk : k ≤ n) (t : ℝ) :
    (∑ j ∈ Finset.range (n + 1),
      (if k ≤ j then ((n - k).choose (j - k) : ℝ) else 0) *
        t ^ j * (1 - t) ^ (n - j)) = t ^ k := by
  have hlen : n + 1 = k + (n - k + 1) := by omega
  conv_lhs =>
    congr
    · rw [hlen]
    · skip
  rw [Finset.sum_range_add]
  have hzero : (∑ j ∈ Finset.range k,
      (if k ≤ j then ((n - k).choose (j - k) : ℝ) else 0) *
        t ^ j * (1 - t) ^ (n - j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [not_le.mpr (Finset.mem_range.mp hj)]
  rw [hzero, zero_add]
  calc
    _ = ∑ j ∈ Finset.range (n - k + 1),
        t ^ k * (t ^ j * (1 - t) ^ (n - k - j) * ((n - k).choose j : ℝ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [if_pos (by omega), show k + j - k = j by omega,
        show n - (k + j) = n - k - j by omega, pow_add]
      ring
    _ = _ := by rw [← Finset.mul_sum, ← add_pow]; simp

private theorem weightedEval_elevate (n : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    weightedEval n (elevateReal n f) (bernsteinWeight n x) = weightedEval n f (fun k => x^k) := by
  unfold elevateReal weightedEval
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  rw [← tensor_reproduce_monomial hkn x,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : k ≤ j <;> simp [elevationWord,bernsteinWeight,h] <;> ring

def tensorBernsteinControl (n m l : ℕ) (c : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ) : ℤ :=
  elevateInt n (fun a => elevateInt m (fun b => elevateInt l (c a b) k) j) i

def tensorBernsteinPositive (n m l : ℕ) (c : ℕ → ℕ → ℕ → ℤ) : Bool :=
  decide (∀ (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (l+1)),
    0 < tensorBernsteinControl n m l c i j k)

def tensorBernsteinNonnegative (n m l : ℕ) (c : ℕ → ℕ → ℕ → ℤ) : Bool :=
  decide (∀ (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (l+1)),
    0 ≤ tensorBernsteinControl n m l c i j k)

/-- Check the intermediate elevation along the last coordinate. -/
def checkTensorElevationZ (n m l : ℕ) (c cz : ℕ → ℕ → ℕ → ℤ) : Bool :=
  decide (∀ (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (l+1)), cz i j k = elevateInt l (c i j) k)

/-- Check the next elevation while reusing the checked last-coordinate tensor. -/
def checkTensorElevationY (n m l : ℕ) (cz czy : ℕ → ℕ → ℕ → ℤ) : Bool :=
  decide (∀ (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (l+1)),
    czy i j k = elevateInt m (fun b => cz i b k) j)

def checkTensorElevationXPositive (n m l : ℕ) (czy : ℕ → ℕ → ℕ → ℤ) : Bool :=
  decide (∀ (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (l+1)),
    0 < elevateInt n (fun a => czy a j k) i)

/-- Two intermediate integer tensors cut the cost of exact positivity checks
by reusing the checked results of the first two coordinate elevations. -/
theorem tensorBernsteinPositive_of_elevations {n m l : ℕ} {c cz czy : ℕ → ℕ → ℕ → ℤ}
    (hz : checkTensorElevationZ n m l c cz = true) (hy : checkTensorElevationY n m l cz czy = true)
    (hx : checkTensorElevationXPositive n m l czy = true) : tensorBernsteinPositive n m l c = true := by
  have hZ := of_decide_eq_true hz
  have hY := of_decide_eq_true hy
  have hX := of_decide_eq_true hx
  apply decide_eq_true
  intro i j k
  have e : tensorBernsteinControl n m l c i j k = elevateInt n (fun a => czy a j k) i := by
    unfold tensorBernsteinControl
    unfold elevateInt
    refine Finset.sum_congr rfl (fun a ha => congrArg (fun t : ℤ => t*elevationWord n i a) ?_)
    have h := hY ⟨a,Finset.mem_range.mp ha⟩ j k
    change czy a j k = elevateInt m (fun b => cz a b k) j at h
    change elevateInt m (fun b => elevateInt l (c a b) k) j = czy a j k
    rw [h]
    unfold elevateInt
    refine Finset.sum_congr rfl (fun b hb => congrArg (fun t : ℤ => t*elevationWord m j b) ?_)
    exact (hZ ⟨a,Finset.mem_range.mp ha⟩ ⟨b,Finset.mem_range.mp hb⟩ k).symm
  rw [e]
  exact hX i j k

noncomputable def tensorPowerEval (n m l : ℕ) (c : ℕ → ℕ → ℕ → ℤ) (x y z : ℝ) : ℝ :=
  weightedEval n (fun i => weightedEval m (fun j => weightedEval l (fun k => (c i j k : ℝ)) (z^·))
    (y^·)) (x^·)

noncomputable def tensorLineEval (l : ℕ) (c : ℕ → ℤ) (z : ℝ) : ℝ :=
  weightedEval l (fun k => (c k : ℝ)) (z^·)

noncomputable def tensorPlaneEval (m l : ℕ) (c : ℕ → ℕ → ℤ) (y z : ℝ) : ℝ :=
  weightedEval m (fun j => tensorLineEval l (c j) z) (y^·)

theorem tensorLineEval_sum (l : ℕ) (c : ℕ → ℤ) (z : ℝ) :
    tensorLineEval l c z = ∑ k ∈ Finset.range (l+1), (c k : ℝ)*z^k := rfl

theorem tensorPlaneEval_sum (m l : ℕ) (c : ℕ → ℕ → ℤ) (y z : ℝ) :
    tensorPlaneEval m l c y z = ∑ j ∈ Finset.range (m+1), tensorLineEval l (c j) z*y^j := rfl

theorem tensorPowerEval_sum_planes (n m l : ℕ) (c : ℕ → ℕ → ℕ → ℤ) (x y z : ℝ) :
    tensorPowerEval n m l c x y z = ∑ i ∈ Finset.range (n+1), tensorPlaneEval m l (c i) y z*x^i := rfl

theorem tensorPowerEval_sum (n m l : ℕ) (c : ℕ → ℕ → ℕ → ℤ) (x y z : ℝ) :
    tensorPowerEval n m l c x y z =
      ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range (m+1), ∑ k ∈ Finset.range (l+1),
        (c i j k : ℝ)*x^i*y^j*z^k := by
  unfold tensorPowerEval weightedEval
  simp_rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_)))
  ring

private theorem tensorBernstein_eval (n m l : ℕ) (c : ℕ → ℕ → ℕ → ℤ) (x y z : ℝ) :
    weightedEval n (fun i => weightedEval m (fun j => weightedEval l
      (fun k => (tensorBernsteinControl n m l c i j k : ℝ)) (bernsteinWeight l z)) (bernsteinWeight m y))
      (bernsteinWeight n x) = tensorPowerEval n m l c x y z := by
  simp only [tensorBernsteinControl,elevateInt_cast]
  conv_lhs => rw [weightedEval_rotate]
  simp_rw [weightedEval_elevate]
  conv_lhs => rw [weightedEval_rotate]
  simp_rw [weightedEval_elevate]
  conv_lhs => rw [weightedEval_rotate]
  simp_rw [weightedEval_elevate]
  rfl

private theorem weightedEval_bernstein_pos {n : ℕ} {f : ℕ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (h : ∀ i ∈ Finset.range (n+1), 0 < f i) :
    0 < weightedEval n f (bernsteinWeight n x) := by
  apply Finset.sum_pos' (fun j hj => mul_nonneg (h j hj).le
    (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)))
  rcases lt_or_eq_of_le hx.2 with hlt | he
  · have hm : 0 ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
    refine ⟨0,hm,mul_pos (h 0 hm) ?_⟩
    simpa only [bernsteinWeight,pow_zero,one_mul,Nat.sub_zero] using pow_pos (sub_pos.mpr hlt) n
  · have hm : n ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    refine ⟨n,hm,mul_pos (h n hm) ?_⟩
    simp [bernsteinWeight,he]

/-- Positive integer Bernstein controls certify strict positivity on the closed cube. -/
theorem tensorBernsteinPositive_sound {n m l : ℕ} {c : ℕ → ℕ → ℕ → ℤ}
    (h : tensorBernsteinPositive n m l c = true) {x y z : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 < tensorPowerEval n m l c x y z := by
  have hcoef := of_decide_eq_true h
  rw [← tensorBernstein_eval]
  refine weightedEval_bernstein_pos hx (fun i hi => weightedEval_bernstein_pos hy
    (fun j hj => weightedEval_bernstein_pos hz (fun k hk => ?_)))
  exact_mod_cast hcoef ⟨i,Finset.mem_range.mp hi⟩ ⟨j,Finset.mem_range.mp hj⟩ ⟨k,Finset.mem_range.mp hk⟩

private theorem weightedEval_bernstein_nonneg {n : ℕ} {f : ℕ → ℝ} {x : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (h : ∀ i ∈ Finset.range (n+1), 0 ≤ f i) :
    0 ≤ weightedEval n f (bernsteinWeight n x) :=
  Finset.sum_nonneg fun i hi => mul_nonneg (h i hi)
    (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))

/-- Nonnegative Bernstein controls certify nonnegativity on the closed cube. -/
theorem tensorBernsteinNonnegative_sound {n m l : ℕ} {c : ℕ → ℕ → ℕ → ℤ}
    (h : tensorBernsteinNonnegative n m l c = true) {x y z : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ tensorPowerEval n m l c x y z := by
  have hcoef := of_decide_eq_true h
  rw [← tensorBernstein_eval]
  refine weightedEval_bernstein_nonneg hx (fun i hi =>
    weightedEval_bernstein_nonneg hy (fun j hj => weightedEval_bernstein_nonneg hz (fun k hk => ?_)))
  exact_mod_cast hcoef ⟨i,Finset.mem_range.mp hi⟩ ⟨j,Finset.mem_range.mp hj⟩ ⟨k,Finset.mem_range.mp hk⟩

/-- Evaluation in the unnormalized Bernstein basis. Each coefficient includes
the binomial factor of its basis element. -/
noncomputable def bernsteinLineEval (n : ℕ) (c : ℕ → ℤ) (x : ℝ) : ℝ :=
  weightedEval n (fun i => (c i : ℝ)) (bernsteinWeight n x)

theorem bernsteinLineEval_sum (n : ℕ) (c : ℕ → ℤ) (x : ℝ) :
    bernsteinLineEval n c x = ∑ i ∈ Finset.range (n+1), (c i : ℝ)*(x^i*(1-x)^(n-i)) := rfl

noncomputable def bernsteinPlaneEval (n m : ℕ) (c : ℕ → ℕ → ℤ) (x y : ℝ) : ℝ :=
  weightedEval n (fun i => bernsteinLineEval m (c i) y) (bernsteinWeight n x)

theorem bernsteinPlaneEval_sum (n m : ℕ) (c : ℕ → ℕ → ℤ) (x y : ℝ) :
    bernsteinPlaneEval n m c x y =
      ∑ i ∈ Finset.range (n+1), bernsteinLineEval m (c i) y*(x^i*(1-x)^(n-i)) := rfl

theorem bernsteinPlaneEval_swap (n m : ℕ) (c : ℕ → ℕ → ℤ) (x y : ℝ) :
    bernsteinPlaneEval n m c x y = bernsteinPlaneEval m n (fun j i => c i j) y x :=
  weightedEval_comm n m _ _ _

theorem bernsteinPlaneEval_of_power (n m : ℕ) (c : ℕ → ℕ → ℤ) (x y : ℝ) :
    bernsteinPlaneEval n m (fun i j => tensorBernsteinControl n m 0 (fun a b _ => c a b) i j 0) x y =
      tensorPowerEval n m 0 (fun a b _ => c a b) x y 0 := by
  simpa only [bernsteinPlaneEval, bernsteinLineEval, weightedEval, Finset.sum_range_one,
    bernsteinWeight, Nat.zero_add, Nat.sub_zero, pow_zero, one_mul, mul_one] using
    tensorBernstein_eval n m 0 (fun a b _ => c a b) x y 0

theorem bernsteinPlaneEval_nonneg {n m : ℕ} {c : ℕ → ℕ → ℤ} {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hc : ∀ i < n+1, ∀ j < m+1, 0 ≤ c i j) : 0 ≤ bernsteinPlaneEval n m c x y := by
  refine weightedEval_bernstein_nonneg hx (fun i hi => weightedEval_bernstein_nonneg hy (fun j hj => ?_))
  exact_mod_cast hc i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)

/-- The integer Bernstein transform along one coordinate. -/
def integerBernsteinCoefficients (n : ℕ) (c : ℕ → ℤ) (i : ℕ) : ℤ := elevateInt n c i

theorem integerBernsteinCoefficients_sum (n : ℕ) (c : ℕ → ℤ) (i : ℕ) :
    integerBernsteinCoefficients n c i =
      ∑ k ∈ Finset.range (n+1), c k * (if k ≤ i then ((n-k).choose (i-k) : ℤ) else 0) := rfl

theorem tensorBernsteinControl_plane (n m : ℕ) (c : ℕ → ℕ → ℤ) (i j : ℕ) :
    tensorBernsteinControl n m 0 (fun a b _ => c a b) i j 0 =
      integerBernsteinCoefficients n (fun a => integerBernsteinCoefficients m (c a) j) i := by
  simp [tensorBernsteinControl, integerBernsteinCoefficients, elevateInt, elevationWord]

end HalfOrder.Cert
