import HalfOrder.Cert.TensorBernstein
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace HalfOrder.Cert

set_option Elab.async false

/-- Left-half Bernstein coefficients, multiplied by `2^n` to stay integral. -/
def bernsteinLeft (n : ℕ) (c : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n+1), c k * (if k ≤ i then ((n-k).choose (i-k) : ℤ) else 0) * 2^(n-i)

def bernsteinRight (n : ℕ) (c : ℕ → ℤ) (i : ℕ) : ℤ :=
  bernsteinLeft n (fun k => c (n-k)) (n-i)

private theorem bernstein_homogeneous {n k : ℕ} (hk : k ≤ n) (x y : ℝ) :
    (∑ i ∈ Finset.range (n+1), (if k ≤ i then ((n-k).choose (i-k) : ℝ) else 0) *
      x^i * y^(n-i)) = x^k*(x+y)^(n-k) := by
  have hlength : n+1 = k+(n-k+1) := by omega
  conv_lhs =>
    congr
    · rw [hlength]
    · skip
  rw [Finset.sum_range_add]
  have hzero : (∑ i ∈ Finset.range k, (if k ≤ i then ((n-k).choose (i-k) : ℝ) else 0)*
      x^i*y^(n-i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [not_le.mpr (Finset.mem_range.mp hi)]
  rw [hzero, zero_add, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [if_pos (by omega), show k+i-k = i by omega, show n-(k+i) = n-k-i by omega, pow_add]
  ring

theorem bernsteinLineEval_left (n : ℕ) (c : ℕ → ℤ) (x : ℝ) :
    bernsteinLineEval n (bernsteinLeft n c) x = (2 : ℝ)^n*bernsteinLineEval n c (x/2) := by
  simp only [bernsteinLineEval_sum,bernsteinLeft,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  calc
    _ = (c k : ℝ)*∑ i ∈ Finset.range (n+1),
        (if k ≤ i then ((n-k).choose (i-k) : ℝ) else 0)*x^i*(2*(1-x))^(n-i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow]
      split_ifs <;> push_cast <;> ring
    _ = (c k : ℝ)*x^k*(x+2*(1-x))^(n-k) := by rw [bernstein_homogeneous hkn]; ring
    _ = _ := by
      rw [show x+2*(1-x) = 2-x by ring, show 1-x/2 = (2-x)/2 by ring]
      simp only [div_pow]
      have hpow : (2 : ℝ)^k*2^(n-k) = 2^n := by rw [← pow_add, show k+(n-k)=n by omega]
      calc
        _ = (2:ℝ)^k*2^(n-k)*((c k : ℝ)*(x^k/2^k*((2-x)^(n-k)/2^(n-k)))) := by
          field_simp <;> ring
        _ = _ := by rw [hpow]

theorem bernsteinLineEval_reflect (n : ℕ) (c : ℕ → ℤ) (x : ℝ) :
    bernsteinLineEval n (fun i => c (n-i)) x = bernsteinLineEval n c (1-x) := by
  let f i := (c i : ℝ)*((1-x)^i*x^(n-i))
  rw [bernsteinLineEval_sum, bernsteinLineEval_sum, show 1-(1-x)=x by ring]
  calc
    _ = ∑ i ∈ Finset.range (n+1), f (n-i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hni : n-(n-i)=i := by have := Finset.mem_range.mp hi; omega
      dsimp only [f]
      rw [hni]
      ring
    _ = _ := Finset.sum_range_reflect f (n+1)

theorem bernsteinLineEval_right (n : ℕ) (c : ℕ → ℤ) (x : ℝ) :
    bernsteinLineEval n (bernsteinRight n c) x = (2 : ℝ)^n*bernsteinLineEval n c ((1+x)/2) := by
  unfold bernsteinRight
  rw [bernsteinLineEval_reflect, bernsteinLineEval_left, bernsteinLineEval_reflect]
  congr 2
  ring

theorem bernsteinPlaneEval_left_y (n m : ℕ) (c : ℕ → ℕ → ℤ) (x y : ℝ) :
    bernsteinPlaneEval n m (fun i => bernsteinLeft m (c i)) x y =
      (2 : ℝ)^m*bernsteinPlaneEval n m c x (y/2) := by
  simp only [bernsteinPlaneEval_sum, bernsteinLineEval_left, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem bernsteinPlaneEval_right_y (n m : ℕ) (c : ℕ → ℕ → ℤ) (x y : ℝ) :
    bernsteinPlaneEval n m (fun i => bernsteinRight m (c i)) x y =
      (2 : ℝ)^m*bernsteinPlaneEval n m c x ((1+y)/2) := by
  simp only [bernsteinPlaneEval_sum, bernsteinLineEval_right, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem bernsteinPlaneEval_left_x (n m : ℕ) (c : ℕ → ℕ → ℤ) (x y : ℝ) :
    bernsteinPlaneEval n m (fun i j => bernsteinLeft n (fun k => c k j) i) x y =
      (2 : ℝ)^n*bernsteinPlaneEval n m c (x/2) y := by
  rw [bernsteinPlaneEval_swap n m _ x y, bernsteinPlaneEval_left_y, ← bernsteinPlaneEval_swap]

theorem bernsteinPlaneEval_right_x (n m : ℕ) (c : ℕ → ℕ → ℤ) (x y : ℝ) :
    bernsteinPlaneEval n m (fun i j => bernsteinRight n (fun k => c k j) i) x y =
      (2 : ℝ)^n*bernsteinPlaneEval n m c ((1+x)/2) y := by
  rw [bernsteinPlaneEval_swap n m _ x y, bernsteinPlaneEval_right_y, ← bernsteinPlaneEval_swap]

end HalfOrder.Cert
