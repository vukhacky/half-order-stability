import HalfOrder.Cert.Matrix
import Mathlib.Data.Nat.Choose.Sum

open scoped BigOperators

namespace HalfOrder.Cert

def zsum : ℕ → (ℕ → Zsqrt2) → Zsqrt2
  | 0, _ => 0
  | n + 1, f => zsum n f + f n

theorem eval_zsum (n : ℕ) (f : ℕ → Zsqrt2) :
    (zsum n f).eval = ∑ j ∈ Finset.range n, (f j).eval := by
  induction n with
  | zero => simp [zsum]
  | succ n ih => rw [zsum, Zsqrt2.eval_add, ih, Finset.sum_range_succ]

noncomputable def powerEval (n : ℕ) (a : ℕ → Zsqrt2) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (a k).eval * t ^ k

noncomputable def bernEval (n : ℕ) (a : ℕ → Zsqrt2) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), (a j).eval * t ^ j * (1 - t) ^ (n - j)

def elevatedControl (n r d : ℕ) (a : ℕ → Zsqrt2) (j : ℕ) : Zsqrt2 :=
  zsum (n + 1) fun k =>
    if k ≤ j then
      Zsqrt2.fromInt (((n - k).choose (j - k) * r ^ k * d ^ (n - k) : ℕ) : ℤ) * a k
    else 0

theorem reproduce_monomial {n k : ℕ} (hk : k ≤ n) (t : ℝ) :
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

theorem elevatedControl_eval (n r d : ℕ) (a : ℕ → Zsqrt2) (j : ℕ) :
    (elevatedControl n r d a j).eval =
      ∑ k ∈ Finset.range (n + 1),
        (if k ≤ j then ((n - k).choose (j - k) : ℝ) else 0) *
          ((r : ℝ) ^ k * (d : ℝ) ^ (n - k) * (a k).eval) := by
  unfold elevatedControl
  rw [eval_zsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · simp only [Zsqrt2.eval_mul, Zsqrt2.eval_fromInt, Int.cast_natCast, Int.cast_mul, Int.cast_pow, Nat.cast_mul, Nat.cast_pow]
    ring
  · simp

theorem elevated_eval (n r d : ℕ) (a : ℕ → Zsqrt2) (t : ℝ) :
    bernEval n (elevatedControl n r d a) t =
      ∑ k ∈ Finset.range (n + 1), (r : ℝ) ^ k * (d : ℝ) ^ (n - k) * (a k).eval * t ^ k := by
  unfold bernEval
  simp_rw [elevatedControl_eval, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have h := Finset.mem_range.mp hk; omega
  rw [← reproduce_monomial hk' t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem elevated_eval_onBand (n r d : ℕ) (hd : d ≠ 0) (a : ℕ → Zsqrt2) (t : ℝ) :
    bernEval n (elevatedControl n r d a) t =
      (d : ℝ) ^ n * powerEval n a ((r : ℝ) * t / d) := by
  rw [elevated_eval, powerEval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have h := Finset.mem_range.mp hk; omega
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hadd : n = (n - k) + k := by omega
  rw [div_pow, mul_pow, ← mul_assoc ((d : ℝ) ^ n), hadd, pow_add]
  field_simp [hd']
  ring

/-- Monomial controls after `x = (l + slope * t) / d`, clearing `d^n`. -/
def affinePowerCoeff (n l slope d : ℕ) (a : ℕ → Zsqrt2) (j : ℕ) : Zsqrt2 :=
  zsum (n + 1) fun k =>
    if j ≤ k then Zsqrt2.fromInt
      (((k.choose j * l ^ (k - j) * slope ^ j * d ^ (n - k)) : ℕ) : ℤ) * a k
    else 0

private theorem affineCoeff_eval (n l slope d : ℕ) (a : ℕ → Zsqrt2) (j : ℕ) :
    (affinePowerCoeff n l slope d a j).eval =
      ∑ k ∈ Finset.range (n + 1),
        (if j ≤ k then ((k.choose j : ℝ) * (l : ℝ) ^ (k - j) * (slope : ℝ) ^ j)
          else 0) * ((d : ℝ) ^ (n - k) * (a k).eval) := by
  unfold affinePowerCoeff
  rw [eval_zsum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs
  · simp only [Zsqrt2.eval_mul, Zsqrt2.eval_fromInt, Int.cast_natCast, Int.cast_mul, Int.cast_pow,
      Nat.cast_mul, Nat.cast_pow]
    ring
  · simp

private theorem choose_affine {n k : ℕ} (hk : k ≤ n) (l slope t : ℝ) :
    (∑ j ∈ Finset.range (n + 1),
      (if j ≤ k then (k.choose j : ℝ) * l ^ (k - j) * slope ^ j else 0) * t ^ j) =
      (l + slope * t) ^ k := by
  symm
  rw [add_comm l, add_pow]
  have hs : Finset.range (k + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_mono (Nat.succ_le_succ hk)
  calc
    _ = ∑ j ∈ Finset.range (k + 1),
        (if j ≤ k then (k.choose j : ℝ) * l ^ (k - j) * slope ^ j else 0) * t ^ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := by have h := Finset.mem_range.mp hj; omega
      rw [if_pos hjk, mul_pow]
      ring
    _ = _ := by
      refine Finset.sum_subset hs fun j _ hj => ?_
      have hjk : ¬j ≤ k := fun h => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      simp [hjk]

theorem affinePower_eval (n l slope d : ℕ) (hd : d ≠ 0)
    (a : ℕ → Zsqrt2) (t : ℝ) :
    powerEval n (affinePowerCoeff n l slope d a) t =
      (d : ℝ) ^ n * powerEval n a (((l : ℝ) + (slope : ℝ) * t) / (d : ℝ)) := by
  unfold powerEval
  simp_rw [affineCoeff_eval, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have h := Finset.mem_range.mp hk; omega
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hadd : n = (n - k) + k := by omega
  calc
    _ = ((d : ℝ) ^ (n - k) * (a k).eval) *
        (∑ j ∈ Finset.range (n + 1),
          (if j ≤ k then (k.choose j : ℝ) * (l : ℝ) ^ (k - j) * (slope : ℝ) ^ j
            else 0) * t ^ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      rw [choose_affine hk', div_pow, ← mul_assoc ((d : ℝ) ^ n), hadd, pow_add]
      field_simp [hd']
      ring

end HalfOrder.Cert
