import HalfOrder.Cert.Qsqrt2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace HalfOrder.Cert

/-- Homogeneous Bernstein basis with the binomial coefficient absorbed into the control. -/
noncomputable def basis (n : ℕ) (i : Fin (n + 1)) (x : ℝ) : ℝ :=
  x ^ i.val * (1 - x) ^ (n - i.val)

theorem basis_nonneg (n : ℕ) (i : Fin (n + 1)) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ basis n i x :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)

theorem exists_basis_pos (n : ℕ) {x : ℝ} (_h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∃ i : Fin (n + 1), 0 < basis n i x := by
  rcases lt_or_eq_of_le h1 with hlt | rfl
  · refine ⟨0, ?_⟩
    simpa [basis] using pow_pos (sub_pos.mpr hlt) n
  · exact ⟨Fin.last n, by simp [basis]⟩

noncomputable def homogeneous {n : ℕ} (coeffs : Fin (n + 1) → Qsqrt2) (x : ℝ) : ℝ :=
  ∑ i, (coeffs i).eval * basis n i x

def checkPositive {n : ℕ} (coeffs : Fin (n + 1) → Qsqrt2) : Bool :=
  (List.ofFn coeffs).all Qsqrt2.checkPos

def checkNonnegative {n : ℕ} (coeffs : Fin (n + 1) → Qsqrt2) : Bool :=
  (List.ofFn coeffs).all Qsqrt2.checkNonneg

theorem homogeneous_pos {n : ℕ} {coeffs : Fin (n + 1) → Qsqrt2}
    (hc : checkPositive coeffs = true) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 < homogeneous coeffs x := by
  have hpos : ∀ i, 0 < (coeffs i).eval := fun i =>
    Qsqrt2.checkPos_sound ((List.all_eq_true.mp hc) _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  obtain ⟨i, hi⟩ := exists_basis_pos n h0 h1
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hpos j).le (basis_nonneg n j h0 h1))
    ⟨i, Finset.mem_univ i, mul_pos (hpos i) hi⟩

theorem homogeneous_nonneg {n : ℕ} {coeffs : Fin (n + 1) → Qsqrt2}
    (hc : checkNonnegative coeffs = true) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ homogeneous coeffs x :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (Qsqrt2.checkNonneg_sound
      ((List.all_eq_true.mp hc) _ (List.mem_ofFn.mpr ⟨i, rfl⟩))) (basis_nonneg n i h0 h1)

end HalfOrder.Cert
