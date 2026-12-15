import HalfOrder.Cert.BernsteinSubdivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace HalfOrder.Cert

set_option Elab.async false

def BernsteinPlaneNonnegative (n m : ℕ) (c : ℕ → ℕ → ℤ) : Prop :=
  ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → 0 ≤ bernsteinPlaneEval n m c x y

def bernsteinSplitX (n : ℕ) (right : Bool) (c : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  (if right then bernsteinRight else bernsteinLeft) n (fun k => c k j) i

def bernsteinSplitY (m : ℕ) (right : Bool) (c : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  (if right then bernsteinRight else bernsteinLeft) m (c i) j

theorem bernsteinPlaneEval_congr {n m : ℕ} {c d : ℕ → ℕ → ℤ}
    (h : ∀ i < n+1, ∀ j < m+1, c i j = d i j) (x y : ℝ) :
    bernsteinPlaneEval n m c x y = bernsteinPlaneEval n m d x y := by
  simp only [bernsteinPlaneEval_sum, bernsteinLineEval_sum]
  refine Finset.sum_congr rfl (fun i hi => congrArg (fun z : ℝ => z * _) ?_)
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [h i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)]

theorem bernsteinPlane_nonnegative_of_controls {n m : ℕ} {c : ℕ → ℕ → ℤ}
    (h : ∀ i < n+1, ∀ j < m+1, 0 ≤ c i j) : BernsteinPlaneNonnegative n m c :=
  fun _ _ hx hy => bernsteinPlaneEval_nonneg hx hy h

private theorem bernsteinHalf_inv_left {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/2) :
    2*x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hx], by linarith only [hh]⟩

private theorem bernsteinHalf_inv_right {x : ℝ} (hh : 1/2 ≤ x) (hx : x ≤ 1) :
    2*x-1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [hh], by linarith only [hx]⟩

theorem bernsteinPlane_nonnegative_of_splitX {n m : ℕ} {c left right : ℕ → ℕ → ℤ}
    (hl : ∀ i < n+1, ∀ j < m+1, left i j = bernsteinSplitX n false c i j)
    (hr : ∀ i < n+1, ∀ j < m+1, right i j = bernsteinSplitX n true c i j)
    (hL : BernsteinPlaneNonnegative n m left) (hR : BernsteinPlaneNonnegative n m right) :
    BernsteinPlaneNonnegative n m c := by
  intro x y hx hy
  rcases le_total x (1/2) with hh | hh
  · have h := hL (2*x) y (bernsteinHalf_inv_left hx.1 hh) hy
    rw [bernsteinPlaneEval_congr hl (2*x) y] at h
    change 0 ≤ bernsteinPlaneEval n m (fun i j => bernsteinLeft n (fun k => c k j) i) (2*x) y at h
    rw [bernsteinPlaneEval_left_x, show 2*x/2=x by ring] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  · have h := hR (2*x-1) y (bernsteinHalf_inv_right hh hx.2) hy
    rw [bernsteinPlaneEval_congr hr (2*x-1) y] at h
    change 0 ≤ bernsteinPlaneEval n m (fun i j => bernsteinRight n (fun k => c k j) i) (2*x-1) y at h
    rw [bernsteinPlaneEval_right_x, show (1+(2*x-1))/2=x by ring] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)

theorem bernsteinPlane_nonnegative_of_splitY {n m : ℕ} {c left right : ℕ → ℕ → ℤ}
    (hl : ∀ i < n+1, ∀ j < m+1, left i j = bernsteinSplitY m false c i j)
    (hr : ∀ i < n+1, ∀ j < m+1, right i j = bernsteinSplitY m true c i j)
    (hL : BernsteinPlaneNonnegative n m left) (hR : BernsteinPlaneNonnegative n m right) :
    BernsteinPlaneNonnegative n m c := by
  intro x y hx hy
  rcases le_total y (1/2) with hh | hh
  · have h := hL x (2*y) hx (bernsteinHalf_inv_left hy.1 hh)
    rw [bernsteinPlaneEval_congr hl x (2*y)] at h
    change 0 ≤ bernsteinPlaneEval n m (fun i => bernsteinLeft m (c i)) x (2*y) at h
    rw [bernsteinPlaneEval_left_y, show 2*y/2=y by ring] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  · have h := hR x (2*y-1) hx (bernsteinHalf_inv_right hh hy.2)
    rw [bernsteinPlaneEval_congr hr x (2*y-1)] at h
    change 0 ≤ bernsteinPlaneEval n m (fun i => bernsteinRight m (c i)) x (2*y-1) at h
    rw [bernsteinPlaneEval_right_y, show (1+(2*y-1))/2=y by ring] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)

end HalfOrder.Cert
