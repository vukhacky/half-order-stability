import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Half order stability of balanced sets
A scalar certificate for an entire family L ⊆ A ⊆ U.
This file is independent of the order used to construct the family.
-/

noncomputable section

namespace HalfOrder.SortedChord52

open Finset

variable {Y Z : Type*}

def mass (K : Z → Y → ℝ) (L : Finset Y) (z : Z) : ℝ :=
  ∑ y ∈ L, K z y

/-- A slope rounded down and a lower bound on the left intercept suffice.
    No strict lower bound on the row mass is needed. -/
theorem minorant {l u m x b d : ℝ}
    (h0 : 0 ≤ l) (h1 : l ≤ m) (h2 : 0 ≤ x) (h3 : m + x ≤ u)
    (hb : b ≤ Real.sqrt l) (hd : 0 ≤ d)
    (hs : d * (Real.sqrt u + Real.sqrt l) ≤ 1) :
    b + d * x ≤ Real.sqrt (m + x) := by
  have h4 : l ≤ m + x := h1.trans (le_add_of_nonneg_right h2)
  have h5 : 0 ≤ Real.sqrt (m+x) - Real.sqrt l :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt h4)
  have h6 : x ≤ (Real.sqrt (m+x) + Real.sqrt l) *
      (Real.sqrt (m+x) - Real.sqrt l) := by
    rw [← sq_sub_sq, Real.sq_sqrt (h0.trans h4), Real.sq_sqrt h0]
    linarith only [h1]
  have h7 : d * (Real.sqrt (m+x) + Real.sqrt l) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (add_le_add
      (Real.sqrt_le_sqrt h3) le_rfl) hd).trans hs
  calc
    b + d * x ≤ Real.sqrt l + d *
        ((Real.sqrt (m+x) + Real.sqrt l) * (Real.sqrt (m+x) - Real.sqrt l)) :=
      add_le_add hb (mul_le_mul_of_nonneg_left h6 hd)
    _ ≤ Real.sqrt l + 1 * (Real.sqrt (m+x) - Real.sqrt l) := by
      rw [← mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h7 h5)
    _ = _ := by ring

/-- LP dual for choosing exactly |D| items among E. -/
theorem threshold {D E : Finset Y} (h : D ⊆ E) (c : Y → ℝ) (t : ℝ) :
    (D.card : ℝ) * t - (∑ y ∈ E, max (t - c y) 0) ≤ ∑ y ∈ D, c y := by
  have h1 : (∑ y ∈ D, (t - c y)) ≤ ∑ y ∈ D, max (t - c y) 0 :=
    Finset.sum_le_sum (fun _ _ => le_max_left _ _)
  have h2 : (∑ y ∈ D, max (t - c y) 0) ≤ ∑ y ∈ E, max (t - c y) 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => le_max_right _ _)
  have h3 := h1.trans h2
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h3
  linarith only [h3]

variable [Fintype Z]

def price (K : Z → Y → ℝ) (d : Z → ℝ) (y : Y) : ℝ :=
  ∑ z, d z * K z y

def bound (E : Finset Y) (b : Z → ℝ) (c : Y → ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  (∑ z, b z) + ((r : ℝ) * t - ∑ y ∈ E, max (t - c y) 0)

theorem bound_le {D E : Finset Y} (h : D ⊆ E)
    (K : Z → Y → ℝ) (b d : Z → ℝ) (c : Y → ℝ) (t : ℝ)
    (hc : ∀ y ∈ E, c y ≤ price K d y) :
    bound E b c D.card t ≤ ∑ z, (b z + d z * mass K D z) := by
  have h1 : (∑ y ∈ D, c y) ≤ ∑ y ∈ D, price K d y :=
    Finset.sum_le_sum fun y hy => hc y (h hy)
  calc
    _ ≤ (∑ z, b z) + ∑ y ∈ D, price K d y :=
      add_le_add le_rfl ((threshold h c t).trans h1)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      unfold price mass
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]

/-- Lower bound for a prescribed inclusion interval of sets. -/
theorem family [DecidableEq Y] {L A U : Finset Y}
    (ha : L ⊆ A) (hu : A ⊆ U) (K : Z → Y → ℝ)
    (l u b d : Z → ℝ) (c : Y → ℝ) (t : ℝ)
    (hk : ∀ z y, 0 ≤ K z y)
    (h0 : ∀ z, 0 ≤ l z)
    (hl : ∀ z, l z ≤ mass K L z)
    (hr : ∀ z, mass K U z ≤ u z)
    (hb : ∀ z, b z ≤ Real.sqrt (l z))
    (hd : ∀ z, 0 ≤ d z)
    (hs : ∀ z, d z * (Real.sqrt (u z) + Real.sqrt (l z)) ≤ 1)
    (hc : ∀ y ∈ U \ L, c y ≤ price K d y) :
    bound (U \ L) b c (A.card - L.card) t ≤ ∑ z, Real.sqrt (mass K A z) := by
  have hsub : A \ L ⊆ U \ L := by
    intro y hy
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_sdiff.mpr ⟨hu h1,h2⟩
  rw [← Finset.card_sdiff ha]
  refine (bound_le hsub K b d c t hc).trans ?_
  apply Finset.sum_le_sum
  intro z _
  have he : mass K L z + mass K (A \ L) z = mass K A z := by
    unfold mass
    rw [add_comm]
    exact Finset.sum_sdiff ha
  have h1 : 0 ≤ mass K (A \ L) z :=
    Finset.sum_nonneg (fun y _ => hk z y)
  have h2 : mass K A z ≤ mass K U z :=
    Finset.sum_le_sum_of_subset_of_nonneg hu (fun y _ _ => hk z y)
  rw [← he]
  exact minorant (h0 z) (hl z) h1
    (le_of_eq_of_le he (h2.trans (hr z))) (hb z) (hd z) (hs z)

end HalfOrder.SortedChord52
