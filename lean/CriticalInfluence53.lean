import GlobalContact52
import HalfOrder.Cube.InfluenceCap
import HalfOrder.Middle.Profiles
import Mathlib.Tactic.IntervalCases

/-! The valid influence consequence of the dimension floor in Critical12.
This concerns the balanced root.  It does not supply the unbalanced child
profile hypotheses required by TransitionRelease.ProductInterior. -/

namespace HalfOrder.GlobalContact52
open Set
set_option Elab.async false
set_option maxHeartbeats 300000
noncomputable section

theorem cap13_zero53 : influenceCap 13 (0 : ℝ) = 231/1024 := by
  apply le_antisymm
  · have hc := influenceCap_le_term 13 (0 : ℝ) (j := 6) (by decide)
    norm_num [influenceCapTerm, Finset.sum_range_succ, Nat.choose] at hc
    exact hc
  · unfold influenceCap
    apply Finset.le_inf'
    intro j hj
    have hj' : j < 7 := by simpa only [Nat.reduceDiv, Nat.reduceAdd, Finset.mem_range] using hj
    interval_cases j <;> norm_num [influenceCapTerm, Finset.sum_range_succ, Nat.choose]

theorem Critical.positive_influence53 {k n : ℕ} {f : Cube n → Bool} {p : ℝ}
    (hc : Critical k f p) (i : Fin n) : 0 < influence f i := by
  apply (mem_activeCoordinates f i).mp
  rw [hc.active]
  exact Finset.mem_univ i

/-- The cap parameter is the number of selected active coordinates. -/
theorem Critical.least_influence_cap53 {k n : ℕ} {f : Cube n → Bool} {p : ℝ}
    (hc : Critical k f p) :
    ∃ i : Fin n, 0 < influence f i ∧ (∀ j, influence f i ≤ influence f j) ∧
      influence f i ≤ influenceCap (k+1) (0 : ℝ) := by
  have hcard : k+1 ≤ (activeCoordinates f).card := by
    rw [hc.active, Finset.card_univ, Fintype.card_fin]
    exact hc.large
  obtain ⟨i,hi,hmin,hcap⟩ := influence_cap hc.increasing (Nat.succ_pos k) hcard
  refine ⟨i,(mem_activeCoordinates f i).mp hi,?_,?_⟩
  · intro j
    apply hmin j
    rw [hc.active]
    exact Finset.mem_univ j
  · rwa [(Middle.signedMean_eq_zero_iff f).mpr hc.balanced] at hcap

theorem Critical.least_influence12_53 {n : ℕ} {f : Cube n → Bool} {p : ℝ}
    (hc : Critical 12 f p) :
    ∃ i : Fin n, 0 < influence f i ∧ (∀ j, influence f i ≤ influence f j) ∧
      influence f i ≤ 231/1024 := by
  simpa only [Nat.reduceAdd, cap13_zero53] using hc.least_influence_cap53

#print axioms cap13_zero53
#print axioms Critical.least_influence_cap53
#print axioms Critical.least_influence12_53
end
end HalfOrder.GlobalContact52
