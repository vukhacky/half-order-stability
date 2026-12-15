import Finite12Full53
import ContactNumerics53
import CriticalInfluence53

/-! Concrete global first-contact reduction, using the certified twelve-active
coordinate theorem and the exact extended contact certificate. The obstruction
is characterized here; it has not been excluded. -/

namespace HalfOrder.Contact.Extension53.Certified12
set_option Elab.async false
set_option maxHeartbeats 500000

theorem reduction : HalfOrderClaim ↔
    ∀ n, ∀ f : Cube n → Bool, ∀ p : ℝ, ¬NarrowCritical 12 f p :=
  narrowed_reduction53 SortedChord52.Certified12.near_checked
    SortedChord52.Certified12.all_rho

theorem first_failure (h : ¬HalfOrderClaim) :
    ∃ n, ∃ f : Cube n → Bool, ∃ p : ℝ, NarrowCritical 12 f p :=
  exists_narrow_critical SortedChord52.Certified12.near_checked
    SortedChord52.Certified12.all_rho contactNumerics53 h

theorem location {n : ℕ} {f : Cube n → Bool} {p : ℝ}
    (hc : NarrowCritical 12 f p) :
    13 ≤ n ∧ (1801/2000:ℝ) < 1-2*p ∧
      1-2*p < 1-2*(4473/100000:ℝ)^2 := by
  have hdim := hc.1.large
  exact ⟨by omega,correlation_bounds hc⟩

theorem active_lower_bound {n : ℕ} {f : Cube n → Bool} {p : ℝ}
    (hc : NarrowCritical 12 f p) :
    13 ≤ (activeCoordinates f).card := by
  rw [hc.1.active,Finset.card_univ,Fintype.card_fin]
  exact (location hc).1

theorem least_coordinate {n : ℕ} {f : Cube n → Bool} {p : ℝ}
    (hc : NarrowCritical 12 f p) :
    ∃ i : Fin n, 0 < influence f i ∧ (∀ j, influence f i ≤ influence f j) ∧
      influence f i ≤ 231/1024 :=
  hc.1.least_influence12_53

#print axioms reduction
#print axioms first_failure
#print axioms location
#print axioms active_lower_bound
#print axioms least_coordinate
end HalfOrder.Contact.Extension53.Certified12
