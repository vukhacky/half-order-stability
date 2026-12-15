import HalfOrder.Cube.Dictator
import HalfOrder.Contact.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace HalfOrder

/-- Exact overlap of the near and middle parameter ranges. -/
theorem near_middle_overlap : (1 / 500 : ℝ) ≤ (4473 / 100000 : ℝ)^2 := by
  norm_num

/-- Assemble the theorem from the three interior strictness statements. -/
theorem halfOrderClaim_of_strict_regions
    (middle : MiddleClaim) (contact : ContactClaim) (near : NearClaim) :
    HalfOrderClaim := by
  intro n f p hn hf hp0 hpHalf
  have endEq : (p = 0 ∨ p = 1 / 2) → gap p f = 0 := by
    exact gap_endpoints hf
  have strict : 0 < p → p < 1 / 2 → ¬ SignedDictator f → 0 < gap p f := by
    intro hp hpHalf' hnd
    by_cases ha : p ≤ (4473 / 100000 : ℝ)^2
    · exact near n f p hn hf hnd hp0 ha hp hpHalf'
    have hb : 1 / 500 ≤ p := near_middle_overlap.trans (le_of_lt (lt_of_not_ge ha))
    by_cases hc : p ≤ 1 / 20
    · exact middle n f p hn hf hnd hb hc hp hpHalf'
    · exact contact n f p hn hf hnd (le_of_lt (lt_of_not_ge hc)) hpHalf hp hpHalf'
  refine ⟨?_, ?_, endEq⟩
  · by_cases h : SignedDictator f
    · exact le_of_eq (gap_signedDictator p h).symm
    rcases hp0.eq_or_lt with h0 | h0
    · exact le_of_eq (endEq (Or.inl h0.symm)).symm
    rcases hpHalf.eq_or_lt with h1 | h1
    · exact le_of_eq (endEq (Or.inr h1)).symm
    · exact le_of_lt (strict h0 h1 h)
  · rintro ⟨hp, hpHalf'⟩
    constructor
    · intro h
      by_contra hnd
      exact (ne_of_gt (strict hp hpHalf' hnd)) h
    · exact gap_signedDictator p

/-- Change parameter from flip probability to correlation. -/
theorem halfOrderRhoClaim_of_halfOrderClaim (h : HalfOrderClaim) : HalfOrderRhoClaim := by
  intro n f ρ hn hf hρ0 hρ1
  rcases h n f (flipProbability ρ) hn hf
      (by unfold flipProbability; linarith) (by unfold flipProbability; linarith) with
    ⟨hgap, heq, hend⟩
  refine ⟨hgap, ?_, ?_⟩
  · intro hρ
    exact heq ⟨by unfold flipProbability; linarith [hρ.2],
      by unfold flipProbability; linarith [hρ.1]⟩
  · intro hρ
    apply hend
    rcases hρ with rfl | rfl
    · right
      norm_num [flipProbability]
    · left
      norm_num [flipProbability]

/-- The verified Contact calculation extends the Middle result across the
remaining positive-correlation interval. -/
theorem halfOrderClaim_of_middle_near (middle : MiddleClaim) (near : NearClaim) : HalfOrderClaim :=
  halfOrderClaim_of_strict_regions middle (Contact.contact_strict middle) near

theorem halfOrderRhoClaim_of_middle_near (middle : MiddleClaim) (near : NearClaim) : HalfOrderRhoClaim :=
  halfOrderRhoClaim_of_halfOrderClaim (halfOrderClaim_of_middle_near middle near)

end HalfOrder
