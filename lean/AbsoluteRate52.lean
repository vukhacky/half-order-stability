import FreeRate52

/-! Absolute stability for any fixed number of active coordinates.
The finite-support rate does not impose monotonicity, shifting, or a choice
of the nearest dictator. The constant for the compact middle is existential. -/
namespace HalfOrder.Near.Rate52
open HighNoise SortedChord52
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

theorem quarter_atom {n : ℕ} {f : Cube n → Bool} (hf : Balanced f)
    (hd : ¬SignedDictator f) {ρ : ℝ} (hl : 0 ≤ ρ) (hu : ρ ≤ 1/4) :
    ρ^2 / (8000 * (2:ℝ)^(activeCoordinates f).card) ≤ gapRho ρ f := by
  obtain ⟨m,g,hg⟩ := exists_activeCore f
  have hb : Balanced g := hg.average.trans hf
  have hm : 0 < m := by
    cases m with
    | zero => exact (not_balanced_zero g hb).elim
    | succ m => exact Nat.succ_pos m
  have hn : ¬SignedDictator g := fun h => hd (hg.dictator.mp h)
  have he : gapRho ρ g = gapRho ρ f :=
    congrArg (fun x => x-dictatorValue (flipProbability ρ))
      (hg.objective (flipProbability ρ) Real.sqrt)
  obtain ⟨d,hlit,hh⟩ := quarter_distance hm hb
  rw [← hg.dimension,← he,mul_comm (8000:ℝ),div_mul_eq_div_div]
  apply le_trans _ (hh ρ hl hu).1
  apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (atom hn hlit) (sq_nonneg ρ)

def AbsoluteRate (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} {f : Cube n → Bool},
    Balanced f → ¬SignedDictator f → (activeCoordinates f).card ≤ k →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      c * ρ^2 * Real.sqrt ((1-ρ)/2) ≤ gapRho ρ f

theorem absolute {k : ℕ} (h : FreeEndpoint) (finite : ActiveRhoClaim k) :
    AbsoluteRate k := by
  obtain ⟨δ,hδ,hm⟩ := finite.uniform_gap (by norm_num : (0:ℝ) < 1/250)
  let c := min δ (1/(8000*(2:ℝ)^k))
  have hc : 0 < c := lt_min hδ (by positivity)
  refine ⟨c,hc,?_⟩
  intro n f hf hd ha ρ hl hu
  let p := (1-ρ)/2
  let m := (activeCoordinates f).card
  have hmk : (2:ℝ)^m ≤ 2^k := pow_le_pow_right₀ (by norm_num) ha
  have hc' : c ≤ 1/(8000*(2:ℝ)^m) :=
    le_trans (min_le_right _ _) (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hmk (by norm_num)))
  have hp : 0 ≤ p := by unfold p;linarith only [hu]
  have hz : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hz' : Real.sqrt p ≤ 1 := (Real.sqrt_le_left (by norm_num)).mpr
    (by unfold p;linarith only [hl])
  have hr : ρ^2 ≤ 1 := by nlinarith only [hl,hu]
  have hcρ : c*ρ^2 ≤ c := mul_le_of_le_one_right hc.le hr
  have hs : c*ρ^2*Real.sqrt p ≤ c*ρ^2 :=
    mul_le_of_le_one_right (mul_nonneg hc.le (sq_nonneg ρ)) hz'
  change c*ρ^2*Real.sqrt p ≤ gapRho ρ f
  by_cases hq : ρ ≤ 1/4
  · apply le_trans hs
    apply le_trans _ (quarter_atom hf hd hl hq)
    have hh := mul_le_mul_of_nonneg_right hc' (sq_nonneg ρ)
    rw [one_div,inv_mul_eq_div] at hh
    exact hh
  by_cases hn : 1-1/250 ≤ ρ
  · have h1 : c*ρ^2 ≤ 1/(2000*(2:ℝ)^m) :=
      le_trans (hcρ.trans hc') (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
    have h2 : Real.sqrt p/(2000*(2:ℝ)^m) ≤ gap p f :=
      h hf hd hp (by unfold p; linarith only [hn])
    apply le_trans _ h2
    simpa only [one_div,inv_mul_eq_div] using mul_le_mul_of_nonneg_right h1 hz
  have hmid := hm _ f hf hd ha ρ ⟨by linarith only [hq],le_of_not_ge hn⟩
  exact hs.trans (hcρ.trans ((min_le_left _ _).trans hmid))

#print axioms quarter_atom
#print axioms absolute
end
end HalfOrder.Near.Rate52
