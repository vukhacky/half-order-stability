import CompactGap52
import NearRate52

/-! Uniform rate on all correlations for balanced increasing shifted functions
with bounded support. The head is a nearest signed dictator at every correlation.
Only the near and high noise constants are quantitative. -/
namespace HalfOrder.Near.Rate52
open HighNoise SortedChord52
set_option Elab.async false
set_option maxHeartbeats 2500000
noncomputable section
variable {n k : ℕ} {f : Cube (n+1) → Bool}

theorem nearest (hi : CubeIncreasing f) (hs : CubeShifted f)
    {d : Cube (n+1) → Bool} (hd : SignedDictator d) :
    distance f (fun x => x 0) ≤ distance f d := by
  obtain ⟨i,b,h⟩ := hd
  have hn : walshCoeff (fun y => boolSign (f y)) {i} = influence f i := by
    rw [influence_eq_avg_signed hi]
    simp only [walshCoeff,walshChar,Finset.prod_singleton]
  have hx := influence_antitone_of_shifted hi hs (Fin.zero_le i)
  have hl := literal_distance f i b
  rw [hn,← show d = (fun x => decide (x i=b)) from funext h] at hl
  cases b <;> norm_num [boolSign] at hl <;>
    linarith only [head_distance hi,hl,hx,influence_nonneg f i]

theorem quarter (hf : Balanced f) (hi : CubeIncreasing f) (hs : CubeShifted f)
    {ρ : ℝ} (hl : 0 ≤ ρ) (hu : ρ ≤ 1/4) :
    ρ^2 * distance f (fun x => x 0) / 8000 ≤ gapRho ρ f := by
  obtain ⟨d,hd,hh⟩ := quarter_distance (Nat.succ_pos _) hf
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (nearest hi hs hd) (sq_nonneg ρ)) (by norm_num)) (hh ρ hl hu).1

theorem endpoint (h : Estimate) (hf : Balanced f) (hi : CubeIncreasing f) (hs : CubeShifted f)
    {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ (4473/100000:ℝ)^2) :
    Real.sqrt p * distance f (fun x => x 0) / 2000 ≤ gap p f := by
  rcases hp.eq_or_lt with e|e
  · subst p
    simp [gap_zero hf]
  exact h hf hi hs e hu

def UniformRate (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} {f : Cube (n+1) → Bool},
    Balanced f → CubeIncreasing f → CubeShifted f → (activeCoordinates f).card ≤ k →
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      c * ρ^2 * Real.sqrt ((1-ρ)/2) * distance f (fun x => x 0) ≤ gapRho ρ f

theorem uniform (h : Estimate) (finite : ActiveRhoClaim k) : UniformRate k := by
  obtain ⟨δ,hδ,hm⟩ := finite.uniform_gap (by norm_num : (0:ℝ) < 1/250)
  let c := min δ (1/8000:ℝ)
  have hc : 0 < c := lt_min hδ (by norm_num)
  have hc' : c ≤ 1/8000 := min_le_right _ _
  refine ⟨c,hc,?_⟩
  intro n f hf hi hs ha ρ hl hu
  let d := distance f (fun x => x 0)
  let p := (1-ρ)/2
  have hd : 0 ≤ d := distance_nonneg _ _
  have hd' : d ≤ 1 := by
    have he : 2*d = 1-influence f 0 := head_distance hi
    linarith only [he,influence_nonneg f 0]
  have hp : 0 ≤ p := by unfold p;linarith only [hu]
  have hz : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have hz' : Real.sqrt p ≤ 1 := (Real.sqrt_le_left (by norm_num)).mpr
    (by unfold p; linarith only [hl])
  have hr : ρ^2 ≤ 1 := by nlinarith only [hl,hu]
  change c*ρ^2*Real.sqrt p*d ≤ gapRho ρ f
  have hcρ : c*ρ^2 ≤ c := mul_le_of_le_one_right hc.le hr
  by_cases hq : ρ ≤ 1/4
  · have h1 : c*ρ^2*Real.sqrt p ≤ (1/8000:ℝ)*ρ^2 :=
      (mul_le_of_le_one_right (mul_nonneg hc.le (sq_nonneg ρ)) hz').trans
        (mul_le_mul_of_nonneg_right hc' (sq_nonneg ρ))
    have h2 : ρ^2*d/8000 ≤ gapRho ρ f := quarter hf hi hs hl hq
    linarith only [mul_le_mul_of_nonneg_right h1 hd,h2]
  by_cases hn : 1-1/250 ≤ ρ
  · have h1 : c*ρ^2 ≤ 1/2000 := hcρ.trans (by linarith only [hc'])
    have h2 : Real.sqrt p*d/2000 ≤ gapRho ρ f :=
      endpoint h hf hi hs hp (by unfold p; linarith only [hn])
    linarith only [mul_le_mul_of_nonneg_right h1 (mul_nonneg hz hd),h2]
  by_cases hdict : SignedDictator f
  · have hle := nearest hi hs hdict
    have he : d = 0 := le_antisymm (hle.trans_eq ((distance_zero_iff _ _).mpr rfl)) hd
    rw [he,mul_zero]
    exact (finite _ f ρ hf ha hl hu).1
  have hmid := hm _ f hf hdict ha ρ ⟨by linarith only [hq],le_of_not_ge hn⟩
  calc
    _ ≤ c*ρ^2*Real.sqrt p := mul_le_of_le_one_right (by positivity) hd'
    _ ≤ c*ρ^2 := mul_le_of_le_one_right (by positivity) hz'
    _ ≤ c := hcρ
    _ ≤ δ := min_le_left _ _
    _ ≤ _ := hmid

#print axioms nearest
#print axioms quarter
#print axioms endpoint
#print axioms uniform
end
end HalfOrder.Near.Rate52
