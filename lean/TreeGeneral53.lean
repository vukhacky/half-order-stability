import TreeRate52

/-! The tree transfer works for every finite leaf-coordinate bound.
It is conditional only on the corresponding absolute stability theorem. -/
namespace HalfOrder.SortedChord52
open HighNoise Near.Rate52
set_option Elab.async false
set_option maxHeartbeats 3200000
noncomputable section

theorem treeSpectral_of_absolute53 {k : ℕ} (ha : AbsoluteRate k) :
    TreeSpectralRate k := by
  obtain ⟨u,hu,hab⟩ := ha
  let c : ℝ := min (1/32) (u/(4*(k:ℝ)+1))
  have hc : 0 < c := lt_min (by norm_num) (by positivity)
  have hψ := root_penalty_concave (show c ≤ 1/32 from min_le_left _ _)
  have hcu : 4*(k:ℝ)*c ≤ u := by
    have hd : 0 < 4*(k:ℝ)+1 := by positivity
    have hbound : c ≤ u/(4*(k:ℝ)+1) := min_le_right _ _
    have hmul := (le_div_iff₀ hd).mp hbound
    nlinarith only [hmul,hc]
  refine ⟨c,hc,?_⟩
  intro n f t
  have hn : 0 < n := by
    cases n with
    | zero => exact (not_balanced_zero f t.balanced).elim
    | succ => exact Nat.succ_pos _
  obtain ⟨d,hd,hD⟩ := distance_to_deficit hn t.balanced
  refine ⟨d,hd,?_⟩
  intro ρ hl hr
  let p := flipProbability ρ
  have hp : 0 ≤ p := by unfold p flipProbability; linarith only [hr]
  have hq : p ≤ 1/2 := by unfold p flipProbability; linarith only [hl]
  have base : ∀ {m : ℕ} {g : Cube m → Bool}, Balanced g →
      (activeCoordinates g).card ≤ k → c * spectralDeficit p g ≤ gap p g := by
    intro m g hb hs
    by_cases hg : SignedDictator g
    · rw [spectral_dictator p hg,gap_signedDictator p hg,mul_zero]
    have h1 := mul_le_mul_of_nonneg_left (spectral_cap hb hs hl hr) hc.le
    have h2 := mul_le_mul_of_nonneg_right hcu
      (show 0 ≤ ρ^2 * Real.sqrt ((1-ρ)/2) from
        mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    change c * spectralDeficit (flipProbability ρ) g ≤ gapRho ρ g
    nlinarith only [h1,h2,hab hb hg hs ρ hl hr]
  have hv : 0 ≤ spectralDeficit p f := by
    have h0 : 0 ≤ (1-ρ^2)*ρ^2*distance f d :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hl hr)) (sq_nonneg _))
        (distance_nonneg _ _)
    unfold p
    linarith only [h0,hD ρ hl hr]
  have h0 := t.penalty hψ hp hq base
  have h1 := t.penalty_compl hψ hp hq base
  have h2 : 2*c*spectralDeficit p f ≤ bothGaps p f := by
    unfold bothGaps
    linarith only [h0,h1]
  have h3 := sum_le_hellinger hp (hq.trans (by norm_num)) f
    ((show 0 ≤ 2*c*spectralDeficit p f by positivity).trans h2)
  exact ⟨hD ρ hl hr,h0,h1,h2.trans h3⟩

theorem treeRate_of_finite53 {k : ℕ} (endpoint : FreeEndpoint)
    (finite : ActiveRhoClaim k) : TreeSpectralRate k :=
  treeSpectral_of_absolute53 (absolute endpoint finite)

#print axioms treeSpectral_of_absolute53
#print axioms treeRate_of_finite53
end
end HalfOrder.SortedChord52
