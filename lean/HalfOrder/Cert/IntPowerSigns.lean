import HalfOrder.Cert.Projection

open scoped BigOperators

namespace HalfOrder.Cert

def intPower (c : ℕ → ℤ) (k : ℕ) : Zsqrt2 := Zsqrt2.fromInt (c k)

def powerSignCheck (n : ℕ) (a : ℕ → Zsqrt2) : Bool :=
  decide (∀ j : Fin (n + 1),
    let c := elevatedControl n 1 1 a j.val
    c.im = 0 ∧ 0 ≤ c.re)

theorem powerSignCheck_sound {n : ℕ} {a : ℕ → Zsqrt2}
    (h : powerSignCheck n a = true) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ powerEval n a t := by
  have hcontrols := of_decide_eq_true h
  have hb : 0 ≤ bernEval n (elevatedControl n 1 1 a) t := by
    unfold bernEval
    apply Finset.sum_nonneg
    intro j hj
    obtain ⟨hi, hr⟩ := hcontrols ⟨j, Finset.mem_range.mp hj⟩
    have he : 0 ≤ (elevatedControl n 1 1 a j).eval := by
      simp only [Zsqrt2.eval, Zsqrt2.toQsqrt2, Qsqrt2.eval,
        hi, Int.cast_zero, Rat.cast_zero, zero_mul, add_zero]
      exact_mod_cast hr
    exact mul_nonneg (mul_nonneg he (pow_nonneg ht₀ _))
      (pow_nonneg (sub_nonneg.mpr ht₁) _)
  rw [elevated_eval] at hb
  simpa only [Nat.cast_one, one_pow, one_mul, powerEval] using hb

theorem powerSignCheck_affine {n lo slope d : ℕ} {a : ℕ → Zsqrt2} (hd : 0 < d)
    (h : powerSignCheck n (affinePowerCoeff n lo slope d a) = true)
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ powerEval n a (((lo : ℝ) + (slope : ℝ)*t)/(d : ℝ)) := by
  have hp := powerSignCheck_sound h ht₀ ht₁
  rw [affinePower_eval n lo slope d hd.ne'] at hp
  exact nonneg_of_mul_nonneg_right hp
    (pow_pos (by exact_mod_cast hd : (0 : ℝ) < (d : ℝ)) n)

def reflectedPower (c : ℕ → ℤ) (j : ℕ) : Zsqrt2 := intPower (fun i => (-1)^i * c i) j

theorem reflectedPower_eval (n : ℕ) (c : ℕ → ℤ) (t : ℝ) :
    powerEval n (reflectedPower c) t = powerEval n (intPower c) (-t) := by
  unfold powerEval
  apply Finset.sum_congr rfl
  intro j _
  simp only [reflectedPower, intPower, Zsqrt2.eval_fromInt, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one]
  rw [show -t = (-1 : ℝ) * t by ring, mul_pow]
  ring

theorem intPower_nonneg_symmetric {n : ℕ} {c : ℕ → ℤ}
    (hpos : powerSignCheck n (intPower c) = true) (hneg : powerSignCheck n (reflectedPower c) = true)
    {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ powerEval n (intPower c) y := by
  rcases le_total 0 y with h | h
  · exact powerSignCheck_sound hpos h hy.2
  · have h₀ : 0 ≤ -y := neg_nonneg.mpr h
    have h₁ : -y ≤ 1 := by linarith [hy.1]
    simpa only [reflectedPower_eval, neg_neg] using powerSignCheck_sound hneg h₀ h₁

end HalfOrder.Cert
