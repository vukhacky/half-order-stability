import HalfOrder.Cert.BernsteinIntegerRows
import HalfOrder.Cert.IntPowerSigns

namespace HalfOrder.Cert

open scoped BigOperators

set_option Elab.async false

def checkableAffineInt (n lo den : ℕ) (c : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n+1), c k*
    (if i ≤ k then (chooseByFactorials k i*lo^(k-i)*den^(n-k) : ℕ) else 0)

private theorem checkableAffineInt_eval (n lo den : ℕ) (c : ℕ → ℤ) (i : ℕ) :
    (checkableAffineInt n lo den c i : ℝ) = (affinePowerCoeff n lo 1 den (intPower c) i).eval := by
  unfold checkableAffineInt affinePowerCoeff
  rw [Int.cast_sum,eval_zsum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp [chooseByFactorials_eq,intPower,Zsqrt2.eval_mul,Zsqrt2.eval_fromInt,mul_comm]

def checkIntegerAffine (n lo den : ℕ) (c shift : ℕ → ℤ) : Bool :=
  decide (∀ i : Fin (n+1), shift i = checkableAffineInt n lo den c i)

def checkIntegerBernstein (n : ℕ) (c : ℕ → ℤ) : Bool :=
  decide (∀ i : Fin (n+1), 0 ≤ checkableBernsteinCoefficients n c i)

private theorem checkIntegerBernstein_sound {n : ℕ} {c : ℕ → ℤ}
    (h : checkIntegerBernstein n c = true) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ powerEval n (intPower c) t := by
  have hsign : ∀ i : Fin (n+1), 0 ≤ checkableBernsteinCoefficients n c i := of_decide_eq_true h
  have hBern : 0 ≤ bernEval n (elevatedControl n 1 1 (intPower c)) t := by
    unfold bernEval
    apply Finset.sum_nonneg
    intro i hi
    have h₀ := hsign ⟨i,Finset.mem_range.mp hi⟩
    have he : (elevatedControl n 1 1 (intPower c) i).eval =
        (checkableBernsteinCoefficients n c i : ℝ) := by
      rw [elevatedControl_eval,checkableBernsteinCoefficients_eq,integerBernsteinCoefficients_sum,Int.cast_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      split_ifs <;> simp [intPower,Zsqrt2.eval_fromInt,mul_comm]
    rw [he]
    exact mul_nonneg (mul_nonneg (by exact_mod_cast h₀) (pow_nonneg ht₀ _))
      (pow_nonneg (sub_nonneg.mpr ht₁) _)
  rw [elevated_eval] at hBern
  simpa only [powerEval,Nat.cast_one,one_pow,one_mul] using hBern

theorem checkedIntegerBernstein_on_interval {n lo den : ℕ} {c shift : ℕ → ℤ}
    (hd : 0 < den) (ha : checkIntegerAffine n lo den c shift = true)
    (hb : checkIntegerBernstein n shift = true) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 ≤ powerEval n (intPower c) (((lo : ℝ)+t)/(den : ℝ)) := by
  have hac : ∀ i : Fin (n+1), shift i=checkableAffineInt n lo den c i := of_decide_eq_true ha
  have hc : powerEval n (intPower shift) t = powerEval n (affinePowerCoeff n lo 1 den (intPower c)) t := by
    unfold powerEval
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [intPower,Zsqrt2.eval_fromInt,hac ⟨i,Finset.mem_range.mp hi⟩,checkableAffineInt_eval]
  have hs := checkIntegerBernstein_sound hb ht₀ ht₁
  rw [hc,affinePower_eval n lo 1 den hd.ne'] at hs
  have hd' : (0 : ℝ) < den := by exact_mod_cast hd
  apply nonneg_of_mul_nonneg_right _ (pow_pos hd' n)
  simpa only [Nat.cast_one,one_mul] using hs

end HalfOrder.Cert
