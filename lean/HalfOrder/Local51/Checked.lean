import HalfOrder.Local51.Extend
import HalfOrder.Middle.HeightFourAll
import HalfOrder.Middle.HeightRecurrence
import logs.HeightContrastCheckedRelease
import logs.HeightScalarFullAudit

namespace HalfOrder.Local51
open Middle HighNoise
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem height_checked : HeightInput :=
  height_input HeightFour.heightFourCertificate
    (heightRecurrence_of_scalar_contrast HeightScalarReplay.checkedHeightScalarCertificate
      HeightContrastReplay.checkedHeightContrastCertificate)

/-- A dimension-free one-sided bound for any balanced indicator and any signed
literal at normalized Hamming distance at most 1/32. -/
theorem local_gap {n : ℕ} {f d : Cube n → Bool}
    (hf : Balanced f) (hd : SignedDictator d) (he : distance f d ≤ 1/32)
    {p : ℝ} (hl : 1/500 ≤ p) (hu : p ≤ 1/20) :
    distance f d/12000 ≤ gap p f :=
  uniform_of_height height_checked hf hd he hl hu

theorem local_gap_scaled {n : ℕ} {f d : Cube n → Bool}
    (hf : Balanced f) (hd : SignedDictator d) (he : distance f d ≤ 1/32)
    {p : ℝ} (hl : 1/500 ≤ p) (hu : p ≤ 1/20) :
    (Real.sqrt p+Real.sqrt (1-p)-1)*distance f d/500 ≤ gap p f := by
  rw [show Real.sqrt p+Real.sqrt (1-p)-1 = 2*h p by unfold h;ring]
  exact bound_of_height height_checked hf hd he hl hu

theorem local_strict {n : ℕ} (hn : 0 < n) {f d : Cube n → Bool}
    (hf : Balanced f) (hd : SignedDictator d) (hnd : ¬ SignedDictator f)
    (he : distance f d ≤ 1/32) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 249/250) :
    0 < gapRho ρ f :=
  strict_high height_checked hn hf hd hnd he (p:=flipProbability ρ)
    (by unfold flipProbability;linarith only [h1]) (by unfold flipProbability;linarith only [h0])

#print axioms height_checked
#print axioms local_gap
#print axioms local_gap_scaled
#print axioms local_strict
end HalfOrder.Local51
