import HalfOrder.Middle.CurvatureStrict
import UnbalancedSingletonPilot54

/-! Ordinary-source instantiation of the restored curvature certificate.
The singleton conclusion below has no remaining concavity premise. It is
one unbalanced family and does not assert the entire finite base. -/
namespace HalfOrder.UnbalancedBase54
open Middle
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem noise_profile_concave54 {band : Band} {p m : ℝ}
    (hp : band.Contains p) (hm : -(83/100 : ℝ) ≤ m) (hm' : m ≤ 1) :
    ConcaveOn ℝ (Set.Icc 0 1)
      (fun u => radiusProfile band p m (Real.sqrt (1-u))) :=
  (strictly_concave_noise_profile hp hm hm').concaveOn

theorem singleton_concavity54 : SingletonConcavity54 := by
  intro band
  apply noise_profile_concave54
  · cases band <;> norm_num [singletonUpper54,Band.Contains]
  · norm_num
  · norm_num

theorem singleton_nine_all_bands_unconditional54
    {band : Band} {p : ℝ} {f : Cube 9 → Bool} (hp : band.Contains p)
    (hc : (trueInputs54 (Dual54.dual f)).card=1) :
    0 < profileCost (radiusProfile band p) p f :=
  singleton_nine_all_bands54 singleton_concavity54 hp hc

#print axioms noise_profile_concave54
#print axioms singleton_concavity54
#print axioms singleton_nine_all_bands_unconditional54
end
end HalfOrder.UnbalancedBase54
