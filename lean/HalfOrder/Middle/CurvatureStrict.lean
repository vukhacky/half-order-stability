import HalfOrder.Middle.CurvatureAnalysis
import HalfOrder.Middle.CurvatureCertificate

namespace HalfOrder.Middle

/-- The radius profile is strictly concave as a function of the noise value
throughout every middle band. -/
theorem strictly_concave_noise_profile {band : Band} {p m : ℝ}
    (hp : band.Contains p) (hm : -(83 / 100 : ℝ) ≤ m) (hm' : m ≤ 1) :
    StrictConcaveOn ℝ (Set.Icc 0 1)
      (fun u => radiusProfile band p m (Real.sqrt (1 - u))) :=
  strictly_concave_of_positive_curvature band p m fun _ hr =>
    curvature_polynomial_pos hp hm hm' hr

end HalfOrder.Middle
