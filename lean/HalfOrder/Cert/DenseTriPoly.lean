import HalfOrder.Cert.DenseTriPolyCore
import HalfOrder.Cert.DensePoly

namespace HalfOrder.Cert

namespace DenseTriPoly
open DensePoly

noncomputable def eval₃ (a b c : ℝ) (p : DenseTriPoly) : ℝ :=
  eval (DenseBiPoly.eval₂ b c) a p

@[simp] theorem eval_c (a b c : ℝ) (r : Zsqrt2) : eval₃ a b c (DenseTriPoly.c r) = r.eval := by
  simp [eval₃, DenseTriPoly.c]

@[simp] theorem eval_x (a b c : ℝ) : eval₃ a b c x = a := by
  unfold eval₃ x
  apply eval_variableCore
  · simp [DenseBiPoly.eval₂]
  · simp [DenseBiPoly.eval₂, Zsqrt2.eval_one, eval_one]

@[simp] theorem eval_y (a b c : ℝ) : eval₃ a b c y = b := by
  simp [eval₃, y]

@[simp] theorem eval_z (a b c : ℝ) : eval₃ a b c z = c := by
  simp [eval₃, z]

@[simp] theorem eval_add₃ (a b c : ℝ) (p q : DenseTriPoly) :
    eval₃ a b c (p + q) = eval₃ a b c p + eval₃ a b c q :=
  eval_add _ (DenseBiPoly.eval_add₂ b c) _ _ _

@[simp] theorem eval_mul₃ (a b c : ℝ) (p q : DenseTriPoly) :
    eval₃ a b c (p * q) = eval₃ a b c p * eval₃ a b c q :=
  eval_mul _ (by simp [DenseBiPoly.eval₂]) (DenseBiPoly.eval_add₂ b c)
    (DenseBiPoly.eval_mul₂ b c) _ _ _

theorem eval_normalize (a b c : ℝ) (p : DenseTriPoly) : eval₃ a b c p.normalize = eval₃ a b c p := by
  unfold eval₃ normalize
  rw [eval_trim _ (by simp [DenseBiPoly.eval₂]), eval_map]
  simp only [DenseBiPoly.eval_normalize]

end DenseTriPoly
end HalfOrder.Cert
