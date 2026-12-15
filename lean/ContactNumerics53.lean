import ContactCriticalReduction53
import ContactExtensionScalar53
import ContactExt53.C0Interval53
import ContactExt53.TailInterval53
import ContactExt53.PointwiseInterval53
import ContactExt53.BlockInterval53

namespace HalfOrder.Contact.Extension53
open Set
set_option Elab.async false
set_option maxHeartbeats 500000

/-- Every field is discharged by a checked exact certificate or an analytic proof. -/
theorem contactNumerics53 : ContactNumerics := by
  intro v hv
  exact ⟨alpha_pos_interval hv,gamma0_lower_interval hv,c0_pos_interval53 hv,
    majorant_interval hv,rhoStar_upper_interval hv,pointwise_interval53 hv,
    block_interval53 hv,tail7_interval53 hv,tail8_interval53 hv⟩

/-- Negative derivative at every contact in [9/10,1801/2000]. -/
theorem contactDerivative53 : DerivativeClaim :=
  derivativeClaim_of_numerics contactNumerics53

theorem critical_flip_lt53 {k n : ℕ} {f : Cube n → Bool} {p : ℝ}
    (hc : GlobalContact52.Critical k f p) : p < 199/4000 :=
  critical_flip_lt contactNumerics53 hc

/-- This is a reduction to the remaining obstruction, not its elimination. -/
theorem narrowed_reduction53 {k : ℕ} (near : NearClaim)
    (finite : SortedChord52.ActiveRhoClaim k) : HalfOrderClaim ↔
      ∀ n, ∀ f : Cube n → Bool, ∀ p : ℝ, ¬NarrowCritical k f p :=
  narrowed_reduction near finite contactNumerics53

#print axioms contactNumerics53
#print axioms contactDerivative53
#print axioms critical_flip_lt53
#print axioms narrowed_reduction53
end HalfOrder.Contact.Extension53
