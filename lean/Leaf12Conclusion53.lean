import Leaf12Trace53
import LeafPartTrace52

/-! A concrete twelve-coordinate middle certificate.
The analytic inputs remain explicit here and are supplied in Finite12Full53. -/

namespace HalfOrder.SortedChord52

theorem criterion12 : MiddleCriterion 11 :=
  Fast.Part.Trace.criterion (by decide : 18 ≤ 26) (by decide : 26 ≤ 34)
    (by decide : (11+1)+2 ≤ 2^4) Fast.Twelve53.trace12

theorem middle12 (height : Local51.HeightInput) {f : Cube 12 → Bool}
    (hf : Balanced f) (hnd : ¬ SignedDictator f) (inc : CubeIncreasing f) (sh : CubeShifted f)
    {p : ℝ} (hl : 1/500 ≤ p) (hu : p ≤ 1/20) : 0 < gap p f :=
  middle_of_criterion height criterion12 hf hnd inc sh hl hu

theorem active12 (height : Local51.HeightInput) {n : ℕ} {f : Cube n → Bool}
    (hf : Balanced f) (hnd : ¬ SignedDictator f) (hc : (activeCoordinates f).card ≤ 12)
    {p : ℝ} (hl : 1/500 ≤ p) (hu : p ≤ 1/20) : 0 < gap p f :=
  active_middle_of_criterion height criterion12 hf hnd hc hl hu

theorem active12_rho_claim (height : Local51.HeightInput) (near : NearClaim)
    (contact : Contact.DerivativeClaim) : ActiveRhoClaim 12 :=
  active_rho_claim_of_criterion height near contact criterion12

end HalfOrder.SortedChord52
