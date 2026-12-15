import PBC54Q.PB54D2PilotTyped

/-! The complete positive-volume pilot stated with explicit rational bounds.
The auxiliary rectangular influence bound in the generated wrapper follows
from these bounds. This is a proper sub-box, not closure of chart 1050. -/
namespace HalfOrder.Middle.N51.Coupled54.PolynomialBonus54.Data.PB54D2Pilot.Qualified
open Pack TransitionRelease
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option autoImplicit false

private theorem cap_eq (m : ℝ) :
    Coupled53.Affine53.cap rat slice m = 175/1024-m/8 := by
  norm_num [Coupled53.Affine53.cap, slice, rat]
  ring

theorem explicit_box_obstruction54 {c : Cell} (o : Observation .up50b c) (hi : ProductInterior o)
    (hm : signedMean o.f ∈ Set.Icc (496093/1000000 : ℝ) (1/2))
    (hh : h o.p ∈ Set.Icc (72767/1000000 : ℝ) (74415/1000000))
    (hlow : (175/1024-signedMean o.f/8)*(31/32) ≤ HalfOrder.influence o.f o.i)
    (hhigh : HalfOrder.influence o.f o.i ≤ 175/1024-signedMean o.f/8) : False := by
  apply Coupled54.PolynomialBonus54.Data.PB54D2Pilot.Qualified.blocked o hi
  · norm_num [tile, small, rat]
    exact hm
  · norm_num [tile, small, rat, Set.mem_Icc] at hh ⊢
    exact hh
  · change HalfOrder.influence o.f o.i ≤ (108887 : ℝ)/1000000
    linarith [hm.1]
  · rw [cap_eq]
    norm_num [slice, small, rat]
    exact hlow
  · rw [cap_eq]
    norm_num [slice, small, rat]
    exact hhigh

#print axioms explicit_box_obstruction54
end
end HalfOrder.Middle.N51.Coupled54.PolynomialBonus54.Data.PB54D2Pilot.Qualified
