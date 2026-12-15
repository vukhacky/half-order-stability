import CUC54.CU53BroadM437500U593750L250000U500000Typed
import CUC54.CU53BroadM437500U593750L500000U750000Typed
import CUC54.CU53C1044L750000U1000000Typed
import Coupled53.AffineChartFamily53
import Coupled53.Chart1049Geometry53
import ResidualStep52

namespace HalfOrder.Middle.TransitionRelease.MixedEdge1044Cache54
open N51 Coupled53 Affine53
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section

private abbrev S0 := Affine53.Data.CU53BroadM437500U593750L250000U500000.slice
private theorem cap0 (m : ℝ) : cap rat S0 m = AffineCover.sharpCap1049 m := by
  norm_num [S0,Affine53.Data.CU53BroadM437500U593750L250000U500000.slice,cap,rat,AffineCover.sharpCap1049]
  <;> ring

private abbrev S1 := Affine53.Data.CU53BroadM437500U593750L500000U750000.slice
private theorem cap1 (m : ℝ) : cap rat S1 m = AffineCover.sharpCap1049 m := by
  norm_num [S1,Affine53.Data.CU53BroadM437500U593750L500000U750000.slice,cap,rat,AffineCover.sharpCap1049]
  <;> ring

private abbrev S2 := Affine53.Data.CU53C1044L750000U1000000.slice
private theorem cap2 (m : ℝ) : cap rat S2 m = AffineCover.sharpCap1049 m := by
  norm_num [S2,Affine53.Data.CU53C1044L750000U1000000.slice,cap,rat,AffineCover.sharpCap1049]
  <;> ring

theorem exclude {cell : Cell} (o : Observation .up50b cell) (hi : ProductInterior o)
    (hm : signedMean o.f ∈ Set.Icc (small 437500) (small 468750))
    (hr : cell.ratioIndex.val = 2) : False := by
  have hm₀ : signedMean o.f ∈ Set.Icc (7/16:ℝ) (15/32:ℝ) := by
    have ht := hm
    norm_num [small_eq] at ht ⊢
    exact ht
  have hmrange : signedMean o.f ∈ Set.Icc (35/128:ℝ) (91/128) := by
    constructor <;> linarith only [hm₀.1,hm₀.2]
  have hx₀ := AffineChartFamily53.observation_bounds o hr hmrange
  let g := AffineCover.sharpCap1049 (signedMean o.f)
  have hxg : g/4 ≤ HalfOrder.influence o.f o.i ∧ HalfOrder.influence o.f o.i ≤ g := hx₀
  have hg : g ≤ (119/2048:ℝ) := by
    dsimp only [g]
    rw [Chart1049Geometry53.cap_formula]
    linarith only [hm₀.1]
  have hh : h o.p ∈ Set.Icc (small 72767) (small 99144) := by
    have ht := height_mem o.noise
    norm_num [heightLo,heightHi,small_eq] at ht ⊢
    exact ht
  have hm0 : signedMean o.f ∈ Set.Icc (small 437500) (small 593750) := by
    norm_num [small_eq]
    constructor <;> linarith only [hm₀.1,hm₀.2]
  have hm1 : signedMean o.f ∈ Set.Icc (small 437500) (small 593750) := by
    norm_num [small_eq]
    constructor <;> linarith only [hm₀.1,hm₀.2]
  have hm2 : signedMean o.f ∈ Set.Icc (small 437500) (small 468750) := by
    norm_num [small_eq]
    constructor <;> linarith only [hm₀.1,hm₀.2]
  by_cases hx0 : HalfOrder.influence o.f o.i ≤ g*(1/2:ℝ)
  · apply Affine53.Data.CU53BroadM437500U593750L250000U500000.CacheData54.blocked o hi hm0 hh
    · change HalfOrder.influence o.f o.i ≤ small 29053
      norm_num [small_eq]
      linarith only [hx0,hg]
    · change cap rat S0 (signedMean o.f) * small 250000 ≤ HalfOrder.influence o.f o.i
      rw [cap0]
      change g * small 250000 ≤ HalfOrder.influence o.f o.i
      norm_num [small_eq]
      linarith only [hxg.1]
    · change HalfOrder.influence o.f o.i ≤ cap rat S0 (signedMean o.f) * small 500000
      rw [cap0]
      change HalfOrder.influence o.f o.i ≤ g * small 500000
      norm_num [small_eq]
      linarith only [hx0]
  · have hx0lo : g*(1/2:ℝ) ≤ HalfOrder.influence o.f o.i := le_of_lt (lt_of_not_ge hx0)
    by_cases hx1 : HalfOrder.influence o.f o.i ≤ g*(3/4:ℝ)
    · apply Affine53.Data.CU53BroadM437500U593750L500000U750000.CacheData54.blocked o hi hm1 hh
      · change HalfOrder.influence o.f o.i ≤ small 43580
        norm_num [small_eq]
        linarith only [hx1,hg]
      · change cap rat S1 (signedMean o.f) * small 500000 ≤ HalfOrder.influence o.f o.i
        rw [cap1]
        change g * small 500000 ≤ HalfOrder.influence o.f o.i
        norm_num [small_eq]
        linarith only [hx0lo]
      · change HalfOrder.influence o.f o.i ≤ cap rat S1 (signedMean o.f) * small 750000
        rw [cap1]
        change HalfOrder.influence o.f o.i ≤ g * small 750000
        norm_num [small_eq]
        linarith only [hx1]
    · have hx1lo : g*(3/4:ℝ) ≤ HalfOrder.influence o.f o.i := le_of_lt (lt_of_not_ge hx1)
      apply Affine53.Data.CU53C1044L750000U1000000.CacheData54.blocked o hi hm2 hh
      · change HalfOrder.influence o.f o.i ≤ small 58106
        norm_num [small_eq]
        linarith only [hxg.2,hg]
      · change cap rat S2 (signedMean o.f) * small 750000 ≤ HalfOrder.influence o.f o.i
        rw [cap2]
        change g * small 750000 ≤ HalfOrder.influence o.f o.i
        norm_num [small_eq]
        linarith only [hx1lo]
      · change HalfOrder.influence o.f o.i ≤ cap rat S2 (signedMean o.f) * small 1000000
        rw [cap2]
        change HalfOrder.influence o.f o.i ≤ g * small 1000000
        norm_num [small_eq]
        linarith only [hxg.2]

#print axioms exclude

theorem closed1044 : Closed52 (1044 : Fin 1143) := by
  unfold Closed52
  rw [show remainingChart (1044 : Fin 1143) = (.up50b, (⟨187,by decide⟩ : Cell)) from rfl]
  intro o hi
  apply exclude o hi ?_ (by decide +kernel)
  rw [o.mean_eq]
  norm_num [small_eq,chartMean,Cell.meanIndex,meanAt,knot,meanKnots,transitionLabelBlend]
  constructor <;> linarith only [o.a_mem.1,o.a_mem.2]
#print axioms closed1044
end
end HalfOrder.Middle.TransitionRelease.MixedEdge1044Cache54
