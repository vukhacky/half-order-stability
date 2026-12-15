import UnbalancedSingletonUp51354
import UnbalancedSingletonUp121054
import UnbalancedSingletonUp25b54
import UnbalancedSingletonUp50b54

/-! Complete singleton-family pilot over all four middle bands. The only
remaining analytic hypothesis is the already-established profile concavity,
kept explicit because its historical object is loaded by source replay. -/
namespace HalfOrder.UnbalancedBase54
open Middle
set_option Elab.async false

noncomputable def singletonUpper54 : Band→ℝ
  | .up513 => 10/2000
  | .up1210 => 25/2000
  | .up25b => 50/2000
  | .up50b => 100/2000

def SingletonConcavity54 : Prop :=
  ∀ band, ConcaveOn ℝ (Set.Icc 0 1)
    (fun u => radiusProfile band (singletonUpper54 band) (255/256) (Real.sqrt (1-u)))

theorem singleton_nine_all_bands54 (concavity : SingletonConcavity54)
    {band : Band} {p : ℝ} {f : Cube 9→Bool} (hp : band.Contains p)
    (hc : (trueInputs54 (Dual54.dual f)).card=1) :
    0<profileCost (radiusProfile band p) p f := by
  have hm : signedMean f=(255/256:ℝ) := by
    rw [signedMean_eq_dual_card54,hc]
    norm_num
  have hconc : ConcaveOn ℝ (Set.Icc 0 1)
      (fun u => radiusProfile band (singletonUpper54 band) (signedMean f) (Real.sqrt (1-u))) := by
    simpa only [hm] using concavity band
  have hscalar : ConcaveOn ℝ (Set.Icc 0 1)
      (fun u => radiusProfile band (singletonUpper54 band) (255/256) (Real.sqrt u)) := by
    simpa only [sub_sub_cancel] using concave_reflect01_54 (concavity band)
  have hpos := hp.positive
  cases band
  · have hleft := SingletonUp513.strip_left_positive hc hscalar
    exact hleft.trans_le (profile_strip_lower f (by norm_num) (by norm_num [Band.Contains] at hp ⊢; exact hp.1)
      hpos (by norm_num [Band.Contains] at hp ⊢; exact hp.2) (by norm_num) hconc)
  · have hleft := SingletonUp1210.strip_left_positive hc hscalar
    exact hleft.trans_le (profile_strip_lower f (by norm_num) (by norm_num [Band.Contains] at hp ⊢; exact hp.1)
      hpos (by norm_num [Band.Contains] at hp ⊢; exact hp.2) (by norm_num) hconc)
  · have hleft := SingletonUp25b.strip_left_positive hc hscalar
    exact hleft.trans_le (profile_strip_lower f (by norm_num) (by norm_num [Band.Contains] at hp ⊢; exact hp.1)
      hpos (by norm_num [Band.Contains] at hp ⊢; exact hp.2) (by norm_num) hconc)
  · have hleft := SingletonUp50b.strip_left_positive hc hscalar
    exact hleft.trans_le (profile_strip_lower f (by norm_num) (by norm_num [Band.Contains] at hp ⊢; exact hp.1)
      hpos (by norm_num [Band.Contains] at hp ⊢; exact hp.2) (by norm_num) hconc)

#print axioms singleton_nine_all_bands54
end HalfOrder.UnbalancedBase54
