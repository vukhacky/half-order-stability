import UnbalancedNineG2Up513Family54

/-! A complete exact non-singleton leaf certificate. The support interval
and cardinality restriction remain explicit; this is one leaf and one band,
not the complete dimension-nine base. -/
namespace HalfOrder.UnbalancedBase54.NineG2Up513
open SortedChord52 SortedChord52.IntegerLeaf SortedChord52.Fast Middle TransitionInterval
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem leaf_strip_positive_fast54 (L U : Finset (Cube 9))
    (hl : mask L=lowerMask) (hu : mask U=upperMask)
    (f : Cube 9→Bool) {p : ℝ} (hp : Band.up513.Contains p)
    (hLA : L⊆trueInputs54 (Dual54.dual f))
    (hAU : trueInputs54 (Dual54.dual f)⊆U)
    (hcard : (trueInputs54 (Dual54.dual f)).card≤4) :
    0<profileCost (radiusProfile .up513 p) p f := by
  have hLcard : L.card=3 := by
    rw [←total_mask L,hl]
    decide +kernel
  have hlo : 3≤(trueInputs54 (Dual54.dual f)).card := by
    rw [←hLcard]
    exact Finset.card_le_card hLA
  have hmean (r : ℝ) (hr : r∈Set.Icc (0:ℝ) 1) :
      radiusProfile .up513 (10/2000) (505/512) r-decode meanError≤
        radiusProfile .up513 (10/2000) (signedMean f) r := by
    rw [signedMean_eq_dual_card54]
    rw [show (1-2*((((trueInputs54 (Dual54.dual f)).card : ℝ))/(2:ℝ)^9))=
      1-2*((trueInputs54 (Dual54.dual f)).card : ℝ)/512 by norm_num;ring]
    exact mean_error_sound (p:=10/2000) hlo hcard hr
  have hpositive := leaf_family_positive L (trueInputs54 (Dual54.dual f)) U hl hu hLA hAU hcard
  simp_rw [sparse_trueInputs_mass54 (by norm_num : 0<2000) (by norm_num : 4≤2000)] at hpositive
  apply commonGridProfile54_positive (N:=64) (t:=quarticKnot54 64) (a:=4/2000)
    (b:=10/2000) (center:=505/512) (error:=decode meanError) (by norm_num) f original_concave
    (quarticKnot54_strictMono (by norm_num)) (quarticKnot54_zero 64)
    (quarticKnot54_last (by norm_num)) (by norm_num)
  · norm_num [Band.Contains] at hp ⊢
    exact hp.1
  · norm_num [Band.Contains] at hp
    linarith [hp.1]
  · norm_num [Band.Contains] at hp ⊢
    exact hp.2
  · norm_num
  · exact hmean
  · exact hpositive

#print axioms leaf_strip_positive_fast54
end
end HalfOrder.UnbalancedBase54.NineG2Up513
