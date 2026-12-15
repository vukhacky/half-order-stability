import HalfOrder.Near.Coarse50Final
import HalfOrder.Near.FilteredList50

namespace HalfOrder.Near.Coarse50Explicit
open Coarse50Final CoarseCoverage VectorGrid
set_option Elab.async false
set_option maxRecDepth 96000
set_option maxHeartbeats 150000000

theorem open_count : openKeys.length = 1027 := by decide +kernel

theorem disjoint_and_distinct : (certifiedKeys ++ openKeys).Nodup :=
  (Coarse96.fresh_sound (l:=certifiedKeys ++ openKeys) (m:=0) (by decide +kernel)).1

theorem open_physical : physicalKeys openKeys = true := by decide +kernel

theorem exact_complement : remaining certifiedKeys = openKeys.toFinset :=
  remaining_eq_list disjoint_and_distinct open_physical (remaining_count.trans open_count.symm)

theorem remaining_iff :
    Remaining ↔ ∀ i j : ℤ, (i,j) ∈ openKeys → PointBound grid96Knots i j :=
  missing_iff_list exact_complement

theorem near_of_open_rows (h : Coarse96.Rows openKeys) : NearClaim :=
  near_of_remaining (missing_of_list_rows exact_complement h)

theorem remaining_iff_screened :
    Remaining ↔ SpectralScreen.Screened openKeys :=
  SpectralScreen.missing_iff_screened exact_complement

theorem near_of_screened (h : SpectralScreen.Screened openKeys) : NearClaim :=
  near_of_remaining (remaining_iff_screened.mpr h)

/-- Every coarse induction step with at most four active coordinates
is closed. The usual induction hypotheses at smaller dimensions remain. -/
theorem coarse_active_four (i j : ℤ) (hj : 8 ≤ j) (N : ℕ)
    (ih : ∀ n<N, ∀ l : Fin 4, (gridLevel l).BoundAt n (fun _ => True))
    (f : Cube N → Bool) (ξ : ℝ) (hξ : ξ ∈ Set.Ioc (0:ℝ) 1)
    (hf : CubeIncreasing f) (hs : CubeShifted f) (hc : grid96Knots.ContainsState f i j)
    (hk : (activeCoordinates f).card ≤ 4) :
    grid96Knots.cellTarget i j (signedMean (indicator f)) (headInfluence f) ξ ≤
      W ((ξ*(cutoff:ℝ))^2) (indicator f) := by
  by_cases hm : (i,j) ∈ certifiedKeys
  · exact point_of_row certified_rows hm N ih f ξ hξ hf hs hc
  have hmem : (i,j) ∈ remaining certifiedKeys := remaining_mem.mpr ⟨⟨hj,hc.1⟩,hm⟩
  rw [exact_complement,List.mem_toFinset] at hmem
  have h := (SpectralScreen.allowed_of_state hmem (by omega) hf hs hc).2 3 (by decide) hk
  rw [List.length_eq_zero_iff.mp candidates4] at h
  exact (List.not_mem_nil h).elim

#print axioms coarse_active_four
#print axioms remaining_iff_screened
#print axioms near_of_screened
#print axioms open_count
#print axioms disjoint_and_distinct
#print axioms open_physical
#print axioms exact_complement
#print axioms remaining_iff
#print axioms near_of_open_rows
end HalfOrder.Near.Coarse50Explicit
