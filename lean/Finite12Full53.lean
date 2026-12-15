import AllRhoRate52
import Critical52
import Leaf12Conclusion53
import ActiveConsequences52
import HalfOrder.Local51.Checked
import HalfOrder.Near.Coarse50Explicit
import HalfOrder.Near.N51.Regular
import HalfOrder.Near.Diag51.Diagonal
import HalfOrder.Near.N51.Cover51
import HalfOrder.Contact.Finite

/-! Closed finite-coordinate consequences with explicit analytic inputs.
The near-endpoint input is assembled here from the checked baseline rows. -/

namespace HalfOrder.SortedChord52.Certified12
set_option Elab.async false
set_option maxRecDepth 96000
set_option maxHeartbeats 160000000

theorem cover_checked :
    Near.Cluster.N51.Cover51.test Near.Coarse50Explicit.openKeys
      Near.Cluster.N51.Regular.keys Near.Cluster.N51.Diagonal.keys = true := by
  decide +kernel

theorem near_checked : NearClaim :=
  Near.Coarse50Explicit.near_of_open_rows
    (Near.Cluster.N51.Cover51.transfer Near.Coarse50Explicit.openKeys
      Near.Cluster.N51.Regular.keys Near.Cluster.N51.Diagonal.keys
      Near.Cluster.N51.Regular.checked Near.Cluster.N51.Diagonal.checked
      cover_checked)

theorem all_rho : ActiveRhoClaim 12 :=
  active12_rho_claim Local51.height_checked near_checked Contact.contact_derivative

theorem strict {n : ℕ} {f : Cube n → Bool} (hf : Balanced f)
    (hd : ¬SignedDictator f) (hc : (activeCoordinates f).card ≤ 12)
    {ρ : ℝ} (hl : 0 < ρ) (hu : ρ < 1) : 0 < gapRho ρ f :=
  all_rho.strict hf hd hc hl hu

theorem obstruction {n : ℕ} {f : Cube n → Bool} (hf : Balanced f)
    (hd : ¬SignedDictator f) {ρ : ℝ} (hl : 0 < ρ) (hu : ρ < 1)
    (hg : gapRho ρ f ≤ 0) : 12 < (activeCoordinates f).card :=
  all_rho.obstruction hf hd hl hu hg

theorem hellinger {n : ℕ} {f : Cube n → Bool} (hf : Balanced f)
    (hc : (activeCoordinates f).card ≤ 12) {ρ : ℝ}
    (hl : 0 ≤ ρ) (hu : ρ ≤ 1) :
    0 ≤ HighNoise.hellingerGapRho ρ f ∧
      (HighNoise.hellingerGapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f) :=
  all_rho.hellinger hf hc hl hu

theorem restriction_tree {n : ℕ} {f : Cube n → Bool}
    (tree : RestrictionTree 12 f) (ρ : ℝ) (hl : 0 ≤ ρ) (hu : ρ ≤ 1) :
    0 ≤ gapRho ρ f ∧ (gapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f) :=
  tree.full all_rho ρ hl hu

/-- Exact one-sided bound in the correlation convention. -/
theorem paper {n : ℕ} {f : Cube n → Bool} (hf : avg (indicator f) = 1/2)
    (hc : (activeCoordinates f).card ≤ 12) {ρ : ℝ} (hl : 0 ≤ ρ) (hu : ρ ≤ 1) :
    let lhs := avg (fun x => Real.sqrt (noise ((1-ρ)/2) (indicator f) x))
    let rhs := (Real.sqrt ((1-ρ)/2) + Real.sqrt ((1+ρ)/2))/2
    rhs ≤ lhs ∧ (lhs = rhs ↔ ρ=0 ∨ ρ=1 ∨
      ∃ i : Fin n, ∃ b : Bool, ∀ x : Cube n, f x = decide (x i = b)) := by
  have hh := all_rho n f ρ hf hc hl hu
  dsimp only
  rw [show (1+ρ)/2 = 1-((1-ρ)/2) by ring]
  exact ⟨sub_nonneg.mp hh.1, sub_eq_zero.symm.trans hh.2⟩

theorem bounded_dimension {n : ℕ} (hn : n ≤ 12) {f : Cube n → Bool}
    (hf : Balanced f) {ρ : ℝ} (hl : 0 ≤ ρ) (hu : ρ ≤ 1) :
    0 ≤ gapRho ρ f ∧ (gapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f) :=
  all_rho n f ρ hf ((Finset.card_le_univ _).trans (by simpa using hn)) hl hu

theorem compact_margin {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (f : Cube n → Bool), Balanced f → ¬SignedDictator f →
      (activeCoordinates f).card ≤ 12 →
      ∀ ρ ∈ Set.Icc ε (1-ε), δ ≤ gapRho ρ f :=
  all_rho.uniform_gap he

theorem global_reduction :
    HalfOrderClaim ↔ ∀ n, ∀ f : Cube n → Bool, ∀ p : ℝ, ¬GlobalContact52.Critical 12 f p :=
  GlobalContact52.reduction near_checked all_rho

theorem covered_rows : Near.Cluster.N51.Rows Near.Coarse50Explicit.openKeys :=
  Near.Cluster.N51.Cover51.transfer Near.Coarse50Explicit.openKeys
    Near.Cluster.N51.Regular.keys Near.Cluster.N51.Diagonal.keys
    Near.Cluster.N51.Regular.checked Near.Cluster.N51.Diagonal.checked cover_checked

theorem direct_rows : Near.NearDirectRows :=
  Near.Coarse50Final.direct_rows_of_remaining
    (Near.CoarseCoverage.missing_of_list_rows Near.Coarse50Explicit.exact_complement covered_rows)

/-- The explicit near-endpoint rate has no dimension restriction. -/
theorem endpoint_rate : Near.Rate52.Estimate :=
  Near.Rate52.estimate_of_grid (Near.four_grid_bound direct_rows 0)

theorem uniform_rate : Near.Rate52.UniformRate 12 :=
  Near.Rate52.uniform endpoint_rate all_rho

end HalfOrder.SortedChord52.Certified12
