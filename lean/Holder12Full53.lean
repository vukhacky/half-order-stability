import Walsh12Full53
import HolderMassGeneral53

/-! Closed finite12 specialization of the generic neighbourhood and
Walsh-projection extension. This module is built only after the finite12
certificate and its full all-correlation interface have been checked. -/
namespace HalfOrder.SortedChord52.Certified12.Holder53
open HighNoise
set_option Elab.async false
set_option maxHeartbeats 3200000
noncomputable section

abbrev radius (c : ℝ) := HolderGeneral53.radius 12 c
abbrev LargeMass (c : ℝ) {n : ℕ} (f : Cube n → Bool) := HolderGeneral53.LargeMass 12 c f

theorem constants : ∃ c : ℝ, 0 < c ∧ HolderGeneral53.Holds 12 c :=
  HolderGeneral53.neighborhood_of_rate Local51.height_checked near_checked
    Contact.contact_derivative tree_distance

theorem mass_reduction :
    ∃ c : ℝ, 0 < c ∧ HolderGeneral53.Holds 12 c ∧
    (∀ {n : ℕ} {f : Cube n → Bool}, Balanced f → ¬LargeMass c f →
      Sharp f ∧ Sharp (fun y => !f y) ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        0 ≤ hellingerGapRho ρ f ∧
        (hellingerGapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f)) ∧
    (HalfOrderClaim ↔ ∀ n, ∀ f : Cube n → Bool, ∀ p : ℝ,
      LargeMass c f → ¬GlobalContact52.Critical 12 f p) :=
  HolderGeneral53.mass_reduction (by norm_num) Local51.height_checked near_checked
    Contact.contact_derivative all_rho tree_distance

theorem edit_factor : HolderGeneral53.editFactor 12 = 1024 := by
  norm_num [HolderGeneral53.editFactor]

#print axioms constants
#print axioms mass_reduction
end
end HalfOrder.SortedChord52.Certified12.Holder53
