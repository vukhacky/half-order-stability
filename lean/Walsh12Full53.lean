import Finite12Full53
import TreeGeneral53
import LiteralMix52
import ReverseSplit52

/-! The same constant works in all ambient dimensions and for all depths
of finite balanced restriction trees, including the Walsh support test. -/
namespace HalfOrder.SortedChord52.Certified12
open HighNoise Near.Rate52
set_option Elab.async false
set_option maxHeartbeats 3000000

theorem free_rate : FreeEndpoint := free_endpoint endpoint_rate reverse_split literal_mix

theorem absolute_rate : AbsoluteRate 12 := absolute free_rate all_rho

theorem tree_spectral : TreeSpectralRate 12 :=
  treeSpectral_of_absolute53 absolute_rate

theorem tree_distance : TreeDistanceRate 12 :=
  tree_spectral.distance_rate

theorem tree_hellinger {n : ℕ} {f : Cube n → Bool} (t : RestrictionTree 12 f)
    {ρ : ℝ} (hl : 0 ≤ ρ) (hu : ρ ≤ 1) :
    0 ≤ hellingerGapRho ρ f ∧ (hellingerGapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f) :=
  tree_spectral.hellinger all_rho t hl hu

/-- H is allowed to depend on f. The empty coefficient is included. -/
theorem hit_full {n : ℕ} {f : Cube n → Bool} (h : Hit 12 f)
    {ρ : ℝ} (hl : 0 ≤ ρ) (hu : ρ ≤ 1) :
    (0 ≤ gapRho ρ f ∧ (gapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f)) ∧
    (0 ≤ hellingerGapRho ρ f ∧ (hellingerGapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f)) :=
  ⟨h.full all_rho ρ hl hu,tree_hellinger h.tree hl hu⟩

theorem hit_distance :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} {f : Cube n → Bool}, Hit 12 f →
    ∃ d : Cube n → Bool, SignedDictator d ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
      let b := c*(1-ρ^2)*ρ^2*distance f d
      b ≤ gapRho ρ f ∧ b ≤ gapRho ρ (fun y => !f y) ∧ 2*b ≤ hellingerGapRho ρ f := by
  obtain ⟨c,hc,h⟩ := tree_distance
  exact ⟨c,hc,fun {_} {_} ht => h ht.tree⟩

theorem correlation_immune {n : ℕ} {f : Cube n → Bool} (hf : Balanced f)
    (hv : ∀ A : Finset (Fin n), A.Nonempty → A.card ≤ n-12 →
      walshCoeff (fun x => boolSign (f x)) A = 0)
    {ρ : ℝ} (hl : 0 ≤ ρ) (hu : ρ ≤ 1) :
    0 ≤ gapRho ρ f ∧ (gapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f) :=
  (hit_full (Hit.of_correlation_immunity hf hv) hl hu).1

theorem dimension13 {f : Cube 13 → Bool} (hf : Balanced f) {i : Fin 13}
    (hi : walshCoeff (fun x => boolSign (f x)) {i} = 0)
    {ρ : ℝ} (hl : 0 ≤ ρ) (hu : ρ ≤ 1) :
    (0 ≤ gapRho ρ f ∧ (gapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f)) ∧
    (0 ≤ hellingerGapRho ρ f ∧ (hellingerGapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f)) :=
  hit_full ((hit_succ_iff (k:=12)).mpr ⟨hf,i,hi⟩) hl hu

/-- Every coordinate projection of order at least n-12 must contain a
nonzero nonconstant coefficient of a minimal critical example. -/
theorem critical_projection {n : ℕ} {f : Cube n → Bool} {p : ℝ}
    (h : GlobalContact52.Critical 12 f p)
    (D : Finset (Fin n)) (hd : n-12 ≤ D.card) :
    ∃ A ⊆ D, A.Nonempty ∧ walshCoeff (fun x => boolSign (f x)) A ≠ 0 := by
  by_contra! ha
  apply h.no_tree
  apply Hit.tree
  apply hit_iff_vanishing_projection.mpr
  refine ⟨D,hd,?_⟩
  intro A hA
  rcases A.eq_empty_or_nonempty with rfl|hne
  · rw [walshCoeff_empty]
    exact avg_boolSign_of_balanced h.balanced
  · exact ha A hA hne

end HalfOrder.SortedChord52.Certified12
