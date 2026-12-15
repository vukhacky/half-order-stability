import HolderGeneral53
import LinearProjectGeneral53
import TreeGeneral53
import GlobalContact52

/-! The stronger perturbation modulus transfers any certified finite
leaf bound k to a uniform Walsh-projection threshold in all dimensions. -/
namespace HalfOrder.SortedChord52.HolderGeneral53
open HighNoise Near.Rate52
set_option Elab.async false
set_option maxHeartbeats 3400000
noncomputable section

variable {k n : ℕ} {f : Cube n → Bool}

def editFactor (k : ℕ) : ℝ := (2:ℝ)^k/4

theorem editFactor_pos (k : ℕ) : 0 < editFactor k := by
  unfold editFactor
  positivity

def LargeMass (k : ℕ) (c : ℝ) (f : Cube n → Bool) : Prop :=
  ∀ D : Finset (Fin n), n-k ≤ D.card → radius k c/editFactor k < projectionMass f D

theorem projection_small (hk : 0 < k) {c : ℝ} (h : Holds k c)
    (hf : Balanced f) (D : Finset (Fin n)) (hD : n-k ≤ D.card)
    (hm : projectionMass f D ≤ radius k c/editFactor k) :
    Sharp f ∧ Sharp (fun y => !f y) ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        0 ≤ hellingerGapRho ρ f ∧
        (hellingerGapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f) := by
  obtain ⟨g,t,he⟩ := projection_edit_linear53 hk (GlobalContact52.dim_pos hf) f D hD
  have hs : editFactor k * projectionMass f D ≤ radius k c := by
    simpa only [mul_comm] using (le_div_iff₀ (editFactor_pos k)).mp hm
  obtain ⟨_,_,_,sharp,comp,hell⟩ := h hf t (he.trans hs)
  exact ⟨sharp,comp,hell⟩

theorem extension (hk : 0 < k) {c : ℝ} (h : Holds k c)
    (hf : Balanced f) (hs : ¬LargeMass k c f) :
    Sharp f ∧ Sharp (fun y => !f y) ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        0 ≤ hellingerGapRho ρ f ∧
        (hellingerGapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f) := by
  unfold LargeMass at hs
  push_neg at hs
  obtain ⟨D,hD,hm⟩ := hs
  exact projection_small hk h hf D hD hm

theorem mass_reduction (hk : 0 < k) (height : Local51.HeightInput)
    (near : NearClaim) (contact : Contact.DerivativeClaim)
    (finite : ActiveRhoClaim k) (rate : TreeDistanceRate k) :
    ∃ c : ℝ, 0 < c ∧ Holds k c ∧
    (∀ {n : ℕ} {f : Cube n → Bool}, Balanced f → ¬LargeMass k c f →
      Sharp f ∧ Sharp (fun y => !f y) ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        0 ≤ hellingerGapRho ρ f ∧
        (hellingerGapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f)) ∧
    (HalfOrderClaim ↔ ∀ n, ∀ f : Cube n → Bool, ∀ p : ℝ,
      LargeMass k c f → ¬GlobalContact52.Critical k f p) := by
  obtain ⟨c,hc,h⟩ := neighborhood_of_rate height near contact rate
  have reduction := GlobalContact52.reduction near finite
  refine ⟨c,hc,h,fun {_} {_} hf hs => extension hk h hf hs,?_,?_⟩
  · exact fun hh n f p _ => reduction.mp hh n f p
  · intro ha
    apply reduction.mpr
    intro n f p hcrit
    by_cases hs : LargeMass k c f
    · exact ha n f p hs hcrit
    have h0 : 0 < 1-2*p := by linarith only [hcrit.right_lt]
    have h1 : 1-2*p < 1 := by
      have q := hcrit.left_lt
      unfold GlobalContact52.left at q
      linarith only [q]
    have hz : gapRho (1-2*p) f = 0 := by
      rw [gapRho,show flipProbability (1-2*p) = p by unfold flipProbability;ring,hcrit.zero]
    have he := ((extension hk h hcrit.balanced hs).1 _ h0.le h1.le).2.mp hz
    exact hcrit.nonliteral ((he.resolve_left h0.ne').resolve_left h1.ne)

theorem mass_reduction_of_finite (hk : 0 < k) (height : Local51.HeightInput)
    (near : NearClaim) (contact : Contact.DerivativeClaim)
    (endpoint : FreeEndpoint) (finite : ActiveRhoClaim k) :
    ∃ c : ℝ, 0 < c ∧ Holds k c ∧
    (∀ {n : ℕ} {f : Cube n → Bool}, Balanced f → ¬LargeMass k c f →
      Sharp f ∧ Sharp (fun y => !f y) ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
        0 ≤ hellingerGapRho ρ f ∧
        (hellingerGapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f)) ∧
    (HalfOrderClaim ↔ ∀ n, ∀ f : Cube n → Bool, ∀ p : ℝ,
      LargeMass k c f → ¬GlobalContact52.Critical k f p) :=
  mass_reduction hk height near contact finite
    (treeRate_of_finite53 endpoint finite).distance_rate

#print axioms projection_small
#print axioms extension
#print axioms mass_reduction
#print axioms mass_reduction_of_finite
end
end HalfOrder.SortedChord52.HolderGeneral53
