import HalfOrder.Cert.ChainScalar
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators

namespace HalfOrder.Cert

/-- A matrix is contractive for the finite Euclidean quadratic norm. -/
def DotContraction {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) : Prop :=
  ∀ x : ι → ℝ, dotProduct (C *ᵥ x) (C *ᵥ x) ≤ dotProduct x x

private theorem dot_mulVec_both {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ)
    (x y : ι → ℝ) :
    dotProduct (C *ᵥ x) (C *ᵥ y) = dotProduct x ((Cᴴ * C) *ᵥ y) := by
  conv_rhs =>
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mulVec_mulVec,
      dotProduct_mulVec, Matrix.vecMul_transpose]

/-- The defect of a contraction has a Gram factor. -/
private theorem exists_contraction_defect {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℝ) (hC : DotContraction C) :
    ∃ D : Matrix ι ι ℝ, ∀ x y : ι → ℝ,
      dotProduct (C *ᵥ x) (C *ᵥ y) + dotProduct (D *ᵥ x) (D *ᵥ y) = dotProduct x y := by
  classical
  have hdef : (1 - Cᴴ * C).PosSemidef := by
    constructor
    · exact Matrix.isHermitian_one.sub (Matrix.isHermitian_transpose_mul_self C)
    · intro x
      have hstar : star x = x := by ext i; exact star_trivial _
      rw [hstar, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec, ← dot_mulVec_both]
      exact sub_nonneg.mpr (hC x)
  obtain ⟨D, hD⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hdef
  refine ⟨D, fun x y => ?_⟩
  rw [dot_mulVec_both, dot_mulVec_both, ← hD, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.one_mulVec]
  ring

/-- Simultaneously realize adjacent contractive pairings as Euclidean pairings.
Each level preserves its original inner products. -/
theorem chain_lift {ι : Type u} [Fintype ι] {m : ℕ}
    (C : Fin m → Matrix ι ι ℝ) (hC : ∀ i, DotContraction (C i)) :
    ∃ (κ : Type u) (fκ : Fintype κ) (E : Fin (m + 1) → (ι → ℝ) → κ → ℝ),
      letI := fκ
      (∀ i x y, dotProduct (E i x) (E i y) = dotProduct x y) ∧
      (∀ (i : Fin m) x y, dotProduct (E i.castSucc x) (E i.succ y) =
        dotProduct x (C i *ᵥ y)) := by
  induction m with
  | zero =>
    exact ⟨ι, inferInstance, fun _ x => x, fun _ _ _ => rfl, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨κ, fκ, E, hE, hlink⟩ := ih (fun i => C i.castSucc) (fun i => hC i.castSucc)
    letI := fκ
    obtain ⟨D, hD⟩ := exists_contraction_defect (C (Fin.last m)) (hC (Fin.last m))
    let E' (i : Fin (m + 2)) (x : ι → ℝ) : κ ⊕ ι → ℝ :=
      Fin.lastCases
        (Sum.elim (E (Fin.last m) (C (Fin.last m) *ᵥ x)) (D *ᵥ x))
        (fun j => Sum.elim (E j x) (fun _ => 0)) i
    refine ⟨κ ⊕ ι, inferInstance, E', ?_, ?_⟩
    · intro i x y
      induction i using Fin.lastCases with
      | last => simpa only [E', Fin.lastCases_last, sumElim_dotProduct_sumElim, hE] using hD x y
      | cast j =>
        simp only [E', Fin.lastCases_castSucc, sumElim_dotProduct_sumElim, hE]
        simp [dotProduct]
    · intro i x y
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.succ_last, E', Fin.lastCases_last, Fin.lastCases_castSucc,
          sumElim_dotProduct_sumElim, hE]
        simp [dotProduct]
      | cast j =>
        simp only [Fin.succ_castSucc, E', Fin.lastCases_castSucc, sumElim_dotProduct_sumElim,
          hlink]
        simp [dotProduct]

noncomputable section

/-- The vector-valued chain with a contraction at each off-diagonal pairing. -/
def chainForm {ι : Type*} [Fintype ι] {m d : ℕ}
    (D : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ)
    (M : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (C : Fin m → Matrix ι ι ℝ) (v : Fin (m + 1) → Fin d → ι → ℝ) : ℝ :=
  (∑ i, ∑ p, ∑ q, D i p q * dotProduct (v i p) (v i q)) +
    (∑ i, ∑ p, ∑ q, M i p q * dotProduct (v i.castSucc q) (C i *ᵥ v i.succ p))

private theorem chainForm_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] {m d : ℕ}
    (D : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ)
    (M : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (C : Fin m → Matrix ι ι ℝ) (v : Fin (m + 1) → Fin d → ι → ℝ)
    (E : Fin (m + 1) → (ι → ℝ) → κ → ℝ)
    (hE : ∀ i x y, dotProduct (E i x) (E i y) = dotProduct x y)
    (hlink : ∀ (i : Fin m) x y, dotProduct (E i.castSucc x) (E i.succ y) =
      dotProduct x (C i *ᵥ y)) :
    chainForm D M C v = ∑ a : κ, scalarChainForm D M (fun i p => E i (v i p) a) := by
  have hdiag (i : Fin (m + 1)) (p q : Fin d) :
      dotProduct (v i p) (v i q) = ∑ a : κ, E i (v i p) a * E i (v i q) a :=
    (hE i _ _).symm
  have hoff (i : Fin m) (p q : Fin d) :
      dotProduct (v i.castSucc q) (C i *ᵥ v i.succ p) =
        ∑ a : κ, E i.castSucc (v i.castSucc q) a * E i.succ (v i.succ p) a :=
    (hlink i _ _).symm
  unfold chainForm scalarChainForm
  rw [Finset.sum_add_distrib]
  congr 1
  · simp only [hdiag, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro a _
    ring
  · simp only [hoff, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro a _
    ring

/-- Positive definiteness of a finite scalar chain transfers to its
contractively coupled vector-valued realization. -/
theorem chainForm_positive {ι : Type*} [Fintype ι] {m d : ℕ}
    (D : Fin (m + 1) → Matrix (Fin d) (Fin d) ℝ)
    (M : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (C : Fin m → Matrix ι ι ℝ) (hC : ∀ i, DotContraction (C i))
    (hM : ∀ x : Fin (m + 1) → Fin d → ℝ, x ≠ 0 → 0 < scalarChainForm D M x)
    (v : Fin (m + 1) → Fin d → ι → ℝ) :
    0 ≤ chainForm D M C v ∧
      ((∃ i p, v i p ≠ 0) → 0 < chainForm D M C v) := by
  obtain ⟨κ, fκ, E, hE, hlink⟩ := chain_lift C hC
  letI := fκ
  rw [chainForm_eq_sum D M C v E hE hlink]
  have hn (a : κ) : 0 ≤ scalarChainForm D M (fun i p => E i (v i p) a) := by
    by_cases hz : (fun i p => E i (v i p) a) = 0
    · rw [hz]
      simp [scalarChainForm]
    · exact (hM _ hz).le
  refine ⟨Finset.sum_nonneg (fun a _ => hn a), ?_⟩
  rintro ⟨i, p, hp⟩
  have hEne : E i (v i p) ≠ 0 := by
    intro he
    have h := hE i (v i p) (v i p)
    rw [he, zero_dotProduct] at h
    exact hp (dotProduct_self_eq_zero.mp h.symm)
  have hsome : ∃ a : κ, (fun j q => E j (v j q) a) ≠ 0 := by
    by_contra! hz
    apply hEne
    funext a
    exact congrFun (congrFun (hz a) i) p
  obtain ⟨a, ha⟩ := hsome
  exact Finset.sum_pos' (fun b _ => hn b) ⟨a, Finset.mem_univ a, hM _ ha⟩

end

end HalfOrder.Cert
