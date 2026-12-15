import HalfOrder.Cert.BandedCoreCompletion

namespace HalfOrder.Cert.Banded.Core

noncomputable section

/-- The checked block elimination gives the quadratic-form lower bound
and strict positivity for a nonzero vector of the appropriate length. -/
theorem checkChain_sound {d : Zsqrt2} {x : Sym2} {tail : List (Rect2 × Sym2)}
    (hd : 0 < d.eval) (hc : checkChain d x tail = true) (z : ℕ → ℝ × ℝ) :
    0 ≤ chainValue d x tail z ∧
      ((∃ i ≤ tail.length, z i ≠ 0) → 0 < chainValue d x tail z) := by
  induction tail generalizing d x z with
  | nil =>
    have h : (x.a.checkPos && (det2 x).checkPos) = true := hc
    obtain ⟨ha, hΔ⟩ := (Bool.and_eq_true _ _).mp h
    have ha' := Zsqrt2.checkPos_sound ha
    have hΔ' := Zsqrt2.checkPos_sound hΔ
    refine ⟨div_nonneg (blockQuad_nonneg ha' hΔ' _) hd.le, ?_⟩
    rintro ⟨i, hi, hz⟩
    have hi' : i = 0 := Nat.eq_zero_of_le_zero hi
    subst i
    exact div_pos (blockQuad_pos ha' hΔ' hz) hd
  | cons head tail ih =>
    rcases head with ⟨y, next⟩
    have h : (x.a.checkPos && (det2 x).checkPos &&
      checkChain (det2 x) (reduce2 d (det2 x) x y next) tail) = true := hc
    obtain ⟨hleft, htail⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨ha, hΔ⟩ := (Bool.and_eq_true _ _).mp hleft
    have ha' := Zsqrt2.checkPos_sound ha
    have hΔ' := Zsqrt2.checkPos_sound hΔ
    exact chain_of_tail hd ha' hΔ' (ih hΔ' htail (fun i => z (i + 1)))

private theorem sameSym_sound {x y : Sym2} (h : sameSym x y = true) : x = y := by
  have hh : (decide (x.a = y.a) && decide (x.b = y.b) && decide (x.c = y.c)) = true := h
  obtain ⟨hab, hc⟩ := (Bool.and_eq_true _ _).mp hh
  obtain ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp hab
  have ha' := of_decide_eq_true ha
  have hb' := of_decide_eq_true hb
  have hc' := of_decide_eq_true hc
  cases x; cases y; simp_all

private theorem scaled_blockQuad (g : Zsqrt2) (x : Sym2) (z : ℝ × ℝ) :
    blockQuad (scaleSym g x) z = g.eval * blockQuad x z := by
  simp only [blockQuad, quadratic, scaleSym, Zsqrt2.eval_mul]
  ring

private theorem scaled_chainValue (g d : Zsqrt2) (x : Sym2)
    (tail : List (Rect2 × Sym2)) (z : ℕ → ℝ × ℝ) (hg : g.eval ≠ 0) :
    chainValue (g * d) (scaleSym g x) tail z = chainValue d x tail z := by
  have heq : blockQuad (scaleSym g x) (z 0) / (g * d).eval = blockQuad x (z 0) / d.eval := by
    rw [scaled_blockQuad, Zsqrt2.eval_mul, mul_div_mul_left _ _ hg]
  cases tail with
  | nil => exact heq
  | cons head tail =>
    rcases head with ⟨y, next⟩
    simp only [chainValue, heq]

theorem checkNormalized_sound {d : Zsqrt2} {x : Sym2} {tail : List (Rect2 × Sym2)}
    {trace : List NormalizedStep} (hd : 0 < d.eval)
    (hc : checkNormalized d x tail trace = true) (z : ℕ → ℝ × ℝ) :
    0 ≤ chainValue d x tail z ∧
      ((∃ i ≤ tail.length, z i ≠ 0) → 0 < chainValue d x tail z) := by
  induction tail generalizing d x trace z with
  | nil =>
    cases trace with
    | nil => exact checkChain_sound hd (tail := []) hc z
    | cons step rest => simp [checkNormalized] at hc
  | cons head tail ih =>
    rcases head with ⟨y, next⟩
    cases trace with
    | nil => simp [checkNormalized] at hc
    | cons step rest =>
      simp only [checkNormalized, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨ha, hΔ⟩, hg⟩, hden⟩, hmat⟩, htail⟩ := hc
      have ha' := Zsqrt2.checkPos_sound ha
      have hΔ' := Zsqrt2.checkPos_sound hΔ
      have hg' : 0 < (Zsqrt2.fromInt step.scale).eval := by
        rw [Zsqrt2.eval_fromInt]
        exact_mod_cast hg
      have hd' : 0 < step.denom.eval := by
        have hp : 0 < (Zsqrt2.fromInt step.scale * step.denom).eval := by
          rw [hden]
          exact hΔ'
        rw [Zsqrt2.eval_mul] at hp
        exact pos_of_mul_pos_right hp hg'.le
      have ht := ih hd' htail (fun i => z (i + 1))
      rw [← scaled_chainValue (Zsqrt2.fromInt step.scale) _ _ _ _ hg'.ne', hden,
        sameSym_sound hmat] at ht
      exact chain_of_tail hd ha' hΔ' ht

end
end HalfOrder.Cert.Banded.Core
