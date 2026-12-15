import LeafClaims52
import HalfOrder.HighNoise.Hellinger
import HalfOrder.Middle.FaceGap

namespace HalfOrder.SortedChord52
open HighNoise Middle

set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem active_complement {n : ℕ} (f : Cube n → Bool) :
    activeCoordinates (fun x => !f x) = activeCoordinates f := by
  ext i
  rw [mem_activeCoordinates,mem_activeCoordinates]
  have h : influence (fun x => !f x) i = influence f i := by
    unfold influence
    congr 1
    funext x
    dsimp only
    cases hx : f x <;> cases hy : f (cubeFlip i x) <;> simp [hx,hy]
  rw [h]

theorem ActiveRhoClaim.strict {k n : ℕ} (h : ActiveRhoClaim k)
    {f : Cube n → Bool} (hf : Balanced f) (hd : ¬SignedDictator f)
    (hc : (activeCoordinates f).card ≤ k)
    {ρ : ℝ} (hl : 0 < ρ) (hu : ρ < 1) : 0 < gapRho ρ f := by
  have q := h n f ρ hf hc hl.le hu.le
  apply lt_of_le_of_ne q.1
  intro hz
  rcases q.2.mp hz.symm with h|h|h
  · exact hl.ne' h
  · exact hu.ne h
  · exact hd h

/-- Any interior counterexample must use more active coordinates. -/
theorem ActiveRhoClaim.obstruction {k n : ℕ} (h : ActiveRhoClaim k)
    {f : Cube n → Bool} (hf : Balanced f) (hd : ¬SignedDictator f)
    {ρ : ℝ} (hl : 0 < ρ) (hu : ρ < 1) (hg : gapRho ρ f ≤ 0) :
    k < (activeCoordinates f).card := by
  by_contra! hc
  exact not_lt_of_ge hg (h.strict hf hd hc hl hu)

theorem ActiveRhoClaim.hellinger {k n : ℕ} (h : ActiveRhoClaim k)
    {f : Cube n → Bool} (hf : Balanced f) (hc : (activeCoordinates f).card ≤ k)
    {ρ : ℝ} (hl : 0 ≤ ρ) (hu : ρ ≤ 1) :
    0 ≤ hellingerGapRho ρ f ∧
      (hellingerGapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f) := by
  have hc' : (activeCoordinates (fun x => !f x)).card ≤ k := by
    rw [active_complement]
    exact hc
  exact hellinger_from_half_pair hf hl hu (h n f ρ hf hc hl hu)
    (h n _ ρ (complement_balanced hf) hc' hl hu).1

/-- A finite derivation by balanced restrictions and valid compressions. -/
inductive RestrictionTree (k : ℕ) : {n : ℕ} → (Cube n → Bool) → Prop where
  | leaf {n} {f : Cube n → Bool} (hf : Balanced f)
      (hc : (activeCoordinates f).card ≤ k) : RestrictionTree k f
  | split {n} {f : Cube (n+1) → Bool} (i : Fin (n+1))
      (left : RestrictionTree k (face f i false))
      (right : RestrictionTree k (face f i true)) : RestrictionTree k f
  | compress {n} {f g : Cube n → Bool}
      (path : Relation.ReflTransGen CompressionStep f g)
      (child : RestrictionTree k g) : RestrictionTree k f

theorem RestrictionTree.balanced {k n : ℕ} {f : Cube n → Bool}
    (t : RestrictionTree k f) : Balanced f := by
  induction t with
  | leaf hf _ => exact hf
  | @split n f i _ _ hl hr =>
    unfold Balanced
    rw [avg_sliceAt _ i]
    change (avg (indicator (face f i false)) + avg (indicator (face f i true)))/2 = _
    rw [show avg (indicator (face f i false)) = 1/2 from hl,
        show avg (indicator (face f i true)) = 1/2 from hr]
    norm_num
  | compress h _ ih => exact (compressionPath_avg_eq h).symm.trans ih

theorem RestrictionTree.interior {k n : ℕ} (hc : ActiveRhoClaim k)
    {f : Cube n → Bool} (t : RestrictionTree k f)
    {p : ℝ} (hp : 0 < p) (hu : p < 1/2) :
    0 ≤ gap p f ∧ (gap p f = 0 → SignedDictator f) := by
  induction t with
  | @leaf n f hf hs =>
    have h₀ : 0 < 1-2*p := by linarith only [hu]
    have h₁ : 1-2*p < 1 := by linarith only [hp]
    have hh := hc n f (1-2*p) hf hs h₀.le h₁.le
    rw [gapRho,show flipProbability (1-2*p)=p by unfold flipProbability;ring] at hh
    exact ⟨hh.1,fun hz => (((hh.2.mp hz).resolve_left h₀.ne').resolve_left h₁.ne)⟩
  | @split n f i _ _ hl hr =>
    obtain ⟨h,j⟩ := gap_faces_le_rigid f i hp hu
    refine ⟨by linarith [hl.1,hr.1], fun he => ?_⟩
    have heq := j (by linarith [hl.1,hr.1])
    have hd := hl.2 (by linarith [hr.1])
    exact (eq_liftFace_of_faces_eq heq).symm ▸ (signedDictator_liftFace_iff i _).mpr hd
  | @compress n f g h _ ih =>
    have ho := compressionPath_objective_le h hp.le hu.le strictConcaveOn_sqrt_Icc.concaveOn
    have hg : gap p g ≤ gap p f := sub_le_sub_right ho (dictatorValue p)
    refine ⟨ih.1.trans hg, fun he => ?_⟩
    have hz : gap p g = 0 := le_antisymm (hg.trans_eq he) ih.1
    have hobj : noiseObjective p Real.sqrt g = noiseObjective p Real.sqrt f :=
      sub_left_injective (hz.trans he.symm)
    exact cubeSymmetryPath_signedDictator_reverse
      (compressionPath_eq_symmetry h hp hu strictConcaveOn_sqrt_Icc hobj) (ih.2 hz)

theorem RestrictionTree.full {k n : ℕ} (hc : ActiveRhoClaim k)
    {f : Cube n → Bool} (t : RestrictionTree k f) (ρ : ℝ) (hl : 0 ≤ ρ) (hu : ρ ≤ 1) :
    0 ≤ gapRho ρ f ∧ (gapRho ρ f = 0 ↔ ρ=0 ∨ ρ=1 ∨ SignedDictator f) := by
  rcases hl.eq_or_lt with h|h
  · subst ρ
    have ho : gapRho 0 f = 0 := gap_endpoints t.balanced (.inr (by norm_num [flipProbability]))
    simp [ho]
  rcases hu.eq_or_lt with h'|h'
  · subst ρ
    have ho : gapRho 1 f = 0 := gap_endpoints t.balanced (.inl (by norm_num [flipProbability]))
    simp [ho]
  have hp : 0 < flipProbability ρ := by unfold flipProbability; linarith only [h']
  have hq : flipProbability ρ < 1/2 := by unfold flipProbability; linarith only [h]
  have ha := t.interior hc hp hq
  exact ⟨ha.1,fun hs => .inr (.inr (ha.2 hs)),
    fun hs => gap_signedDictator _ ((hs.resolve_left h.ne').resolve_left h'.ne)⟩

#print axioms ActiveRhoClaim.obstruction
#print axioms ActiveRhoClaim.hellinger
#print axioms RestrictionTree.full
end HalfOrder.SortedChord52
