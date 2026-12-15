import HalfOrder.Middle.FaceGap

/-! Exact gap at a split into two literals. The disagreement fraction of
different signed literals is at least one half, giving a dimension-free bound. -/
namespace HalfOrder.Near.Rate52

set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section

private theorem literal_noise {n : ℕ} {g : Cube n → Bool} (p : ℝ)
    (hg : SignedDictator g) (x : Cube n) :
    noise p (indicator g) x = if g x then 1-p else p := by
  obtain ⟨j,b,hj⟩ := hg
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    have hs (a : Bool) : sliceAt j a (indicator g) =
        fun _ => if a=b then 1 else 0 := by
      funext y
      rw [sliceAt_apply_insertNth]
      simp [indicator,hj]
    have h := noise_sliceAt p (indicator g) j (x j) (x ∘ j.succAbove)
    change sliceAt j (x j) (noise p (indicator g)) (x ∘ j.succAbove) = _ at h
    rw [sliceAt_apply_insertNth,insertNth_restore,Function.update_eq_self,
      hs,hs,noise_const,noise_const] at h
    rw [h,hj]
    cases b <;> cases x j <;> simp

/-- Gain in the sum over the two possible observations of a differing pair. -/
def literalIncrement (p : ℝ) : ℝ :=
  Real.sqrt (2*p*(1-p)) + Real.sqrt (1-2*p*(1-p)) -
    (Real.sqrt p + Real.sqrt (1-p))

private theorem literal_pair (p : ℝ) (l r : Bool) :
    let a := if l then 1-p else p
    let b := if r then 1-p else p
    Real.sqrt ((1-p)*a+p*b) + Real.sqrt ((1-p)*b+p*a) -
      (Real.sqrt a + Real.sqrt b) = literalIncrement p * (if l=r then 0 else 1) := by
  have e₀ : (1-p)*p+p*p = p := by ring
  have e₁ : (1-p)*(1-p)+p*(1-p) = 1-p := by ring
  have e₂ : (1-p)*p+p*(1-p) = 2*p*(1-p) := by ring
  have e₃ : (1-p)*(1-p)+p*p = 1-2*p*(1-p) := by ring
  cases l <;> cases r <;> simp [e₀,e₁,e₂,e₃,literalIncrement]
  ring

/-- Both faces have zero gap. The entire gap comes from the observations
where their literal values disagree. -/
theorem literal_mix_identity {n : ℕ} {f : Cube (n+1) → Bool} {i : Fin (n+1)} (p : ℝ)
    (hl : SignedDictator (face f i false)) (hr : SignedDictator (face f i true)) :
    2*gap p f = literalIncrement p *
      avg (fun x => if face f i false x = face f i true x then 0 else 1) := by
  let a := noise p (indicator (face f i false))
  let b := noise p (indicator (face f i true))
  let F := fun x => Real.sqrt (noise p (indicator f) x)
  let u := fun x => Real.sqrt (a x) + Real.sqrt (b x)
  let v := fun x => sliceAt i false F x + sliceAt i true F x
  have pt (x : Cube n) : v x - u x = literalIncrement p *
      (if face f i false x = face f i true x then 0 else 1) := by
    have he (c : Bool) :
        sliceAt i c F x = Real.sqrt ((1-p)*noise p (indicator (face f i c)) x +
          p*noise p (indicator (face f i (!c))) x) :=
      congrArg Real.sqrt (noise_sliceAt p (indicator f) i c x)
    unfold v
    rw [he,he]
    change Real.sqrt ((1-p)*a x+p*b x) + Real.sqrt ((1-p)*b x+p*a x) -
      (Real.sqrt (a x) + Real.sqrt (b x)) = _
    unfold a b
    rw [literal_noise p hl,literal_noise p hr]
    exact literal_pair p _ _
  have ha : avg u = 2 * dictatorValue p := by
    have h₀ := gap_signedDictator p hl
    have h₁ := gap_signedDictator p hr
    unfold gap at h₀ h₁
    unfold u a b
    rw [avg_add]
    linarith only [h₀,h₁]
  have hb : avg v = 2 * gap p f + 2 * dictatorValue p := by
    unfold v
    rw [avg_add]
    change _ = 2 * (avg F - dictatorValue p) + 2 * dictatorValue p
    linarith only [avg_sliceAt F i]
  calc
    _ = avg v - avg u := by rw [hb,ha]; ring
    _ = _ := by
      rw [← avg_sub,← avg_mul_left]
      exact congrArg avg (funext pt)

theorem literal_disagreement {n : ℕ} {g h : Cube n → Bool}
    (hl : SignedDictator g) (hr : SignedDictator h) (hne : g ≠ h) :
    1/2 ≤ avg (fun x => if g x = h x then 0 else 1) := by
  obtain ⟨j,a,hj⟩ := hl
  obtain ⟨k,b,hk⟩ := hr
  by_cases e : j=k
  · subst k
    have hab : a ≠ b := by
      intro he
      subst b
      exact hne (funext fun x => (hj x).trans (hk x).symm)
    have hd (x : Cube n) : g x ≠ h x := by
      rw [hj,hk]
      cases a <;> cases b <;> cases x j <;> simp at hab ⊢
    simp only [if_neg (hd _), avg_const]
    norm_num
  let w : Cube n → ℝ := fun x => if g x = h x then 0 else 1
  have hf (x : Cube n) : g (cubeFlip j x) = !(g x) := by
    rw [hj,hj]
    cases a <;> cases hx : x j <;> simp [cubeFlip,hx]
  have hh (x : Cube n) : h (cubeFlip j x) = h x := by
    rw [hk,hk]
    simp [cubeFlip,Function.update_of_ne (Ne.symm e)]
  have he (x : Cube n) : w x + w (cubeFlip j x) = 1 := by
    unfold w
    rw [hf,hh]
    cases g x <;> cases h x <;> simp
  have hav : avg (fun x => w x + w (cubeFlip j x)) = 1 := by
    rw [funext he,avg_const]
  rw [avg_add,avg_cubeFlip] at hav
  change 1/2 ≤ avg w
  linarith only [hav]

theorem literal_increment_lower {p : ℝ} (hp : 0 < p)
    (hu : p ≤ (4473/100000:ℝ)^2) :
    Real.sqrt p / 10 ≤ literalIncrement p := by
  have hp' : p ≤ 1/400 := by linarith only [hu]
  have hs : Real.sqrt p ≤ 1/20 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [hp'])
  have hpp := mul_le_mul_of_nonneg_left hp' hp.le
  have ha : (6/5:ℝ)*Real.sqrt p ≤ Real.sqrt (2*p*(1-p)) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,Real.sq_sqrt hp.le]
    nlinarith only [hpp,hp]
  have hb : 1-2*p ≤ Real.sqrt (1-2*p*(1-p)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hpp,hp]
  have hc : Real.sqrt (1-p) ≤ 1 :=
    (Real.sqrt_le_left zero_le_one).mpr (by linarith only [hp])
  have hd : 2*p ≤ Real.sqrt p/10 := by
    nlinarith only [Real.sq_sqrt hp.le,mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg p)]
  unfold literalIncrement
  linarith only [ha,hb,hc,hd]

/-- The lower bound is uniform in dimension, including opposite orientations
of the same coordinate. -/
theorem literal_mix_uniform {n : ℕ} {f : Cube (n+1) → Bool} {i : Fin (n+1)} {p : ℝ}
    (hp : 0 < p) (hu : p ≤ (4473/100000:ℝ)^2)
    (hl : SignedDictator (face f i false)) (hr : SignedDictator (face f i true))
    (hne : face f i false ≠ face f i true) :
    Real.sqrt p / 40 ≤ gap p f := by
  have h := mul_le_mul (literal_increment_lower hp hu)
    (literal_disagreement hl hr hne) (by norm_num)
    ((show 0 ≤ Real.sqrt p/10 by positivity).trans (literal_increment_lower hp hu))
  linarith only [h,literal_mix_identity p hl hr]

theorem literal_mix {n : ℕ} {f : Cube (n+1) → Bool} {i : Fin (n+1)} {p : ℝ}
    (hp : 0 < p) (hu : p ≤ (4473/100000:ℝ)^2)
    (hl : SignedDictator (face f i false)) (hr : SignedDictator (face f i true))
    (hne : face f i false ≠ face f i true) :
    Real.sqrt p / (2000 * (2:ℝ)^(n+1)) ≤ gap p f := by
  have h : (1:ℝ) ≤ 2^(n+1) := one_le_pow₀ (by norm_num)
  exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg p) (by norm_num : (0:ℝ)<40)
    (by linarith only [h])).trans (literal_mix_uniform hp hu hl hr hne)

#print axioms literal_mix_identity
#print axioms literal_mix_uniform
#print axioms literal_mix

end
end HalfOrder.Near.Rate52
