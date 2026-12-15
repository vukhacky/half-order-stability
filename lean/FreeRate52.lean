import AllRhoRate52

/-! Removing the monotonicity and shifting assumptions at the near endpoint.
A compression path can hit a dictator. Immediately before it does, there is
a balanced split. One can then recurse on either nonliteral face, or use the
strict gain from mixing distinct literals. This argument pays a factor two
per dimension. Passing to an active core removes the inactive coordinates. -/
namespace HalfOrder.Near.Rate52
open HighNoise SortedChord52
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section

def ReverseSplit : Prop :=
  ∀ {n : ℕ} {f g : Cube (n+1) → Bool}, CompressionStep f g → ¬SignedDictator f →
    SignedDictator g → ∃ i, Balanced (face f i false) ∧ Balanced (face f i true)

def LiteralMix : Prop :=
  ∀ {n : ℕ} {f : Cube (n+1) → Bool} {i : Fin (n+1)} {p : ℝ},
    0 < p → p ≤ (4473/100000:ℝ)^2 →
    SignedDictator (face f i false) → SignedDictator (face f i true) →
    face f i false ≠ face f i true → Real.sqrt p / (2000 * (2:ℝ)^(n+1)) ≤ gap p f

theorem atom {n : ℕ} {f d : Cube n → Bool} (hf : ¬SignedDictator f)
    (hd : SignedDictator d) : 1/(2:ℝ)^n ≤ distance f d := by
  have hn : f ≠ d := fun he => hf (he.symm ▸ hd)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hn
  unfold distance avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hl := Finset.single_le_sum (f:=fun y => if f y = d y then (0:ℝ) else 1)
    (s:=Finset.univ) (fun y _ => by dsimp only; split <;> norm_num) (Finset.mem_univ x)
  simpa only [if_neg hx] using hl

theorem first_hit {n : ℕ} {f g : Cube n → Bool}
    (path : Relation.ReflTransGen CompressionStep f g) (hf : ¬SignedDictator f)
    (hg : SignedDictator g) :
    ∃ u v, Relation.ReflTransGen CompressionStep f u ∧ CompressionStep u v ∧
      ¬SignedDictator u ∧ SignedDictator v := by
  induction path with
  | refl => exact (hf hg).elim
  | @tail u v h step ih =>
    by_cases hu : SignedDictator u
    · exact ih hu
    · exact ⟨u,v,h,step,hu,hg⟩

theorem dimension_rate (est : Estimate) (splitter : ReverseSplit) (mix : LiteralMix)
    {p : ℝ} (hp : 0 < p) (hu : p ≤ (4473/100000:ℝ)^2) :
    ∀ {n : ℕ} {f : Cube n → Bool}, Balanced f → ¬SignedDictator f →
      Real.sqrt p / (2000*(2:ℝ)^n) ≤ gap p f := by
  have hp' : p < 1/2 := hu.trans_lt (by norm_num)
  intro n
  induction n with
  | zero => exact fun {f} hf _ => (not_balanced_zero f hf).elim
  | succ n ih =>
    intro f hf hnd
    obtain ⟨g,path,hi,hs⟩ := exists_compression_terminal f
    have mono {u : Cube (n+1) → Bool} (e : Relation.ReflTransGen CompressionStep f u) :
        gap p u ≤ gap p f :=
      sub_le_sub_right (compressionPath_objective_le e hp.le hp'.le
        strictConcaveOn_sqrt_Icc.concaveOn) (dictatorValue p)
    by_cases hdict : SignedDictator g
    · obtain ⟨u,v,path',step,hu',hv⟩ := first_hit path hnd hdict
      apply le_trans _ (mono path')
      obtain ⟨i,hl,hr⟩ := splitter step hu' hv
      have hadd := (gap_faces_le_rigid u i hp hp').1
      let r := Real.sqrt p / (2000*(2:ℝ)^n)
      have he : Real.sqrt p / (2000*(2:ℝ)^(n+1)) = r/2 := by
        unfold r
        rw [pow_succ,← mul_assoc,div_mul_eq_div_div]
      have hnonneg {a : Cube n → Bool} (ha : Balanced a) : 0 ≤ gap p a := by
        by_cases h : SignedDictator a
        · exact le_of_eq (gap_signedDictator p h).symm
        · exact le_trans (by positivity) (ih ha h)
      by_cases dl : SignedDictator (face u i false)
      · by_cases dr : SignedDictator (face u i true)
        · apply mix hp hu dl dr
          intro heq
          apply hu'
          rw [eq_liftFace_of_faces_eq heq]
          exact (signedDictator_liftFace_iff _ _).mpr dl
        · rw [he]
          have h : r ≤ gap p (face u i true) := ih hr dr
          linarith only [h,hadd,hnonneg hl]
      · rw [he]
        have h : r ≤ gap p (face u i false) := ih hl dl
        linarith only [h,hadd,hnonneg hr]
    · apply le_trans _ (mono path)
      have hb : Balanced g := (compressionPath_avg_eq path).trans hf
      have hd : SignedDictator (fun x : Cube (n+1) => x 0) :=
        ⟨0,true,fun x => by simp⟩
      apply le_trans _ (est hb hi hs hp hu)
      have h := mul_le_mul_of_nonneg_left (atom hdict hd) (Real.sqrt_nonneg p)
      rw [mul_comm (2000 : ℝ),div_mul_eq_div_div]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      simpa only [mul_one_div] using h

def FreeEndpoint : Prop :=
  ∀ {n : ℕ} {f : Cube n → Bool} {p : ℝ}, Balanced f → ¬SignedDictator f →
    0 ≤ p → p ≤ (4473/100000:ℝ)^2 →
    Real.sqrt p / (2000 * (2:ℝ)^(activeCoordinates f).card) ≤ gap p f

theorem free_endpoint (est : Estimate) (splitter : ReverseSplit) (mix : LiteralMix) :
    FreeEndpoint := by
  intro n f p hf hd hp hu
  rcases hp.eq_or_lt with e|e
  · subst p
    simp [gap_zero hf]
  obtain ⟨m,g,hg⟩ := exists_activeCore f
  have hb : Balanced g := hg.average.trans hf
  have hn : ¬SignedDictator g := fun h => hd (hg.dictator.mp h)
  have he : gap p g = gap p f := congrArg (fun x => x-dictatorValue p) (hg.objective p Real.sqrt)
  rw [← hg.dimension,← he]
  exact dimension_rate est splitter mix e hu hb hn

#print axioms atom
#print axioms first_hit
#print axioms dimension_rate
#print axioms free_endpoint
end
end HalfOrder.Near.Rate52
