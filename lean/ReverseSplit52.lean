import HalfOrder.Middle.FaceGap

namespace HalfOrder.Near.Rate52
set_option Elab.async false

private theorem orbit {n : ℕ} {e : Cube n → Cube n} (he : Function.Involutive e)
    (f : Cube n → Bool) (x : Cube n) :
    (compressPairs e f x = f x ∧ compressPairs e f (e x) = f (e x)) ∨
    (compressPairs e f x = f (e x) ∧ compressPairs e f (e x) = f x) := by
  rcases lt_trichotomy (cubeScore x) (cubeScore (e x)) with h | h | h
  · cases hx : f x <;> cases hy : f (e x) <;>
      simp [compressPairs, he x, h, not_lt.mpr h.le, hx, hy]
  · simp [compressPairs, he x, h]
  · cases hx : f x <;> cases hy : f (e x) <;>
      simp [compressPairs, he x, h, not_lt.mpr h.le, hx, hy]

/-- A constant orientation on all nonconstant orbits gives either the output
or its image under the involution. Thus both orientations actually occur. -/
private theorem witnesses {n : ℕ} {e : Cube n → Cube n} (he : Function.Involutive e)
    {f g : Cube n → Bool} (heq : g = compressPairs e f) (hd : ¬SignedDictator f)
    (hg : SignedDictator g) (hge : SignedDictator (g ∘ e)) :
    ∃ x y, g x ≠ g (e x) ∧ e y ≠ y ∧ x ≠ y ∧ e x ≠ y := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp (show f ≠ g from fun h => hd (h.symm ▸ hg))
  obtain ⟨y, hy⟩ := Function.ne_iff.mp (show f ≠ g ∘ e from fun h => hd (h.symm ▸ hge))
  change f y ≠ g (e y) at hy
  subst g
  rcases orbit he f x with h | h
  · exact (hx h.1.symm).elim
  rcases orbit he f y with h' | h'
  · refine ⟨x, y, ?_, ?_, ?_, ?_⟩
    · rw [h.2]
      exact hx.symm
    · intro eq
      rw [eq] at hy
      exact hy h'.1.symm
    · rintro rfl
      exact hx h'.1.symm
    · rintro rfl
      rw [he x] at hy
      exact hy h.1.symm
  · exact (hy h'.2.symm).elim

private theorem literal_balanced {n : ℕ} {g : Cube n → Bool} (hg : SignedDictator g) :
    Balanced g := by
  obtain ⟨i, b, h⟩ := hg
  have hh : (fun x => indicator g x + indicator g (cubeFlip i x)) =
      (fun _ : Cube n => (1 : ℝ)) := by
    funext x
    simp only [indicator, h, cubeFlip, Function.update_self]
    cases hv : x i <;> cases b <;> simp
  have ha := congrArg avg hh
  rw [avg_add, avg_cubeFlip, avg_const] at ha
  unfold Balanced
  linarith

private noncomputable def mask {n : ℕ} (i : Fin (n+1)) (b : Bool) (f : Cube (n+1) → Bool)
    (x : Cube (n+1)) : ℝ := if x i = b then indicator f x else 0

private theorem mask_avg {n : ℕ} (i : Fin (n+1)) (b : Bool) (f : Cube (n+1) → Bool) :
    avg (mask i b f) = avg (indicator (face f i b)) / 2 := by
  have hs (a : Bool) : sliceAt i a (mask i b f) =
      if a = b then indicator (face f i a) else (fun _ => (0 : ℝ)) := by
    funext x
    by_cases hab : a = b <;>
      simp [indicator_face, sliceAt_apply_insertNth, mask, hab]
  rw [avg_sliceAt _ i, hs, hs]
  cases b <;> simp [avg_const]

private theorem fixed_balanced {n : ℕ} {e : Cube (n+1) → Cube (n+1)}
    (he : Function.Involutive e) {f g : Cube (n+1) → Bool}
    (heq : g = compressPairs e f) (hg : SignedDictator g)
    {x : Cube (n+1)} (hx : g x ≠ g (e x))
    (i : Fin (n+1)) (hi : ∀ z, e z i = z i) (b : Bool) : Balanced (face f i b) := by
  have ho : (fun z => mask i b g z + mask i b g (e z)) =
      (fun z => mask i b f z + mask i b f (e z)) := by
    funext z
    subst g
    rcases orbit he f z with h | h <;> simp [mask, indicator, hi, h.1, h.2, add_comm]
  have havg (u : Cube (n+1) → ℝ) : avg (fun z => u (e z)) = avg u := by
    unfold avg
    congr 1
    exact Fintype.sum_equiv (he.toPerm e) _ _ (fun _ => rfl)
  have hm := congrArg avg ho
  rw [avg_add, avg_add, havg, havg, mask_avg, mask_avg] at hm
  have hbg : Balanced (face g i b) := by
    apply literal_balanced
    obtain ⟨j, c, hj⟩ := hg
    rcases Fin.eq_self_or_eq_succAbove i j with hij | ⟨k, rfl⟩
    · subst j
      exact (hx (by rw [hj, hj, hi])).elim
    · refine ⟨k, c, fun z => ?_⟩
      rw [face, sliceAt_apply_insertNth, hj, Fin.insertNth_apply_succAbove]
  unfold Balanced at hbg ⊢
  linarith

/-- A single Boolean compression taking a nonliteral to a literal admits
a coordinate whose two restrictions are both balanced, in any dimension. -/
theorem reverse_split {n : ℕ} {f g : Cube (n+1) → Bool} (h : CompressionStep f g)
    (hd : ¬SignedDictator f) (hg : SignedDictator g) :
    ∃ i, Balanced (face f i false) ∧ Balanced (face f i true) := by
  cases h with
  | sort i =>
    let g := coordinateSort i f
    have he := cubeFlip_involutive i
    have hge : SignedDictator (g ∘ cubeFlip i) :=
      (CubeSymmetryStep.flip g i).reverse.signedDictator_reverse hg
    obtain ⟨x, y, hx, _, hxy, hxy'⟩ := witnesses he rfl hd hg hge
    obtain ⟨k, hk⟩ : ∃ k, k ≠ i := by
      by_contra! hh
      by_cases hi : x i = y i
      · exact hxy (funext fun k => by rw [hh k, hi])
      · apply hxy'
        funext k
        rw [hh k, cubeFlip, Function.update_self]
        cases h₁ : x i <;> cases h₂ : y i <;> simp_all
    have hf (z : Cube (n+1)) : cubeFlip i z k = z k := Function.update_of_ne hk _ _
    exact ⟨k, fixed_balanced he rfl hg hx k hf false, fixed_balanced he rfl hg hx k hf true⟩
  | @shift i j hij =>
    let e := cubePerm (Equiv.swap i j)
    let g := coordinateShift i j f
    have he : Function.Involutive e := by
      intro z
      funext k
      simp [e, Equiv.swap_apply_self]
    have hge : SignedDictator (g ∘ e) :=
      (CubeSymmetryStep.perm g (Equiv.swap i j)).reverse.signedDictator_reverse hg
    obtain ⟨x, y, hx, hy, hxy, hxy'⟩ := witnesses he rfl hd hg hge
    have hnx : x i ≠ x j := fun heq => hx (congrArg g (funext (Equiv.apply_swap_eq_self heq)).symm)
    have hny : y i ≠ y j := fun heq => hy (funext (Equiv.apply_swap_eq_self heq))
    obtain ⟨k, hki, hkj⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
      by_contra! hh
      have hh' (k : Fin (n+1)) : k = i ∨ k = j := or_iff_not_imp_left.mpr (hh k)
      have hb : ∀ a b c d : Bool, a ≠ b → c ≠ d →
          (a = c ∧ b = d) ∨ (b = c ∧ a = d) := by decide
      rcases hb _ _ _ _ hnx hny with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · apply hxy
        funext k
        rcases hh' k with hk | hk <;> subst k
        · exact hi
        · exact hj
      · apply hxy'
        funext k
        rcases hh' k with hk | hk <;> subst k
        · simpa only [e, cubePerm_apply, Equiv.swap_apply_left] using hi
        · simpa only [e, cubePerm_apply, Equiv.swap_apply_right] using hj
    have hf (z : Cube (n+1)) : e z k = z k := by
      simp [e, Equiv.swap_apply_of_ne_of_ne hki hkj]
    exact ⟨k, fixed_balanced he rfl hg hx k hf false, fixed_balanced he rfl hg hx k hf true⟩

#print axioms reverse_split
end HalfOrder.Near.Rate52
