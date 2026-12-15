import HalfOrder.Cert.Projection

open scoped BigOperators

namespace HalfOrder.Cert

abbrev Coefficients2 := ℕ → ℕ → Zsqrt2

noncomputable def tensorEval (nx ny : ℕ) (a : Coefficients2)
    (fx fy : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (nx + 1), ∑ j ∈ Finset.range (ny + 1),
    (a i j).eval * fx i * fy j

def intervalControl (n l d : ℕ) (a : ℕ → Zsqrt2) (j : ℕ) : Zsqrt2 :=
  elevatedControl n 1 1 (affinePowerCoeff n l 1 d a) j

theorem intervalControl_eval (n l d : ℕ) (hd : d ≠ 0) (a : ℕ → Zsqrt2) (t : ℝ) :
    bernEval n (intervalControl n l d a) t =
      (d : ℝ) ^ n * powerEval n a (((l : ℝ) + t) / d) := by
  unfold intervalControl
  rw [elevated_eval_onBand n 1 1 (by decide)]
  simp only [Nat.cast_one, one_pow, one_mul, div_one]
  rw [affinePower_eval n l 1 d hd]
  simp

private theorem tensor_swap (nx ny : ℕ) (a : Coefficients2) (fx fy : ℕ → ℝ) :
    tensorEval nx ny a fx fy = tensorEval ny nx (fun i j => a j i) fy fx := by
  unfold tensorEval
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem tensor_interval_y (nx ny l d : ℕ) (hd : d ≠ 0) (a : Coefficients2)
    (fx : ℕ → ℝ) (y : ℝ) :
    tensorEval nx ny (fun i => intervalControl ny l d (a i)) fx
      (fun j => y ^ j * (1 - y) ^ (ny - j)) =
      (d : ℝ) ^ ny * tensorEval nx ny a fx (fun j => (((l : ℝ) + y) / d) ^ j) := by
  unfold tensorEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = fx i * bernEval ny (intervalControl ny l d (a i)) y := by
      unfold bernEval
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      rw [intervalControl_eval _ _ _ hd, powerEval]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring

theorem tensor_elevated_y (nx ny r d : ℕ) (hd : d ≠ 0) (a : Coefficients2)
    (fx : ℕ → ℝ) (y : ℝ) :
    tensorEval nx ny (fun i => elevatedControl ny r d (a i)) fx
      (fun j => y ^ j * (1 - y) ^ (ny - j)) =
      (d : ℝ) ^ ny * tensorEval nx ny a fx (fun j => (((r : ℝ) * y) / d) ^ j) := by
  unfold tensorEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    _ = fx i * bernEval ny (elevatedControl ny r d (a i)) y := by
      unfold bernEval
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      rw [elevated_eval_onBand _ _ _ hd, powerEval]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring

theorem tensor_elevated_x (nx ny r d : ℕ) (hd : d ≠ 0) (a : Coefficients2)
    (fy : ℕ → ℝ) (x : ℝ) :
    tensorEval nx ny (fun i j => elevatedControl nx r d (fun k => a k j) i)
      (fun i => x ^ i * (1 - x) ^ (nx - i)) fy =
      (d : ℝ) ^ nx * tensorEval nx ny a (fun i => (((r : ℝ) * x) / d) ^ i) fy := by
  rw [tensor_swap, tensor_elevated_y ny nx r d hd, tensor_swap (nx := ny) (ny := nx)]

def rectControls (nx ny lx dx ly dy : ℕ) (a : Coefficients2) : Coefficients2 :=
  fun i j => intervalControl nx lx dx (fun k => intervalControl ny ly dy (a k) j) i

theorem tensor_rect (nx ny lx dx ly dy : ℕ) (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (a : Coefficients2) (x y : ℝ) :
    tensorEval nx ny (rectControls nx ny lx dx ly dy a)
      (fun i => x ^ i * (1 - x) ^ (nx - i))
      (fun j => y ^ j * (1 - y) ^ (ny - j)) =
      ((dx : ℝ) ^ nx * (dy : ℝ) ^ ny) * tensorEval nx ny a
        (fun i => (((lx : ℝ) + x) / dx) ^ i) (fun j => (((ly : ℝ) + y) / dy) ^ j) := by
  rw [tensor_swap]
  unfold rectControls
  rw [tensor_interval_y ny nx lx dx hdx]
  rw [tensor_swap (nx := ny) (ny := nx)]
  rw [tensor_interval_y nx ny ly dy hdy, mul_assoc]

def checkRectCoefficients (nx ny : ℕ) (a : Coefficients2) : Bool :=
  (List.range (nx + 1)).all fun i =>
    (List.range (ny + 1)).all fun j => (a i j).checkPos

private theorem tensor_rect_positive {nx ny : ℕ} {a : Coefficients2}
    (ha : checkRectCoefficients nx ny a = true)
    {x y : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 < tensorEval nx ny a
        (fun i => x ^ i * (1 - x) ^ (nx - i))
        (fun j => y ^ j * (1 - y) ^ (ny - j)) := by
  obtain ⟨i, hi⟩ := exists_basis_pos nx hx₀ hx₁
  obtain ⟨j, hj⟩ := exists_basis_pos ny hy₀ hy₁
  have hp (s t : ℕ) (hs : s ∈ Finset.range (nx + 1)) (ht : t ∈ Finset.range (ny + 1)) :
      0 < (a s t).eval := by
    have hs' : s ∈ List.range (nx + 1) := List.mem_range.mpr (Finset.mem_range.mp hs)
    have ht' : t ∈ List.range (ny + 1) := List.mem_range.mpr (Finset.mem_range.mp ht)
    exact Zsqrt2.checkPos_sound ((List.all_eq_true.mp ((List.all_eq_true.mp ha) s hs')) t ht')
  have hnn (s t : ℕ) (hs : s ∈ Finset.range (nx + 1)) (ht : t ∈ Finset.range (ny + 1)) :
      0 ≤ (a s t).eval * (x ^ s * (1 - x) ^ (nx - s)) * (y ^ t * (1 - y) ^ (ny - t)) :=
    mul_nonneg (mul_nonneg (hp s t hs ht).le
      (basis_nonneg nx ⟨s, Finset.mem_range.mp hs⟩ hx₀ hx₁))
      (basis_nonneg ny ⟨t, Finset.mem_range.mp ht⟩ hy₀ hy₁)
  have hi' : i.val ∈ Finset.range (nx + 1) := Finset.mem_range.mpr i.isLt
  have hj' : j.val ∈ Finset.range (ny + 1) := Finset.mem_range.mpr j.isLt
  unfold tensorEval
  apply Finset.sum_pos' (fun s hs => Finset.sum_nonneg fun t ht => hnn s t hs ht)
  exact ⟨i.val, hi', Finset.sum_pos' (fun t ht => hnn i.val t hi' ht)
    ⟨j.val, hj', mul_pos (mul_pos (hp i.val j.val hi' hj') hi) hj⟩⟩

inductive RectangleTree where
  | leaf
  | splitX (left right : RectangleTree)
  | splitY (left right : RectangleTree)

def checkRectangle (nx ny : ℕ) (a : Coefficients2) :
    RectangleTree → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf, lx, dx, ly, dy => checkRectCoefficients nx ny (rectControls nx ny lx dx ly dy a)
  | .splitX left right, lx, dx, ly, dy =>
      checkRectangle nx ny a left (2 * lx) (2 * dx) ly dy &&
      checkRectangle nx ny a right (2 * lx + 1) (2 * dx) ly dy
  | .splitY left right, lx, dx, ly, dy =>
      checkRectangle nx ny a left lx dx (2 * ly) (2 * dy) &&
      checkRectangle nx ny a right lx dx (2 * ly + 1) (2 * dy)

theorem checkRectangle_sound {nx ny : ℕ} {a : Coefficients2}
    (tree : RectangleTree) {lx dx ly dy : ℕ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (hc : checkRectangle nx ny a tree lx dx ly dy = true)
    {x y : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    0 < tensorEval nx ny a (fun i => (((lx : ℝ) + x) / dx) ^ i)
      (fun j => (((ly : ℝ) + y) / dy) ^ j) := by
  induction tree generalizing lx dx ly dy x y with
  | leaf =>
    have hp := tensor_rect_positive hc hx₀ hx₁ hy₀ hy₁
    rw [tensor_rect _ _ _ _ _ _ hdx hdy] at hp
    exact pos_of_mul_pos_right hp (by positivity)
  | splitX left right ihL ihR =>
    have h : (checkRectangle nx ny a left (2 * lx) (2 * dx) ly dy &&
        checkRectangle nx ny a right (2 * lx + 1) (2 * dx) ly dy) = true := hc
    obtain ⟨hL, hR⟩ := (Bool.and_eq_true _ _).mp h
    have hd : 2 * dx ≠ 0 := Nat.mul_ne_zero (by decide) hdx
    have hd' : (dx : ℝ) ≠ 0 := by exact_mod_cast hdx
    by_cases ht : x ≤ 1 / 2
    · have hp := ihL hd hdy hL (x := 2 * x) (by linarith) (by linarith) hy₀ hy₁
      have he : (((2 * lx : ℕ) : ℝ) + 2 * x) / (2 * dx : ℕ) = ((lx : ℝ) + x) / dx := by
        push_cast
        field_simp [hd']
        ring
      simpa only [he] using hp
    · have hp := ihR hd hdy hR (x := 2 * x - 1) (by linarith) (by linarith) hy₀ hy₁
      have he : (((2 * lx + 1 : ℕ) : ℝ) + (2 * x - 1)) / (2 * dx : ℕ) =
          ((lx : ℝ) + x) / dx := by
        push_cast
        field_simp [hd']
        ring
      simpa only [he] using hp
  | splitY left right ihL ihR =>
    have h : (checkRectangle nx ny a left lx dx (2 * ly) (2 * dy) &&
        checkRectangle nx ny a right lx dx (2 * ly + 1) (2 * dy)) = true := hc
    obtain ⟨hL, hR⟩ := (Bool.and_eq_true _ _).mp h
    have hd : 2 * dy ≠ 0 := Nat.mul_ne_zero (by decide) hdy
    have hd' : (dy : ℝ) ≠ 0 := by exact_mod_cast hdy
    by_cases ht : y ≤ 1 / 2
    · have hp := ihL hdx hd hL (y := 2 * y) hx₀ hx₁ (by linarith) (by linarith)
      have he : (((2 * ly : ℕ) : ℝ) + 2 * y) / (2 * dy : ℕ) = ((ly : ℝ) + y) / dy := by
        push_cast
        field_simp [hd']
        ring
      simpa only [he] using hp
    · have hp := ihR hdx hd hR (y := 2 * y - 1) hx₀ hx₁ (by linarith) (by linarith)
      have he : (((2 * ly + 1 : ℕ) : ℝ) + (2 * y - 1)) / (2 * dy : ℕ) =
          ((ly : ℝ) + y) / dy := by
        push_cast
        field_simp [hd']
        ring
      simpa only [he] using hp

end HalfOrder.Cert
