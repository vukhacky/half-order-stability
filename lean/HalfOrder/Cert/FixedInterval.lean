import HalfOrder.Cert.Qsqrt2
import Mathlib.Data.Int.DivMod

namespace HalfOrder.Cert

/-- Endpoints enclose a real value after multiplication by the fixed scale.
Invalid intermediate bounds cannot certify positivity. -/
structure FixedInterval where
  lo : ℤ
  hi : ℤ
  valid : Bool := true

namespace FixedInterval

def scale : ℤ := 1099511627776

noncomputable def Holds (b : FixedInterval) (x : ℝ) : Prop :=
  b.valid = true → (b.lo : ℝ) ≤ (scale : ℝ) * x ∧ (scale : ℝ) * x ≤ (b.hi : ℝ)

private theorem scale_pos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
private theorem scale_int_pos : 0 < scale := by decide

def integral (n : ℤ) : FixedInterval := ⟨scale * n, scale * n, true⟩

def add (a b : FixedInterval) : FixedInterval :=
  ⟨a.lo + b.lo, a.hi + b.hi, a.valid && b.valid⟩

def neg (a : FixedInterval) : FixedInterval :=
  ⟨-a.hi, -a.lo, a.valid⟩

private def floorDiv (a b : ℤ) : ℤ := a / b

private def ceilDiv (a b : ℤ) : ℤ := -((-a) / b)

private theorem floor_mul_le (a b : ℤ) (hb : 0 < b) :
    floorDiv a b * b ≤ a :=
  Int.ediv_mul_le _ hb.ne'

private theorem le_ceil_mul (a b : ℤ) (hb : 0 < b) :
    a ≤ ceilDiv a b * b := by
  simpa [ceilDiv] using neg_le_neg (floor_mul_le (-a) b hb)

private def cornerLo (a b : FixedInterval) : ℤ :=
  min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))

private def cornerHi (a b : FixedInterval) : ℤ :=
  max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))

def mul (a b : FixedInterval) : FixedInterval :=
  ⟨floorDiv (cornerLo a b) scale, ceilDiv (cornerHi a b) scale, a.valid && b.valid⟩

def inv (a : FixedInterval) : FixedInterval :=
  ⟨floorDiv (scale * scale) a.hi, ceilDiv (scale * scale) a.lo,
    a.valid && decide (0 < a.lo)⟩

def checkPos (a : FixedInterval) : Bool := a.valid && decide (0 < a.lo)

theorem holds_integral (n : ℤ) : (integral n).Holds (n : ℝ) := by
  intro _
  simp [integral]

theorem holds_add {a b : FixedInterval} {x y : ℝ}
    (ha : a.Holds x) (hb : b.Holds y) : (add a b).Holds (x + y) := by
  intro h
  have ⟨haval, hbval⟩ := (Bool.and_eq_true _ _).mp h
  rw [show (add a b).lo = a.lo + b.lo by rfl, show (add a b).hi = a.hi + b.hi by rfl]
  push_cast
  rw [mul_add]
  exact ⟨add_le_add (ha haval).1 (hb hbval).1, add_le_add (ha haval).2 (hb hbval).2⟩

theorem holds_neg {a : FixedInterval} {x : ℝ}
    (ha : a.Holds x) : (neg a).Holds (-x) := by
  intro h
  have ⟨hl, hu⟩ := ha h
  simpa [neg] using And.intro (neg_le_neg hu) (neg_le_neg hl)

private theorem between_mul {x lo hi t a b : ℝ} (hl : lo ≤ x) (hu : x ≤ hi)
    (hl₁ : a ≤ lo * t) (hl₂ : a ≤ hi * t) (hu₁ : lo * t ≤ b) (hu₂ : hi * t ≤ b) :
    a ≤ x * t ∧ x * t ≤ b := by
  by_cases ht : 0 ≤ t
  · exact ⟨hl₁.trans (mul_le_mul_of_nonneg_right hl ht),
      (mul_le_mul_of_nonneg_right hu ht).trans hu₂⟩
  · have ht' := le_of_lt (lt_of_not_ge ht)
    exact ⟨hl₂.trans (mul_le_mul_of_nonpos_right hu ht'),
      (mul_le_mul_of_nonpos_right hl ht').trans hu₁⟩

private theorem corners_mem {a b : FixedInterval} {x y : ℝ}
    (hx : (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ))
    (hy : (b.lo : ℝ) ≤ y ∧ y ≤ (b.hi : ℝ)) :
    (cornerLo a b : ℝ) ≤ x * y ∧ x * y ≤ (cornerHi a b : ℝ) := by
  simp only [cornerLo, cornerHi, Int.cast_min, Int.cast_max, Int.cast_mul]
  let l := min (min ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
    (min ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi))
  let u := max (max ((a.lo : ℝ) * b.lo) ((a.lo : ℝ) * b.hi))
    (max ((a.hi : ℝ) * b.lo) ((a.hi : ℝ) * b.hi))
  change l ≤ x * y ∧ x * y ≤ u
  have loo : l ≤ (a.lo : ℝ) * b.lo := (min_le_left _ _).trans (min_le_left _ _)
  have loi : l ≤ (a.lo : ℝ) * b.hi := (min_le_left _ _).trans (min_le_right _ _)
  have lio : l ≤ (a.hi : ℝ) * b.lo := (min_le_right _ _).trans (min_le_left _ _)
  have lii : l ≤ (a.hi : ℝ) * b.hi := (min_le_right _ _).trans (min_le_right _ _)
  have uoo : (a.lo : ℝ) * b.lo ≤ u := (le_max_left _ _).trans (le_max_left _ _)
  have uoi : (a.lo : ℝ) * b.hi ≤ u := (le_max_right _ _).trans (le_max_left _ _)
  have uio : (a.hi : ℝ) * b.lo ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have uii : (a.hi : ℝ) * b.hi ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  have hll := between_mul (t := (a.lo : ℝ)) hy.1 hy.2
      (by simpa only [mul_comm] using loo) (by simpa only [mul_comm] using loi)
      (by simpa only [mul_comm] using uoo) (by simpa only [mul_comm] using uoi)
  have huu := between_mul (t := (a.hi : ℝ)) hy.1 hy.2
      (by simpa only [mul_comm] using lio) (by simpa only [mul_comm] using lii)
      (by simpa only [mul_comm] using uio) (by simpa only [mul_comm] using uii)
  rw [mul_comm y (a.lo : ℝ)] at hll
  rw [mul_comm y (a.hi : ℝ)] at huu
  exact between_mul hx.1 hx.2 hll.1 huu.1 hll.2 huu.2

theorem holds_mul {a b : FixedInterval} {x y : ℝ}
    (ha : a.Holds x) (hb : b.Holds y) : (mul a b).Holds (x * y) := by
  intro h
  have ⟨haval, hbval⟩ := (Bool.and_eq_true _ _).mp h
  have hc := corners_mem (ha haval) (hb hbval)
  have hL : (floorDiv (cornerLo a b) scale : ℝ) * (scale : ℝ) ≤ (cornerLo a b : ℝ) := by
    exact_mod_cast floor_mul_le (cornerLo a b) scale scale_int_pos
  have hU : (cornerHi a b : ℝ) ≤ (ceilDiv (cornerHi a b) scale : ℝ) * (scale : ℝ) := by
    exact_mod_cast le_ceil_mul (cornerHi a b) scale scale_int_pos
  have hid : ((scale : ℝ) * x) * ((scale : ℝ) * y) =
      ((scale : ℝ) * (x * y)) * (scale : ℝ) := by ring
  rw [hid] at hc
  exact ⟨(mul_le_mul_right scale_pos).mp (hL.trans hc.1),
    (mul_le_mul_right scale_pos).mp (hc.2.trans hU)⟩

theorem holds_inv {a : FixedInterval} {x : ℝ}
    (ha : a.Holds x) : (inv a).Holds x⁻¹ := by
  intro h
  have ⟨haval, hlo⟩ := (Bool.and_eq_true _ _).mp h
  have hli : 0 < a.lo := of_decide_eq_true hlo
  have hl : (0 : ℝ) < a.lo := by exact_mod_cast hli
  have hx := ha haval
  have hsx : 0 < (scale : ℝ) * x := hl.trans_le hx.1
  have hx_pos : 0 < x := pos_of_mul_pos_right hsx scale_pos.le
  have hh : (0 : ℝ) < a.hi := hsx.trans_le hx.2
  have hhi : 0 < a.hi := by exact_mod_cast hh
  have hL : ((floorDiv (scale * scale) a.hi : ℤ) : ℝ) * (a.hi : ℝ) ≤
      (scale : ℝ) * (scale : ℝ) := by
    exact_mod_cast floor_mul_le (scale * scale) a.hi hhi
  have hU : (scale : ℝ) * (scale : ℝ) ≤ ((ceilDiv (scale * scale) a.lo : ℤ) : ℝ) *
      (a.lo : ℝ) := by
    exact_mod_cast le_ceil_mul (scale * scale) a.lo hli
  have hid : (scale : ℝ) * (scale : ℝ) / ((scale : ℝ) * x) = (scale : ℝ) * x⁻¹ := by
    field_simp [scale_pos.ne', hx_pos.ne']
    ring
  constructor
  · rw [← hid]
    exact ((le_div_iff₀ hh).2 hL).trans
      (div_le_div_of_nonneg_left (mul_nonneg scale_pos.le scale_pos.le) hsx hx.2)
  · rw [← hid]
    exact (div_le_div_of_nonneg_left (mul_nonneg scale_pos.le scale_pos.le) hl hx.1).trans
      ((div_le_iff₀ hl).2 hU)

theorem checkPos_sound {a : FixedInterval} {x : ℝ}
    (h : a.checkPos = true) (ha : a.Holds x) : 0 < x := by
  have ⟨hval, hpos⟩ := (Bool.and_eq_true _ _).mp h
  have h0 : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast (of_decide_eq_true hpos : 0 < a.lo)
  exact pos_of_mul_pos_right (h0.trans_le (ha hval).1) scale_pos.le


/-- A real expression with one bounded input and the constant √2. -/
inductive Expr where
  | input
  | sqrtTwo
  | integral (n : ℤ)
  | add (a b : Expr)
  | neg (a : Expr)
  | mul (a b : Expr)
  | inv (a : Expr)

namespace Expr

instance : NatCast Expr where natCast n := integral n
instance : Add Expr where add := .add
instance : Neg Expr where neg := .neg
instance : Sub Expr where sub a b := a + -b
instance : Mul Expr where mul := .mul
instance : Div Expr where div a b := a * .inv b

private def powExpr (e : Expr) : ℕ → Expr
  | 0 => integral 1
  | n+1 => e * powExpr e n

instance : Pow Expr ℕ where pow := powExpr

noncomputable def eval (x : ℝ) : Expr → ℝ
  | .input => x
  | .sqrtTwo => Real.sqrt 2
  | .integral n => n
  | .add a b => eval x a + eval x b
  | .neg a => -eval x a
  | .mul a b => eval x a * eval x b
  | .inv a => (eval x a)⁻¹

@[simp] theorem eval_input (x : ℝ) : eval x input = x := rfl
@[simp] theorem eval_sqrt (x : ℝ) : eval x sqrtTwo = Real.sqrt 2 := rfl
@[simp] theorem eval_nat (x : ℝ) (n : ℕ) : eval x (n : Expr) = (n : ℝ) := by
  change (↑(n : ℤ) : ℝ) = _
  norm_cast
@[simp] theorem eval_add (x : ℝ) (a b : Expr) : eval x (a + b) = eval x a + eval x b := rfl
@[simp] theorem eval_neg (x : ℝ) (a : Expr) : eval x (-a) = -eval x a := rfl
@[simp] theorem eval_sub (x : ℝ) (a b : Expr) : eval x (a - b) = eval x a - eval x b := by
  rw [sub_eq_add_neg]
  rfl
@[simp] theorem eval_mul (x : ℝ) (a b : Expr) : eval x (a * b) = eval x a * eval x b := rfl
@[simp] theorem eval_div (x : ℝ) (a b : Expr) : eval x (a / b) = eval x a / eval x b := by
  rw [div_eq_mul_inv]
  rfl
@[simp] theorem eval_pow (x : ℝ) (a : Expr) (n : ℕ) : eval x (a ^ n) = (eval x a)^n := by
  induction n with
  | zero => change (↑(1 : ℤ) : ℝ) = _; simp
  | succ n ih =>
      change eval x (a * a ^ n) = _
      rw [eval_mul, ih, pow_succ']

private def sqrtTwoBounds : FixedInterval := ⟨1554944255987,1554944255988,true⟩

private theorem sqrtTwo_in_bounds : sqrtTwoBounds.Holds (Real.sqrt 2) := by
  intro _
  have hS : 0 ≤ (scale : ℝ) * Real.sqrt 2 := mul_nonneg scale_pos.le (Real.sqrt_nonneg _)
  have hsq : ((scale : ℝ) * Real.sqrt 2) ^ 2 = (scale : ℝ) ^ 2 * 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · change (1554944255987 : ℝ) ≤ (scale : ℝ) * Real.sqrt 2
    apply (sq_le_sq₀ (by norm_num) hS).mp
    rw [hsq]
    norm_num [scale]
  · change (scale : ℝ) * Real.sqrt 2 ≤ (1554944255988 : ℝ)
    apply (sq_le_sq₀ hS (by norm_num)).mp
    rw [hsq]
    norm_num [scale]

def bound (b : FixedInterval) : Expr → FixedInterval
  | .input => b
  | .sqrtTwo => sqrtTwoBounds
  | .integral n => FixedInterval.integral n
  | .add a c => (bound b a).add (bound b c)
  | .neg a => (bound b a).neg
  | .mul a c => (bound b a).mul (bound b c)
  | .inv a => (bound b a).inv

theorem bound_sound {b : FixedInterval} {x : ℝ} (h : b.Holds x) (e : Expr) :
    (bound b e).Holds (eval x e) := by
  induction e with
  | input => exact h
  | sqrtTwo => exact sqrtTwo_in_bounds
  | integral n => exact holds_integral n
  | add a c ha hc => exact holds_add ha hc
  | neg a ha => exact holds_neg ha
  | mul a c ha hc => exact holds_mul ha hc
  | inv a ha => exact holds_inv ha

theorem positive_of_bound {b : FixedInterval} {x : ℝ} {e : Expr}
    (h : b.Holds x) (hc : (bound b e).checkPos = true) : 0 < eval x e :=
  FixedInterval.checkPos_sound hc (bound_sound h e)

end Expr

end FixedInterval
end HalfOrder.Cert
