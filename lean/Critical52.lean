import GlobalContact52
import Separation52

/-! A variational obstruction to the all-dimension theorem.
The kernel sum defining potential is unnormalized. -/
namespace HalfOrder.GlobalContact52
open HalfOrder.SortedChord52 HalfOrder.Variation52
open scoped BigOperators
set_option Elab.async false
set_option maxHeartbeats 2400000
noncomputable section
variable {k n : ℕ} {p : ℝ} {f : Cube n → Bool}

theorem Critical.minimum (h : Critical k f p) : Optimal p f :=
  fun g hg => h.zero.trans_le (h.optimal g hg)

def Margin (p : ℝ) (f : Cube n → Bool) : Prop :=
  ∀ v w, f v = true → f w = false →
    (1-2*p)^2 * (1-2*p*(1-p))^(n-1)/2 ≤ potential p f w - potential p f v

theorem Critical.swap_margin (h : Critical k f p) : Margin p f :=
  fun _ _ hv hw => potential_margin h.balanced h.minimum
    (lt_trans (by norm_num [left]) h.left_lt)
    (h.right_lt.trans (by norm_num)) hv hw

theorem Critical.strict_order (h : Critical k f p)
    {v w : Cube n} (hv : f v = true) (hw : f w = false) :
    potential p f v < potential p f w := by
  have hp : 0 < p := lt_trans (by norm_num [left]) h.left_lt
  have hu : p < 1/2 := h.right_lt.trans (by norm_num)
  have s := swap_bound h.balanced h.minimum hp hu hv hw
  exact sub_pos.mp (s.1.trans_le s.2)

/-- Simultaneous variation against any equally sized set. -/
theorem Critical.variation (h : Critical k f p) {g : Cube n → Bool} (hg : Balanced g) :
    (∑ x, (noise p (indicator g) x - noise p (indicator f) x)^2)/4 ≤
    ∑ x, (noise p (indicator g) x - noise p (indicator f) x) /
      Real.sqrt (noise p (indicator f) x) := by
  have hp : 0 < p := lt_trans (by norm_num [left]) h.left_lt
  have hu : p < 1 := h.right_lt.trans (by norm_num)
  have ht : ∃ y, f y = true := by
    by_contra! hfalse
    have hn := h.balanced
    have hz : indicator f = (fun _ => 0) := by
      funext x
      simp [indicator,hfalse x]
    unfold Balanced at hn
    rw [hz,avg_const] at hn
    norm_num at hn
  obtain ⟨v,hv⟩ := ht
  refine sum_variation hp hu ?_ (h.minimum g hg)
  intro x
  apply Finset.sum_pos'
  · intro y _
    exact mul_nonneg (kernel_nonneg hp.le hu.le _ _) (by unfold indicator; split <;> norm_num)
  · refine ⟨v,Finset.mem_univ _,?_⟩
    simpa [indicator,hv] using kernel_pos hp hu x v

theorem reduction_with_margin (near : NearClaim) (finite : ActiveRhoClaim k) :
    HalfOrderClaim ↔ ∀ n, ∀ g : Cube n → Bool, ∀ q : ℝ,
      Critical k g q → ¬Margin q g := by
  rw [reduction near finite]
  exact ⟨fun no _ _ _ c _ => no _ _ _ c,fun no _ _ _ c => no _ _ _ c c.swap_margin⟩

#print axioms Critical.minimum
#print axioms Critical.swap_margin
#print axioms Critical.strict_order
#print axioms Critical.variation
#print axioms reduction_with_margin
end
end HalfOrder.GlobalContact52
