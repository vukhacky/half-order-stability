import HalfOrder.Cert.BernsteinCover

open scoped BigOperators

namespace HalfOrder.Cert

set_option Elab.async false

/-- The factorial formula keeps binomial coefficients inexpensive in kernel reduction. -/
def chooseByFactorials (n k : ℕ) : ℕ :=
  if k ≤ n then n.factorial/(k.factorial*(n-k).factorial) else 0

theorem chooseByFactorials_eq (n k : ℕ) : chooseByFactorials n k = n.choose k := by
  by_cases h : k ≤ n
  · simpa only [chooseByFactorials,if_pos h] using (Nat.choose_eq_factorial_div_factorial h).symm
  · simpa only [chooseByFactorials,if_neg h] using (Nat.choose_eq_zero_of_lt (lt_of_not_ge h)).symm

def checkableBernsteinCoefficients (n : ℕ) (c : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n+1), c k * (if k ≤ i then (chooseByFactorials (n-k) (i-k) : ℤ) else 0)

theorem checkableBernsteinCoefficients_eq (n : ℕ) (c : ℕ → ℤ) (i : ℕ) :
    checkableBernsteinCoefficients n c i = integerBernsteinCoefficients n c i := by
  simp only [checkableBernsteinCoefficients,integerBernsteinCoefficients_sum,chooseByFactorials_eq]

def checkableBernsteinHalf (n : ℕ) (right : Bool) (c : ℕ → ℤ) (i : ℕ) : ℤ :=
  if right then checkableBernsteinCoefficients n (fun k => c (n-k)) (n-i) * 2^i
  else checkableBernsteinCoefficients n c i * 2^(n-i)

theorem checkableBernsteinHalf_eq {n i : ℕ} (hi : i ≤ n) (right : Bool) (c : ℕ → ℤ) :
    checkableBernsteinHalf n right c i = (if right then bernsteinRight else bernsteinLeft) n c i := by
  have hl (f : ℕ → ℤ) (j : ℕ) :
      checkableBernsteinCoefficients n f j*2^(n-j) = bernsteinLeft n f j := by
    rw [checkableBernsteinCoefficients_eq,integerBernsteinCoefficients_sum,Finset.sum_mul]
    rfl
  cases right
  · exact hl c i
  · have he : n-(n-i)=i := by omega
    simpa only [checkableBernsteinHalf,bernsteinRight,if_true,he] using hl (fun k => c (n-k)) (n-i)

def checkableBernsteinSplitX (n : ℕ) (right : Bool) (c : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  checkableBernsteinHalf n right (fun k => c k j) i

def checkableBernsteinSplitY (m : ℕ) (right : Bool) (c : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  checkableBernsteinHalf m right (c i) j

theorem checkableBernsteinSplitX_eq {n i : ℕ} (hi : i ≤ n) (right : Bool) (c : ℕ → ℕ → ℤ) (j : ℕ) :
    checkableBernsteinSplitX n right c i j = bernsteinSplitX n right c i j :=
  checkableBernsteinHalf_eq hi right (fun k => c k j)

theorem checkableBernsteinSplitY_eq {m j : ℕ} (hj : j ≤ m) (right : Bool) (c : ℕ → ℕ → ℤ) (i : ℕ) :
    checkableBernsteinSplitY m right c i j = bernsteinSplitY m right c i j :=
  checkableBernsteinHalf_eq hj right (c i)

def CheckedBernsteinRows (start count width : ℕ) (P : ℕ → ℕ → Prop) : Prop :=
  ∀ i, start ≤ i → i < start+count → ∀ j < width, P i j

def checkBernsteinRows (start count width : ℕ) (P : ℕ → ℕ → Prop) [∀ i j, Decidable (P i j)] : Bool :=
  (List.range count).all fun i => (List.range width).all fun j => decide (P (start+i) j)

theorem CheckedBernsteinRows.of_check {start count width : ℕ} {P : ℕ → ℕ → Prop}
    [∀ i j, Decidable (P i j)] (h : checkBernsteinRows start count width P = true) :
    CheckedBernsteinRows start count width P := by
  intro i hi₀ hi₁ j hj
  have hk : i-start < count := by omega
  have hi := List.all_eq_true.mp h (i-start) (List.mem_range.mpr hk)
  have hP := of_decide_eq_true (List.all_eq_true.mp hi j (List.mem_range.mpr hj))
  rwa [show start+(i-start)=i by omega] at hP

theorem CheckedBernsteinRows.append {start left right width : ℕ} {P : ℕ → ℕ → Prop}
    (hL : CheckedBernsteinRows start left width P) (hR : CheckedBernsteinRows (start+left) right width P) :
    CheckedBernsteinRows start (left+right) width P := by
  intro i hi₀ hi₁ j hj
  by_cases h : i < start+left
  · exact hL i hi₀ h j hj
  · exact hR i (le_of_not_gt h) (by omega) j hj

end HalfOrder.Cert
