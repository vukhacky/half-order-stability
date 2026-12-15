import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Basic

open scoped BigOperators

namespace HalfOrder.Cert

noncomputable section

/-- Scalar block-tridiagonal form. The off-diagonal blocks include the factor
from the two symmetric copies. -/
def scalarChainForm {R : Type*} [AddCommMonoid R] [Mul R] {m d : ℕ}
    (D : Fin (m + 1) → Fin d → Fin d → R)
    (M : Fin m → Fin d → Fin d → R)
    (x : Fin (m + 1) → Fin d → R) : R :=
  (∑ i, ∑ p, ∑ q, D i p q * x i p * x i q) +
    (∑ i, ∑ p, ∑ q, M i p q * x i.succ p * x i.castSucc q)

end

end HalfOrder.Cert
