namespace HalfOrder.Cert

/-- Exact coefficients in the integral quadratic ring of the contact verifier. -/
structure Zsqrt2 where
  re : Int
  im : Int
  deriving DecidableEq, Repr, Inhabited

namespace Zsqrt2

def fromInt (a : Int) : Zsqrt2 := ⟨a, 0⟩
instance : Zero Zsqrt2 := ⟨fromInt 0⟩
instance : OfNat Zsqrt2 1 := ⟨fromInt 1⟩
instance : Add Zsqrt2 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Sub Zsqrt2 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul Zsqrt2 :=
  ⟨fun x y => ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

def checkPos (x : Zsqrt2) : Bool :=
  if 0 ≤ x.re then
    if 0 ≤ x.im then decide (0 < x.re + x.im)
    else decide (2 * x.im ^ 2 < x.re ^ 2)
  else if 0 ≤ x.im then decide (x.re ^ 2 < 2 * x.im ^ 2)
  else false

/-- Candidate exact quotient, checked by multiplying it back before use. -/
def quot (x y : Zsqrt2) : Zsqrt2 :=
  let norm := y.re ^ 2 - 2 * y.im ^ 2
  ⟨(x.re * y.re - 2 * x.im * y.im) / norm,
   (x.im * y.re - x.re * y.im) / norm⟩

end Zsqrt2
end HalfOrder.Cert
