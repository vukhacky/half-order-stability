import HalfOrder.Cert.QuadraticIntCore

namespace HalfOrder.Cert

/-- A polynomial in one indeterminate, with coefficients in ascending degree order.
Nesting the coefficient type gives an exact multivariate representation. -/
structure DensePoly (R : Type) where
  coeffs : List R
  deriving DecidableEq, Inhabited

namespace DensePoly

def constant {R : Type} (r : R) : DensePoly R := ⟨[r]⟩
def indeterminateCore {R : Type} [Zero R] [OfNat R 1] : DensePoly R := ⟨[0, 1]⟩

instance {R : Type} : Zero (DensePoly R) := ⟨⟨[]⟩⟩
instance {R : Type} [OfNat R 1] : OfNat (DensePoly R) 1 := ⟨constant 1⟩

def addList {R : Type} [Add R] : List R → List R → List R
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addList p q

def mulList {R : Type} [Zero R] [Add R] [Mul R] :
    List R → List R → List R
  | [], _ => []
  | a :: p, q => addList (q.map (a * ·)) (0 :: mulList p q)

instance {R : Type} [Add R] : Add (DensePoly R) :=
  ⟨fun p q => ⟨addList p.coeffs q.coeffs⟩⟩

instance {R : Type} [Zero R] [Add R] [Mul R] : Mul (DensePoly R) :=
  ⟨fun p q => ⟨mulList p.coeffs q.coeffs⟩⟩

def scale {R : Type} [Mul R] (a : R) (p : DensePoly R) : DensePoly R :=
  ⟨p.coeffs.map (a * ·)⟩

def trimList {R : Type} [Zero R] [DecidableEq R] : List R → List R
  | [] => []
  | a :: p =>
    let q := trimList p
    if q.isEmpty && decide (a = 0) then [] else a :: q

def trim {R : Type} [Zero R] [DecidableEq R] (p : DensePoly R) : DensePoly R :=
  ⟨trimList p.coeffs⟩

def map {R S : Type} (f : R → S) (p : DensePoly R) : DensePoly S :=
  ⟨p.coeffs.map f⟩

end DensePoly

abbrev DenseBiPoly := DensePoly (DensePoly Zsqrt2)

namespace DenseBiPoly

open DensePoly

def c (a : Zsqrt2) : DenseBiPoly := constant (constant a)
def x : DenseBiPoly := indeterminateCore
def y : DenseBiPoly := constant indeterminateCore

def normalize (p : DenseBiPoly) : DenseBiPoly := trim (map trim p)

end DenseBiPoly
end HalfOrder.Cert
