import HalfOrder.Cert.DenseTriPolyCore

namespace HalfOrder.Cert

namespace DensePoly

/-- Compute just one coefficient of an outer polynomial product. -/
def productCoefficient {R : Type} [Zero R] [Add R] [Mul R]
    (q : List R) : List R → Nat → R
  | [], _ => 0
  | a :: _, 0 => a * (q[0]?).getD 0
  | a :: p, k + 1 => a * (q[k + 1]?).getD 0 + productCoefficient q p k

end DensePoly

namespace DenseTriPoly

def productRowCheck (p q r : DenseTriPoly) (k : Nat) : Bool :=
  decide (DenseBiPoly.normalize (DensePoly.productCoefficient q.coeffs p.coeffs k) =
    DenseBiPoly.normalize ((r.coeffs[k]?).getD 0))

end DenseTriPoly
end HalfOrder.Cert

namespace HalfOrder.Cert.DenseTriPoly

/-- Compare one outer coefficient after removing trailing inner zeros. -/
def equalRowCheck (p q : DenseTriPoly) (k : Nat) : Bool :=
  decide (DenseBiPoly.normalize ((p.coeffs[k]?).getD 0) =
    DenseBiPoly.normalize ((q.coeffs[k]?).getD 0))

end HalfOrder.Cert.DenseTriPoly
