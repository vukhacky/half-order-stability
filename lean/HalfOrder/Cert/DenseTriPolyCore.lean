import HalfOrder.Cert.DensePolyCore

namespace HalfOrder.Cert

abbrev DenseTriPoly := DensePoly DenseBiPoly

namespace DenseTriPoly

open DensePoly

def c (a : Zsqrt2) : DenseTriPoly := constant (DenseBiPoly.c a)
def x : DenseTriPoly := indeterminateCore
def y : DenseTriPoly := constant DenseBiPoly.x
def z : DenseTriPoly := constant DenseBiPoly.y

def normalize (p : DenseTriPoly) : DenseTriPoly := trim (map DenseBiPoly.normalize p)

end DenseTriPoly
end HalfOrder.Cert
