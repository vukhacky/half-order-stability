import HalfOrder.Cert.PointwiseCore

namespace HalfOrder.Cert.PointwiseCore

open Banded.Core (Zsqrt2)

/-- Coefficients of one cleared-denominator monomial-to-Bernstein projection. -/
def elevationWeight (n r d j k : Nat) : Nat :=
  if k ≤ j then choose (n-k) (j-k) * r^k * d^(n-k) else 0

/-- Coefficients of translating and rescaling a monomial before projection. -/
def affineWeight (n l d j k : Nat) : Nat :=
  if j ≤ k then choose k j * l^(k-j) * 1^j * d^(n-k) else 0

def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => natSum n f + f n

def intervalWeight (n l d i k : Nat) : Nat :=
  natSum (n+1) fun j => elevationWeight n 1 1 i j * affineWeight n l d j k

def weighted (n : Nat) (w : Nat → Nat) (a : Nat → Zsqrt2) : Zsqrt2 :=
  sum (n+1) fun k => Zsqrt2.fromInt (Int.ofNat (w k)) * a k

def weightedRectangle (nx ny : Nat) (wx wy : Nat → Nat → Nat)
    (a : Coefficients) (i j : Nat) : Zsqrt2 :=
  weighted nx (wx i) fun k => weighted ny (wy j) (a k)

def checkWeightedLeaf (nx ny : Nat) (wx wy : Nat → Nat → Nat)
    (a : Coefficients) : Bool :=
  (List.range (nx+1)).all fun i =>
    (List.range (ny+1)).all fun j => (weightedRectangle nx ny wx wy a i j).checkPos

end HalfOrder.Cert.PointwiseCore
