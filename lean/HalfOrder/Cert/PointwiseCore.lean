import HalfOrder.Cert.BandedCore

/-! Integer arithmetic for the projected pointwise determinant and its rectangles. -/
namespace HalfOrder.Cert.PointwiseCore

open Banded.Core (Zsqrt2)

abbrev Coefficients := Nat → Nat → Zsqrt2

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

def choose (n k : Nat) : Nat :=
  if k ≤ n then factorial n / (factorial k * factorial (n-k)) else 0

def sum : Nat → (Nat → Zsqrt2) → Zsqrt2
  | 0, _ => 0
  | n+1, f => sum n f + f n

def elevated (n r d : Nat) (a : Nat → Zsqrt2) (j : Nat) : Zsqrt2 :=
  sum (n+1) fun k => if k ≤ j then
    Zsqrt2.fromInt (Int.ofNat (choose (n-k) (j-k) * r^k * d^(n-k))) * a k
  else 0

def affine (n l d : Nat) (a : Nat → Zsqrt2) (j : Nat) : Zsqrt2 :=
  sum (n+1) fun k => if j ≤ k then
    Zsqrt2.fromInt (Int.ofNat (choose k j * l^(k-j) * 1^j * d^(n-k))) * a k
  else 0

def interval (n l d : Nat) (a : Nat → Zsqrt2) (j : Nat) : Zsqrt2 :=
  elevated n 1 1 (affine n l d a) j

def rectangle (nx ny lx dx ly dy : Nat) (a : Coefficients) (i j : Nat) : Zsqrt2 :=
  interval nx lx dx (fun k => interval ny ly dy (a k) j) i

def checkRectangleLeaf (nx ny lx dx ly dy : Nat) (a : Coefficients) : Bool :=
  (List.range (nx+1)).all fun i =>
    (List.range (ny+1)).all fun j => (rectangle nx ny lx dx ly dy a i j).checkPos

end HalfOrder.Cert.PointwiseCore
