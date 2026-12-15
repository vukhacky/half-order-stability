/-! Exact integer arithmetic for banded contact coefficient matrices. -/

namespace HalfOrder.Cert.Banded.Core

structure Zsqrt2 where
  re : Int
  im : Int
  deriving DecidableEq, Inhabited

def Zsqrt2.fromInt (x : Int) : Zsqrt2 := ⟨x, 0⟩

instance : Zero Zsqrt2 := ⟨⟨0, 0⟩⟩
instance : OfNat Zsqrt2 1 := ⟨⟨1, 0⟩⟩
instance : Add Zsqrt2 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Mul Zsqrt2 :=
  ⟨fun x y => ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
def Zsqrt2.checkPos (x : Zsqrt2) : Bool :=
  if 0 ≤ x.re then
    if 0 ≤ x.im then decide (0 < x.re+x.im)
    else decide (2*x.im^2 < x.re^2)
  else if 0 ≤ x.im then decide (x.re^2 < 2*x.im^2)
  else false

instance : Sub Zsqrt2 := ⟨fun a b => ⟨a.re-b.re, a.im-b.im⟩⟩

structure Sym2 where
  a : Zsqrt2
  b : Zsqrt2
  c : Zsqrt2

structure Rect2 where
  a : Zsqrt2
  b : Zsqrt2
  c : Zsqrt2
  d : Zsqrt2

def det2 (x : Sym2) : Zsqrt2 := x.a * x.c - x.b * x.b

def correction (x : Sym2) (y : Rect2) : Sym2 :=
  ⟨x.c * y.a * y.a - Zsqrt2.fromInt 2 * x.b * y.a * y.c + x.a * y.c * y.c,
   x.c * y.a * y.b - x.b * (y.a * y.d + y.b * y.c) + x.a * y.c * y.d,
   x.c * y.b * y.b - Zsqrt2.fromInt 2 * x.b * y.b * y.d + x.a * y.d * y.d⟩

def reduce2 (prev delta : Zsqrt2) (x : Sym2) (y : Rect2) (next : Sym2) : Sym2 :=
  let r := correction x y
  ⟨delta * next.a - prev * r.a,
   delta * next.b - prev * r.b,
   delta * next.c - prev * r.c⟩

def checkChain : Zsqrt2 → Sym2 → List (Rect2 × Sym2) → Bool
  | _, x, [] => x.a.checkPos && (det2 x).checkPos
  | prev, x, (y, next) :: tail =>
      let Δ := det2 x
      x.a.checkPos && Δ.checkPos && checkChain Δ (reduce2 prev Δ x y next) tail


structure NormalizedStep where
  scale : Int
  denom : Zsqrt2
  next : Sym2

def sameSym (a b : Sym2) : Bool :=
  decide (a.a = b.a) && decide (a.b = b.b) && decide (a.c = b.c)

def scaleSym (g : Zsqrt2) (d : Sym2) : Sym2 :=
  ⟨g*d.a, g*d.b, g*d.c⟩

def checkNormalized : Zsqrt2 → Sym2 → List (Rect2 × Sym2) → List NormalizedStep → Bool
  | _, x, [], [] => x.a.checkPos && (det2 x).checkPos
  | prev, x, (y, next) :: tail, step :: rest =>
    let delta := det2 x
    let g := Zsqrt2.fromInt step.scale
    x.a.checkPos && delta.checkPos && decide (0 < step.scale) &&
      decide (g * step.denom = delta) &&
      sameSym (scaleSym g step.next) (reduce2 prev delta x y next) &&
      checkNormalized step.denom step.next tail rest
  | _, _, _, _ => false

end HalfOrder.Cert.Banded.Core
