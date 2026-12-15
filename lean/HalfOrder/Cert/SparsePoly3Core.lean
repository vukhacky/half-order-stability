import Batteries.Data.Rat.Basic

namespace HalfOrder.Cert

/-- A monomial in three variables with an exact rational coefficient. -/
structure Poly3Term where
  powers : Nat × Nat × Nat
  coefficient : Rat
  deriving DecidableEq

abbrev SparsePoly3 := List Poly3Term

namespace SparsePoly3

private def orderKey (powers : Nat × Nat × Nat) : Nat :=
  10000*powers.1+100*powers.2.1+powers.2.2

def insert (term : Poly3Term) : SparsePoly3 → SparsePoly3
  | [] => if term.coefficient=0 then [] else [term]
  | head::rest =>
    if term.powers=head.powers then
      let c := term.coefficient+head.coefficient
      if c=0 then rest else ⟨term.powers,c⟩::rest
    else if orderKey term.powers < orderKey head.powers then
      if term.coefficient=0 then head::rest else term::head::rest
    else head::insert term rest

def add (p q : SparsePoly3) : SparsePoly3 := p.foldl (fun acc term => insert term acc) q

def neg (p : SparsePoly3) : SparsePoly3 := p.map fun a => ⟨a.powers,-a.coefficient⟩

def multiplyTerm (p q : Poly3Term) : Poly3Term :=
  ⟨(p.powers.1+q.powers.1,p.powers.2.1+q.powers.2.1,p.powers.2.2+q.powers.2.2),p.coefficient*q.coefficient⟩

def multiply (p q : SparsePoly3) : SparsePoly3 :=
  add (p.flatMap fun a => q.map (multiplyTerm a)) []

-- The fuel is the total input size. The zero branch keeps the evaluator
-- sound independently of the ordering of either input.
def mergeTerms : Nat → SparsePoly3 → SparsePoly3 → SparsePoly3
  | 0, p, q => p++q
  | _+1, [], q => q
  | _+1, p, [] => p
  | n+1, a::p, b::q =>
    if a.powers=b.powers then
      let c := a.coefficient+b.coefficient
      if c=0 then mergeTerms n p q else ⟨a.powers,c⟩::mergeTerms n p q
    else if orderKey a.powers < orderKey b.powers then a::mergeTerms n p (b::q)
    else b::mergeTerms n (a::p) q

def addSorted (p q : SparsePoly3) : SparsePoly3 := mergeTerms (p.length+q.length) p q

def multiplySorted (p q : SparsePoly3) : SparsePoly3 :=
  p.foldl (fun acc a => addSorted (q.map (multiplyTerm a)) acc) []

def constant (c : Rat) : SparsePoly3 := insert ⟨(0,0,0),c⟩ []

def varX : SparsePoly3 := [⟨(1,0,0),1⟩]
def varY : SparsePoly3 := [⟨(0,1,0),1⟩]
def varZ : SparsePoly3 := [⟨(0,0,1),1⟩]

def scaleShiftY (factor : Rat) (degree : Nat) (p : SparsePoly3) : SparsePoly3 :=
  p.filterMap fun t =>
    if t.coefficient=0 then none
    else some ⟨(t.powers.1,t.powers.2.1+degree,t.powers.2.2),factor*t.coefficient⟩

def equal (p q : SparsePoly3) : Bool := decide (p=q)

end SparsePoly3

end HalfOrder.Cert
