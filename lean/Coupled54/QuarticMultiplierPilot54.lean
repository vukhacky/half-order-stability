import Coupled54.PhysicalQuarticCoupling54
import HalfOrder.Middle.N51.Model

/-! A concrete exact kernel bound inside pending chart 1051.
This is one physical-parameter point and one posterior rectangle, not a
whole-chart certificate. All gain values in the coupled domain are covered. -/
namespace HalfOrder.Middle.N51.Coupled54.Quartic54.Pilot54
open Pack
noncomputable section
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

section
variable {A : Type} [Add A] [Sub A] [Mul A]
  [OfNat A 0] [OfNat A 1] [OfNat A 2]
def polynomial (q : Int → Nat → A) (y U g : A) : A :=
  let H := q 17191 200000
  let m := q 31 64
  let a := H*(1+H)
  let T := 1-(1-q 5 1*a)*U-a*(1-q 4 1*a)*U*U
  g*gainKernel (fun z => q z 1000000000) .up50b m H y U g -
    H*H*q 10 1-q 1078 1000*(g*T-q 8 1*H*H*(1+H)*(1+H))
end

def data (s : Space 3) : Fast s :=
  let q := Fast.const s
  let H := q 17191 200000
  let y := blend (Fast.var s 0) (q 7 16) (q 15 32)
  let U := blend (Fast.var s 1) (q 361 1024) (q 25 64)
  let g := 2*H*(1+H)*Fast.var s 2
  polynomial q y U g

theorem checked : Fast.verify data = true := by decide +kernel

attribute [local irreducible] Fast.Ok Fast.instAdd Fast.instSub Fast.instMul
  Fast.instOfNat Fast.const middle tilt motion pair jet origin curvature
  gainKernel noiseGain KernelData

private theorem polynomial_model {d : ℕ} {s : Space d} {x : Fin d → ℝ}
    {Y U G : Fast s} {y u g : ℝ}
    (hy : Fast.Ok x Y y) (hu : Fast.Ok x U u) (hg : Fast.Ok x G g) :
    Fast.Ok x (polynomial (Fast.const s) Y U G) (polynomial rat y u g) := by
  have q (v : ℤ) (n : ℕ) (hn : 0 < n) := Fast.Ok.const (s:=s) (x:=x) v n hn
  have hH := q 17191 200000 (by decide)
  have hm := q 31 64 (by decide)
  have ha := hH.mul (Fast.Ok.one.add hH)
  have hT := (Fast.Ok.one.sub ((Fast.Ok.one.sub ((q 5 1 (by decide)).mul ha)).mul hu)).sub
    ((((ha.mul (Fast.Ok.one.sub ((q 4 1 (by decide)).mul ha))).mul hu)).mul hu)
  have hC := ((((q 8 1 (by decide)).mul hH).mul hH).mul (Fast.Ok.one.add hH)).mul
    (Fast.Ok.one.add hH)
  have hK := Fast.Ok.gainKernel .up50b hm hy hH hu hg
  dsimp only [polynomial]
  exact ((hg.mul hK).sub ((hH.mul hH).mul (q 10 1 (by decide)))).sub
    ((q 1078 1000 (by decide)).mul ((hg.mul hT).sub hC))

theorem polynomial_nonnegative {y U g : ℝ}
    (hy : y ∈ Set.Icc (rat 7 16) (rat 15 32))
    (hU : U ∈ Set.Icc (rat 361 1024) (rat 25 64))
    (hg : 0 ≤ g) (hg' : g ≤ 2*(rat 17191 200000)*(1+rat 17191 200000)) :
    0 ≤ polynomial rat y U g := by
  obtain ⟨i,hi,rfl⟩ := coordinates hy
  obtain ⟨j,hj,rfl⟩ := coordinates hU
  obtain ⟨k,hk,rfl⟩ := ratio_coordinates hg hg'
  let x := vec3 i j k
  apply Fast.Ok.verified (f:=data) _ (vec3_mem hi hj hk) checked
  intro s
  have q (v : ℤ) (n : ℕ) (hn : 0 < n) := Fast.Ok.const (s:=s) (x:=x) v n hn
  have v (a : Fin 3) := Fast.Ok.var (s:=s) (x:=x) a
  have hH := q 17191 200000 (by decide)
  exact polynomial_model ((v 0).blend (q 7 16 (by decide)) (q 15 32 (by decide)))
    ((v 1).blend (q 361 1024 (by decide)) (q 25 64 (by decide)))
    (((Fast.Ok.two.mul hH).mul (Fast.Ok.one.add hH)).mul (v 2))

/-- Exact certificate: the physical noise kernel is at least ten throughout
this posterior rectangle, using the new quartic RootPair bound. -/
theorem kernel_at_least_ten54 {y u g R : ℝ}
    (hy : y ∈ Set.Icc (7/16:ℝ) (15/32))
    (hu : u^2 ∈ Set.Icc (361/1024:ℝ) (25/64))
    (hg : 0 ≤ g) (hg' : g ≤ 2*(17191/200000:ℝ)*(1+17191/200000))
    (hR : 0 < R)
    (hRQ : R ≤ quarticR54 (17191/200000:ℝ) (u^2))
    (hc : g*R = 8*(17191/200000:ℝ)^2*(1+17191/200000)^2) :
    10 ≤ noiseGain (17191/200000:ℝ)*
      gainKernel coeff .up50b (31/64) (17191/200000) y (u^2) g/R := by
  have hp := polynomial_nonnegative (by simpa [rat] using hy)
    (by simpa [rat] using hu) hg (by simpa [rat] using hg')
  apply kernel_lower_of_multiplier54 (A:=1078/1000) (by norm_num) hR hg
    (by norm_num) hRQ hc
  dsimp only [polynomial] at hp
  rw [show (fun z => rat z 1000000000) = coeff by rfl] at hp
  convert hp using 1 <;> dsimp only [quarticR54] <;>
    norm_num only [rat,Int.cast_ofNat,Nat.cast_ofNat,div_one] <;> ring

#print axioms checked
#print axioms polynomial_nonnegative
#print axioms kernel_at_least_ten54
end
end HalfOrder.Middle.N51.Coupled54.Quartic54.Pilot54
