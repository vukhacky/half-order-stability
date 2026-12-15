import HalfOrder.Middle.N51.Recurrence

namespace HalfOrder.Middle.N51
open Pack
set_option Elab.async false
set_option maxHeartbeats 300000
attribute [local irreducible] N51.middle N51.tilt N51.motion N51.pair N51.jet
  N51.origin N51.curvature N51.gainKernel N51.noiseGain Fast.Ok

variable {d : ℕ} {s : Space d} {x : Fin d → ℝ}
local notation "W" => Fast s
local notation "✓" => Fast.Ok x

structure Prices.Ok (x : Fin d → ℝ) (p : Prices (Fast s)) (r : Prices ℝ) : Prop where
  k : Fast.Ok x p.k r.k
  c : Fast.Ok x p.c r.c
  ell : Fast.Ok x p.ell r.ell
  gamma : Fast.Ok x p.gamma r.gamma
  gain : Fast.Ok x p.gain r.gain
  a : Fast.Ok x p.a r.a
  b : Fast.Ok x p.b r.b
  d : Fast.Ok x p.d r.d

structure Context.Ok (x : Fin d → ℝ) (p : Context (Fast s)) (r : Context ℝ) : Prop where
  m : Fast.Ok x p.m r.m
  X : Fast.Ok x p.X r.X
  H : Fast.Ok x p.H r.H
  xMax : Fast.Ok x p.xMax r.xMax
  w : Fast.Ok x p.w r.w
  D : Fast.Ok x p.D r.D
  E : Fast.Ok x p.E r.E
  F : Fast.Ok x p.F r.F
  S : Fast.Ok x p.S r.S
  p : Prices.Ok x p.p r.p

namespace Fast.Ok

variable {P : Context (Fast s)} {Q : Context ℝ} {i j k : Fast s} {u v w : ℝ}

theorem prices (T : Tile) (hi : ✓ i u) (hj : ✓ j v) :
    Prices.Ok x (toPrices (Fast.const s) T i j) (toPrices rat T u v) := by
  have hp (z : Vertex → ℤ) := hj.blend
    (hi.blend (const (z T.v00) 1000000000) (const (z T.v10) 1000000000))
    (hi.blend (const (z T.v01) 1000000000) (const (z T.v11) 1000000000))
  exact ⟨hp Vertex.k,hp Vertex.c,hp Vertex.ell,hp Vertex.gamma,
    hp Vertex.gain,hp Vertex.a,hp Vertex.b,hp Vertex.d⟩

theorem ctx (T : Tile) (hi : ✓ i u) (hj : ✓ j v) (hk : ✓ k w) :
    Context.Ok x (context (Fast.const s) T i j k) (context rat T u v w) := by
  have c (z : ℤ) := const (s:=s) (x:=x) z 1000000
  exact ⟨hi.blend (c T.m0) (c T.m1),((c T.x).mul (c T.x)).mul hk,
    hj.blend (c T.h0) (c T.h1),c T.x,c T.w,c T.D,c T.E,c T.F,
    hi.blend (const T.S0 1000000000) (const T.S1 1000000000),prices T hi hj⟩

private theorem asRaw (s : Space d) : (fun n => Fast.const s n 1000000000) = raw s := rfl

theorem orig (T : Tile) (h : Context.Ok x P Q) :
    ✓ (OriginData (Fast.const s) T P)
      (N51.origin coeff T.band Q.m Q.X Q.H Q.p.k Q.p.c Q.p.ell Q.p.gamma (1/2) - Q.p.gain) := by
  simp only [OriginData,asRaw]
  exact (origin T.band h.m h.X h.H h.p.k h.p.c h.p.ell h.p.gamma).sub h.p.gain

theorem tail (T : Tile) (h : Context.Ok x P Q) (hi : ✓ i u) (hj : ✓ j v) (hk : ✓ k w) :
    let t := TailData (Fast.const s) T P i j k
    ✓ t.1 (Q.D+tailC coeff T.band Q.m Q.X Q.H Q.p.k Q.p.c Q.p.ell u (v*v*w)) ∧
    ✓ t.2 (Q.E+v*tailB coeff T.band Q.m Q.X Q.H Q.p.k Q.p.c u (v*v*w)) := by
  simp only [TailData,asRaw,tailC,tailB]
  have hr := (hj.mul hj).mul hk
  have p := middle T.band h.m h.X h.H h.p.k h.p.c hi hr
  have q := tilt T.band h.m h.X h.H h.p.k h.p.c hi hr
  exact ⟨h.D.add ((p.e.sub (two.mul h.p.c)).sub (h.H.mul h.p.ell)),h.E.add (hj.mul q.f)⟩

theorem kernel (b : Band) {M H F : W} {m h f : ℝ}
    (hm : ✓ M m) (hh : ✓ H h) (hf : ✓ F f) (hi : ✓ i u) (hj : ✓ j v) (hk : ✓ k w) :
    let T := 1-(1-5*h*(1+h))*v
    ✓ (KernelData (Fast.const s) b M H F i j k)
      (N51.noiseGain h * (N51.gainKernel coeff b m h u v w -
        T*(1+h*N51.curvature coeff b m u)) + u*u*u*u*f*T) := by
  simp only [KernelData,asRaw]
  have h5 : ✓ (Fast.const s 5 1) 5 := by simpa [rat] using (const (s:=s) (x:=x) 5 1)
  have ht := one.sub ((one.sub ((h5.mul hh).mul (one.add hh))).mul hj)
  have hc := one.add (hh.mul (curvature b hm hi))
  exact ((noiseGain hh).mul ((gainKernel b hm hi hh hj hk).sub (ht.mul hc))).add
    (((((hi.mul hi).mul hi).mul hi).mul hf).mul ht)

theorem labels (hi : ✓ i u) :
    ✓ (S51.Labels.lower i) (S51.Labels.lower u) ∧
    ✓ (S51.Labels.upper i) (S51.Labels.upper u) := by
  have a2755 : ✓ (2755:W) 2755 := by simpa using (ofNat (x:=x) (s:=s) 2755)
  have a5520 : ✓ (5520:W) 5520 := by simpa using (ofNat (x:=x) (s:=s) 5520)
  have a28550 : ✓ (28550:W) 28550 := by simpa using (ofNat (x:=x) (s:=s) 28550)
  have a75950 : ✓ (75950:W) 75950 := by simpa using (ofNat (x:=x) (s:=s) 75950)
  have a88070 : ✓ (88070:W) 88070 := by simpa using (ofNat (x:=x) (s:=s) 88070)
  have a37420 : ✓ (37420:W) 37420 := by simpa using (ofNat (x:=x) (s:=s) 37420)
  have a4000 : ✓ (4000:W) 4000 := by simpa using (ofNat (x:=x) (s:=s) 4000)
  have a4670 : ✓ (4670:W) 4670 := by simpa using (ofNat (x:=x) (s:=s) 4670)
  have a3300 : ✓ (3300:W) 3300 := by simpa using (ofNat (x:=x) (s:=s) 3300)
  have a8580 : ✓ (8580:W) 8580 := by simpa using (ofNat (x:=x) (s:=s) 8580)
  have a12690 : ✓ (12690:W) 12690 := by simpa using (ofNat (x:=x) (s:=s) 12690)
  have a9090 : ✓ (9090:W) 9090 := by simpa using (ofNat (x:=x) (s:=s) 9090)
  have a2360 : ✓ (2360:W) 2360 := by simpa using (ofNat (x:=x) (s:=s) 2360)
  exact ⟨(hi.mul hi).mul (a2755.sub (hi.mul (a5520.sub (hi.mul (a28550.sub (hi.mul (a75950.sub (hi.mul (a88070.sub (hi.mul a37420)))))))))),
    hi.mul (a4000.sub (hi.mul (a4670.sub (hi.mul (a3300.sub (hi.mul (a8580.sub (hi.mul (a12690.sub (hi.mul (a9090.sub (hi.mul a2360))))))))))))⟩

theorem center (T : Tile) (h : Context.Ok x P Q) (hi : ✓ i u) :
    let a := CenterData (Fast.const s) T P i (S51.Labels.lower i) (S51.Labels.upper i)
    let r := Q.p
    ✓ a.1 (N51.noiseGain Q.H*(1+Q.H*N51.curvature coeff T.band Q.m u) -
      u*u*u*u*Q.F - u*(Q.w*Q.w*Q.D+Q.w*Q.E) - (r.a+r.b)*Q.w*Q.w) ∧
    ✓ a.2.1 (centerB coeff T.band Q.m Q.X Q.H r.k r.c r.gamma u) ∧
    ✓ a.2.2 (centerC coeff T.band Q.m Q.X Q.H r.k r.c r.ell r.gain u -
      (r.a*S51.Labels.lower u+r.b*S51.Labels.upper u)*(1/4000) + Q.H*r.d*Q.S) := by
  simp only [CenterData,asRaw,centerC,centerB]
  have hq : ✓ (Fast.const s 1 4000) (1/4000) := by
    simpa [rat] using (const (s:=s) (x:=x) 1 4000)
  have hm := middle T.band h.m h.X h.H h.p.k h.p.c hi zero
  have ht := tilt T.band h.m h.X h.H h.p.k h.p.c hi zero
  have hp := labels hi
  have hA := (noiseGain h.H).mul (one.add (h.H.mul (curvature T.band h.m hi)))
  have hB := (ht.d.sub ((two.mul h.p.k).mul (one.sub (two.mul hi)))).sub
    (((two.mul two).mul h.p.gamma).mul hi)
  have hC := (((h.H.mul h.p.gain).add (((two.mul h.p.c).mul hi).mul (one.sub hi))).sub
    (((h.H.mul h.p.ell).mul hi).mul hi)).add hm.v
  exact ⟨((hA.sub ((((hi.mul hi).mul hi).mul hi).mul h.F)).sub
    (hi.mul (((h.w.mul h.w).mul h.D).add (h.w.mul h.E)))).sub
      (((h.p.a.add h.p.b).mul h.w).mul h.w), hB,
    (hC.sub (((h.p.a.mul hp.1).add (h.p.b.mul hp.2)).mul hq)).add
      ((h.H.mul h.p.d).mul h.S)⟩

end Fast.Ok
end HalfOrder.Middle.N51
