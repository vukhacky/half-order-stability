import Coupled54.PhysicalCoupling54
import Coupled54.RootPairRefined54

/-! A distinct quartic-coupled certificate contract. The additional R bound
is proved for actual RootPair witnesses; it is not inferred from the old
linear bound. Prices and original product support are unchanged. -/
namespace HalfOrder.Middle.N51.Coupled54.Quartic54
open TransitionRelease
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000

private theorem sqrt_mix54 {r v : ℝ} (hr : 0 < r) (q p : ℝ) :
    r * Real.sqrt (q + p*(v/r)^2) = Real.sqrt (q*r^2+p*v^2) := by
  have h : q*r^2+p*v^2 = r^2 * (q + p*(v/r)^2) := by field_simp [hr.ne']
  rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le]

/-- Every observation determines a normalized pair independently of
the prices, weights and auxiliary support. -/
theorem transfer_split_quartic54 {n : ℕ} (b : Band) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {f : Cube (n+1) → Bool} (hf : CubeIncreasing f) (i : Fin (n+1))
    (hi : 0 < influence f i) (obs : Cube n) :
    ∃ y u g R : ℝ, 0 < y ∧ y ≤ 1 ∧ u ∈ Set.Icc (0:ℝ) 1 ∧ y*(1+u) ≤ 1 ∧
      0 ≤ g ∧ g ≤ 2*h p*(1+h p) ∧ 0 < R ∧ R ≤ 1-(1-5*h p*(1+h p))*u^2 ∧
      R ≤ 1-(1-5*h p*(1+h p))*u^2-h p*(1+h p)*(1-4*h p*(1+h p))*u^4 ∧
      g*R = 8*(h p)^2*(1+h p)^2 ∧
      radius p (face f i false) obs = y*(1+u) ∧
      radius p (face f i true) obs = y*(1-u) ∧
      ∀ (k c ell gamma : ℝ) (J : Cube n → ℝ),
      transferTest (radiusProfile b p) p f i
        (alphaMinus (h p) (influence f i) k c) (alphaPlus (h p) (influence f i) k c)
        ell gamma J obs =
      expression b (signedMean f) (influence f i) (h p) k c ell gamma y u g R - h p*J obs := by
  let r := radius p (face f i false) obs
  let v := radius p (face f i true) obs
  have hr : 0 < r := lower_radius_pos hp hp' hf i hi obs
  have hv : 0 ≤ v := radius_nonneg ..
  have hrv : v ≤ r := (div_le_one hr).1 (radiusRatio_mem_Icc hp hp' hf i hi obs).2
  have hr1 : r ≤ 1 := by
    have ht := (posterior_mem_Icc hp.le hp'.le (face f i false) obs).1
    have hh : r^2 = 1-posterior p (face f i false) obs := radius_sq hp.le hp'.le _ _
    nlinarith only [hh,ht]
  let y := (r+v)/2
  let u := (r-v)/(r+v)
  have hd : 0 < r+v := by positivity
  have hy : 0 < y := by unfold y; positivity
  have hy1 : y ≤ 1 := by unfold y; linarith
  have hu : u ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hrv) hd.le,(div_le_one hd).2 (by linarith)⟩
  have hu₀ : r = y*(1+u) := by unfold y u; field_simp [hd.ne']; ring
  have hu₁ : v = y*(1-u) := by unfold y u; field_simp [hd.ne']; ring
  let a := r * noiseFactorA p (radiusRatio p f i obs)
  let e := r * noiseFactorB p (radiusRatio p f i obs)
  have ha : a = Real.sqrt ((1-p)*(y*(1+u))^2 + p*(y*(1-u))^2) := by
    rw [← hu₀,← hu₁]
    exact sqrt_mix54 (v:=v) hr _ _
  have he : e = Real.sqrt (p*(y*(1+u))^2 + (1-p)*(y*(1-u))^2) := by
    rw [← hu₀,← hu₁]
    exact sqrt_mix54 (v:=v) hr _ _
  obtain ⟨g,R,hg,hg',hR,hR',hRQ,hgR,h₁,h₂,hReq⟩ := S51.RootPairRefined54.factor hp hp' rfl hy hu ha he
  refine ⟨y,u,g,R,hy,hy1,hu,hu₀.symm.trans_le hr1,hg,hg',hR,hR',hRQ,hgR,hu₀,hu₁,?_⟩
  intro k c ell gamma J
  have hw := scalar_factor b p (signedMean f) (influence f i) k c ell gamma y u g R a e
    (h_pos hp hp') hi hR hgR h₁ h₂
  rw [← hu₀,← hu₁] at hw
  have hm : r^2*momentZ p f i obs = h p * (r^2-v^2) / influence f i := by
    unfold r v
    rw [radius_sq_mul_momentZ hp hp' hf i hi obs,radius_sq hp.le hp'.le,radius_sq hp.le hp'.le]
    ring
  rw [← hw]
  unfold transferTest scalarTest
  simpa only [r,v,a,e,hm]

structure QuarticCertified54 (b : Band) (m x H : ℝ) (p : Prices ℝ) (S w : ℝ) : Prop where
  left : 0 ≤ p.a
  right : 0 ≤ p.b
  coupling : 0 ≤ p.d
  cone : p.d^2 ≤ 4*p.a*p.b
  minus : 0 ≤ alphaMinus H x p.k p.c
  plus : 0 ≤ alphaPlus H x p.k p.c
  ratio : x/H ≤ w
  point : ∀ y u g R : ℝ, 0 < y → y ≤ 1 → u ∈ Set.Icc (0:ℝ) 1 → y*(1+u) ≤ 1 →
    0 ≤ g → g ≤ 2*H*(1+H) → 0 < R → R ≤ 1-(1-5*H*(1+H))*u^2 →
    R ≤ 1-(1-5*H*(1+H))*u^2-H*(1+H)*(1-4*H*(1+H))*u^4 →
    g*R = 8*H^2*(1+H)^2 →
    labelFee p S H w y (H*u/x) < expression b m x H p.k p.c p.ell p.gamma y u g R

theorem ofCertified {b : Band} {m x H S w : ℝ} {p : Prices ℝ}
    (hc : Certified b m x H p S w) : QuarticCertified54 b m x H p S w :=
  ⟨hc.left,hc.right,hc.coupling,hc.cone,hc.minus,hc.plus,hc.ratio,
    fun y u g R hy hy' hu hp hg hg' hR hR' _ _ => hc.point y u g R hy hy' hu hp hg hg' hR hR'⟩

theorem QuarticCertified54.transfer {b : Band} {n : ℕ} {f : Cube (n+1) → Bool}
    {i : Fin (n+1)} {p S w : ℝ} {r : Prices ℝ}
    (hc : QuarticCertified54 b (signedMean f) (influence f i) (h p) r S w)
    (hp : b.Contains p) (hf : CubeIncreasing f) (hi : 0 < influence f i)
    (hg : ProductEstimate p f)
    (hs : S ≤ productProfile ((1-signedMean f)/2)) :
    ∃ (αMinus αPlus ell gamma : ℝ) (J : Cube n → ℝ),
      0 ≤ αMinus ∧ 0 ≤ αPlus ∧ 0 ≤ avg J ∧
        ∀ x, 0 < transferTest (radiusProfile b p) p f i αMinus αPlus ell gamma J x := by
  let J := S51.Labels.J p r.a r.b r.d S f i
  have hj : 0 ≤ avg J := S51.Labels.avg_J_nonneg hp.positive hp.lt_one hg
    hc.left hc.right hc.coupling hc.cone hs i
  refine ⟨_,_,r.ell,r.gamma,J,hc.minus,hc.plus,hj,?_⟩
  intro obs
  obtain ⟨y,u,g,R,hy,hy',hu,hr,hg,hg',hR,hR',hRQ,hgR,hv,hv',he⟩ :=
    transfer_split_quartic54 b hp.positive hp.lt_one hf i hi obs
  rw [he]
  apply sub_pos.mpr
  have hJ := S51.Labels.J_le hp.positive hp.lt_one hc.left hc.right
    ⟨hy.le,hy'⟩ hv hv' hi hc.ratio r.d S
  apply lt_of_le_of_lt hJ
  have ht := hc.point y u g R hy hy' hu hr hg hg' hR hR' hRQ hgR
  unfold labelFee at ht
  rwa [← mul_assoc]

theorem QuarticCertified54.obstruct {b : Band} {c : Cell}
    (o : Observation b c) (hi : ProductInterior o) {r : Prices ℝ} {S w : ℝ}
    (hc : QuarticCertified54 b (signedMean o.f) (HalfOrder.influence o.f o.i) (h o.p) r S w)
    (hs : S ≤ productProfile ((1-signedMean o.f)/2)) : False := by
  obtain ⟨a,b,ell,gamma,J,hA,hB,hJ,htest⟩ :=
    hc.transfer o.noise o.increasing o.influence_pos (hi.product _ _) hs
  have hg := middle_pointwise_transfer _ o.noise.positive o.noise.lt_one o.increasing
    o.i o.influence_pos a b ell gamma J hJ htest
  exact not_lt_of_ge hi.parent_nonpos (lt_of_le_of_lt (add_nonneg
    (mul_nonneg hA (hi.child_nonneg false)) (mul_nonneg hB (hi.child_nonneg true))) hg)

/-- The already accepted coupled contract implies the new one by ignoring
the additional restriction. The converse is not asserted. -/
theorem ofCoupled {b : Band} {m x H S w : ℝ} {p : Prices ℝ}
    (hc : Coupled54.CoupledCertified54 b m x H p S w) :
    QuarticCertified54 b m x H p S w :=
  ⟨hc.left,hc.right,hc.coupling,hc.cone,hc.minus,hc.plus,hc.ratio,
    fun y u g R hy hy' hu hp hg hg' hR hR' _ hgR =>
      hc.point y u g R hy hy' hu hp hg hg' hR hR' hgR⟩

def quarticR54 (H U : ℝ) : ℝ :=
  1-(1-5*H*(1+H))*U-H*(1+H)*(1-4*H*(1+H))*U^2

theorem quarticR54_at_square (H u : ℝ) :
    quarticR54 H (u^2) =
      1-(1-5*H*(1+H))*u^2-H*(1+H)*(1-4*H*(1+H))*u^4 := by
  unfold quarticR54
  ring

/-- Polynomial form of the coupled gain lower restriction. -/
theorem coupled_quartic_lower54 {H u g R : ℝ} (hg : 0 ≤ g)
    (hr : R ≤ quarticR54 H (u^2))
    (hc : g*R = 8*H^2*(1+H)^2) :
    8*H^2*(1+H)^2 ≤ g*quarticR54 H (u^2) := by
  rw [← hc]
  exact mul_le_mul_of_nonneg_left hr hg

/-- A nonnegative polynomial multiplier of the exact gain restriction may
be used in a finite kernel certificate. No sign of K or B is required. -/
theorem kernel_lower_of_multiplier54 {H u g R K B A : ℝ}
    (hH : 0 < H) (hR : 0 < R) (hg : 0 ≤ g) (hA : 0 ≤ A)
    (hr : R ≤ quarticR54 H (u^2))
    (hc : g*R = 8*H^2*(1+H)^2)
    (hp : 0 ≤ g*K-H^2*B-A*(g*quarticR54 H (u^2)-8*H^2*(1+H)^2)) :
    B ≤ noiseGain H*K/R := by
  have hl := coupled_quartic_lower54 hg hr hc
  have hm := mul_nonneg hA (sub_nonneg.mpr hl)
  have he : H^2*B ≤ g*K := by linarith only [hp,hm]
  rw [Coupled54.coupled_kernel_ratio54 hH hR hc]
  apply (le_div_iff₀ (sq_pos_of_pos hH)).2
  nlinarith only [he]

#print axioms transfer_split_quartic54
#print axioms ofCertified
#print axioms ofCoupled
#print axioms QuarticCertified54.transfer
#print axioms QuarticCertified54.obstruct
#print axioms coupled_quartic_lower54
#print axioms kernel_lower_of_multiplier54
end
end HalfOrder.Middle.N51.Coupled54.Quartic54
