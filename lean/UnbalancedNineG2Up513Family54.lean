import UnbalancedNineG2Up513Link54
import UnbalancedScalarFamily54
import UnbalancedGridProfile54

namespace HalfOrder.UnbalancedBase54.NineG2Up513
open SortedChord52 SortedChord52.IntegerLeaf SortedChord52.Fast Middle TransitionInterval
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

theorem leaf_family_positive (L A U : Finset (Cube 9))
    (hl : mask L=lowerMask) (hu : mask U=upperMask)
    (hLA : L⊆A) (hAU : A⊆U) (hcard : A.card≤4) :
    0<∑z, (commonProfile (mass (sparseKernel54 2000 4) A z)-decode meanError) := by
  rcases bounds_checked with ⟨hB,hB2,hn,hQ,hQT,hnT,hids,hML,hMU,hCt,hFr,hdW,heW,hfW,hcW,hconvW,hraiseW,hex2W,hbaseW⟩
  have hP : 0<2000 := by norm_num
  have ha : 4≤2000 := by norm_num
  have hLU : L⊆U := hLA.trans hAU
  have hE : mask (U\L)=freeMask := by
    rw [←mask_sdiff hLU,hu,hl]
    rfl
  have hLcard : L.card=3 := by
    rw [←total_mask L,hl]
    decide +kernel
  have hml (x : Cube 9) := (linked_facts x).1
  have hmu (x : Cube 9) := (linked_facts x).2.1
  have hct (x : Cube 9) := (linked_facts x).2.2.1
  have hfr (x : Cube 9) := (linked_facts x).2.2.2.1
  have hk1 (x : Cube 9) := (linked_facts x).2.2.2.2.1
  have hk2 (x : Cube 9) := (linked_facts x).2.2.2.2.2.1
  have hdInt (x : Cube 9) := (linked_facts x).2.2.2.2.2.2.1
  have heInt (x : Cube 9) := (linked_facts x).2.2.2.2.2.2.2.1
  have hfInt (x : Cube 9) := (linked_facts x).2.2.2.2.2.2.2.2.1
  have hdt (x : Cube 9) := (linked_facts x).2.2.2.2.2.2.2.2.2.1
  have het (x : Cube 9) := (linked_facts x).2.2.2.2.2.2.2.2.2.2.1
  have hft (x : Cube 9) := (linked_facts x).2.2.2.2.2.2.2.2.2.2.2.1
  have hfd (x : Cube 9) := (linked_facts x).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfe (x : Cube 9) := (linked_facts x).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpr (x : Cube 9) := (linked_facts x).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbs (x : Cube 9) := (linked_facts x).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hlAmount (x : Cube 9) : amount (numerator 2000 4) L x=rowAl (rowIndex x) := by
    rw [←unpackWord54_amount hB2 ha hQ L hl (by rw [spreadL_checked,massL_checked]) x]
    exact hml x
  have huAmount (x : Cube 9) : amount (numerator 2000 4) U x=rowAu (rowIndex x) := by
    rw [←unpackWord54_amount hB2 ha hQ U hu (by rw [spreadU_checked,massU_checked]) x]
    exact hmu x
  have hBit (x : Cube 9) : readWord spreadFreeWord x=bit (U\L) x :=
    unpackWord54_spread hB2 (U\L) hE spreadFree_checked x
  have hCount (x : Cube 9) : readWord countsWord x=lowerFn (bit (U\L)) x :=
    unpackWord54_count (by omega) hn (U\L) hE (by rw [spreadFree_checked,count_checked]) x
  have heAmount (x : Cube 9) : amount (Part.edgeMatrix 2000 4 (U\L)) (U\L) x=rowK1 (rowIndex x) := by
    rw [Part.amount_edge,hk1 x,hBit x,hCount x]
    simp only [bit]
    split <;> simp_all
  have hdAmount (x : Cube 9) : amount (Part.diagMatrix 2000 4 (U\L)) (U\L) x=rowK2 (rowIndex x) := by
    rw [Part.amount_diag,hk2 x,hBit x]
    simp only [bit]
    split <;> simp_all
  have hConv (x : Cube 9) : readWord convWord x=mv 2000 4 (readWord fShiftedWord) x :=
    unpackWord54_mv hB ha hfW hft hQT conv_checked x
  have hSubD : unpackWord54 radix (n:=9) (dShiftedWord-fShiftedWord)=
      fun x => readWord dShiftedWord x-readWord fShiftedWord x := by
    funext x
    exact unpackWord54_sub hB hdW hfW hfd x
  have hSubE : unpackWord54 radix (n:=9) (eShiftedWord-fShiftedWord)=
      fun x => readWord eShiftedWord x-readWord fShiftedWord x := by
    funext x
    exact unpackWord54_sub hB heW hfW hfe x
  have hExtra1 (x : Cube 9) : readWord extra1Word x=
      Part.retain (U\L) (fun z => readWord dShiftedWord z-readWord fShiftedWord z) x := by
    have h := unpackWord54_keep hB ((Nat.sub_le _ _).trans_lt hdW) (U\L) hE extra1_checked x
    simpa only [hSubD] using h
  have hExtra2 (x : Cube 9) : readWord extra2Word x=
      Part.retain (U\L) (fun z => readWord eShiftedWord z-readWord fShiftedWord z) x := by
    have h := unpackWord54_keep hB ((Nat.sub_le _ _).trans_lt heW) (U\L) hE extra2_checked x
    simpa only [hSubE] using h
  have hExtraBound : extra1Word<size radix 9 := by decide +kernel
  have hExtraMax (x : Cube 9) : readWord extra1Word x≤slopeMax := by
    rw [hExtra1]
    unfold Part.retain
    split
    · exact (Nat.sub_le _ _).trans (hdt x)
    · exact Nat.zero_le _
  have hRaise (x : Cube 9) : readWord raiseExtraWord x=
      raiseFn (Part.retain (U\L) (fun z => readWord dShiftedWord z-readWord fShiftedWord z)) x := by
    have h := unpackWord54_raise hB hExtraBound hExtraMax hnT raise_checked x
    simpa only [show unpackWord54 radix (n:=9) extra1Word=
      Part.retain (U\L) (fun z => readWord dShiftedWord z-readWord fShiftedWord z) from funext hExtra1] using h
  have hdShift (x : Cube 9) : (readWord dShiftedWord x : Int)-shift=(scalarRows (rowIndex x)).d := by
    have h := hdInt x
    omega
  have heShift (x : Cube 9) : (readWord eShiftedWord x : Int)-shift=(scalarRows (rowIndex x)).e := by
    have h := heInt x
    omega
  have hfShift (x : Cube 9) : (readWord fShiftedWord x : Int)-shift=(scalarRows (rowIndex x)).f := by
    have h := hfInt x
    omega
  have hbShift (x : Cube 9) : (readWord baseShiftedWord x : Int)-baseShift=(scalarRows (rowIndex x)).baseline := by
    have h := hbs x
    omega
  have hPrice (y : Cube 9) (_hy : y∈U\L) :
      decode ((readWord cShiftedWord y : Int)-shift)≤
        price (sparseEdge54 2000 4 (U\L)) (fun z => decode (scalarRows (rowIndex z)).d) y+
        price (sparseDiag54 2000 4 (U\L)) (fun z => decode (scalarRows (rowIndex z)).e) y+
        price (sparseRest54 2000 4 (U\L)) (fun z => decode (scalarRows (rowIndex z)).f) y := by
    have hn := hpr y
    rw [hConv,hRaise,hExtra2] at hn
    have h := sparse_readPrice_signed_decode54 hP ha (U\L)
      (readWord dShiftedWord) (readWord eShiftedWord) (readWord fShiftedWord)
      shift (readWord cShiftedWord y) y hfd hfe hn
    simpa only [hdShift,heShift,hfShift] using h
  have hsum : ∑z : Cube 9,readWord baseShiftedWord z=17086063920359048 := by
    rw [←total_unpackWord54 hB hbaseW]
    exact totalbase_checked
  have hdebt : ∑y∈U\L,(shift-readWord cShiftedWord y)=0 := by
    rw [←debt_unpackWord54 hB hcW (U\L) hE shift]
    exact debt_checked
  have hscore : integerRangeScore54 (U\L) (fun z => (scalarRows (rowIndex z)).baseline)
      (fun y => (readWord cShiftedWord y : Int)-shift) 0 1 ((shift : Int)-shift)=1011824832332424 := by
    simp_rw [←hbShift]
    rw [integerRangeScore54_shifted,hsum,hdebt]
    norm_num [baseShift]
  have hLower := scalarRows_sparse_family_lower54 hP ha common_concave hLA hAU
    (fun z => rowAl (rowIndex z)) (fun z => rowAu (rowIndex z))
    (fun z => rowK1 (rowIndex z)) (fun z => rowK2 (rowIndex z))
    (fun z => scalarRows (rowIndex z)) (fun y => (readWord cShiftedWord y : Int)-shift)
    meanError ((shift : Int)-shift) (lo:=0) (hi:=1) (Nat.zero_le _)
    (by rw [hLcard];omega) hlAmount huAmount heAmount hdAmount
    (fun z => scalar_rows_sound (rowIndex z)) hPrice
  rw [hscore] at hLower
  exact scalar_family_positive_of_lower54 (by norm_num) hLower

#print axioms leaf_family_positive
end
end HalfOrder.UnbalancedBase54.NineG2Up513
