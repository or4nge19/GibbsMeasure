/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryMinimum
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LinearizingBackground
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitaryPi
public import GibbsMeasure.Mathlib.MeasureTheory.Function.JacobianChart
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The local fibre chart of the special unitary block average

One averaging step `M = torusSpecialUnitaryBlockAverageMap L N` from the fine torus
`(ℤ/LN)^ι` to the coarse torus `(ℤ/N)^ι`, gauge group `SU(n)` (research note RS12
`notes_measure_bridge.md` §3, leaf J1).

**Real fields.** The fields `Y → 𝔰𝔲(n)`, `𝔰𝔲(n) = tracelessSelfAdjoint n` in the convention
`U = exp (i X)`, sit in the matrix fields by `lieIncl`, with the projection `lieProj` (the traceless
part of the Hermitian part) as a left inverse (`lieProj_lieIncl`) and a right inverse on the
Hermitian traceless fields (`lieIncl_lieProj`). The linearised average `Q` and Bałaban's right
inverse `h` restrict to them (`lieQ`, `lieH`, `lieQ_lieH`); `h` vanishes off the axial bonds.

**The chart map** (`chartMap`): `Ψ(X) = (1 - h Q) Re(rel(X)) + h Re(b(X))`, with `b(X) = G X`
for a coarse constraint `G` (the double-contour constraint `coarseLogC`, `b(X) = -i log M(exp i X)`,
CMP 109 (0.4); or the constraint (0.12) `barycentricCoarseLogC r`) and
`rel(X) = -i log(exp (i X) exp (-i Z(b(X))))` (`chartRel`, Bałaban's `mulChart` at the background
`Z(b)` of `specialUnitaryBackgroundField` of `G`). For every `G` vanishing and analytic at `0`
with linearisation `linearAverageC` it is real-analytic at `0` (`analyticAt_chartMap`),
`Q Ψ(X) = Re b(X)` (`lieQ_chartMap`), and its derivative at `0` is injective
(`chartDeriv_injective`): it is the identity on `ker Q`, because the relative coordinate has
derivative `id` there (`fderiv_chartRel_of_eq_zero`), and `Q D₀ = Q`. No knowledge of the
derivative of the background is needed. Near `0` the block average is
`M(exp i X) = exp (i Re b(X))` at `G = coarseLogC` (`eventually_blockAverage_expI`); the fibre
chart below is the one of `M` at `G = coarseLogC`.

**The chart** (RS12 `notes_measure_bridge.md` Theorem 3.2, (3.35)). By the inverse function theorem
`Ψ` is a local homeomorphism (`exists_localInverse_chartMap`). With the splitting
`F × ker Q ≃ E`, `(b, ξ) ↦ h b + ξ` (`chartSplitEquiv`), the inverse chart
`G(b, ξ) = Ψ⁻¹(h b + ξ)` on a product of balls solves the constraint
`M(exp i G(b, ξ)) = exp i b` and changes Lebesgue measure with an a.e. nonzero Jacobian
(`exists_chartInverse`). Composed with Haar measure in exponential coordinates on the fine and the
coarse fields (`Matrix.specialUnitaryGroup.eventually_exists_pi_density`), this is a local fibre
chart of the special unitary block average for Haar measure, over a coarse region of positive
measure and with a skeleton of positive measure in the free fields `ker Q`
(`exists_isLocalFibreChart_blockAverage`). On every link off the axial bonds the chart is the free
coordinate times the background: `Θ(y, ξ)_l = exp (i ξ_l) exp (i Z(log y))_l`
(`chartMap_apply_of_not_mem`, `eventually_chartRel_spec`), so a window on the free relative
coordinates `log(U_l V_l⁻¹)` with `V = exp (i Z(log M U))` pulls back to a set of `ξ` independent of
`y` (RS12 (3.22)–(3.25)). The chart is local; no chart into the small-plaquette support is global
(RS12 Theorem 2.1). The inverse function theorem replaces the jointly
holomorphic Picard solution of RS12 (3.6)–(3.12): `Ψ` is explicit and analytic, and its inverse is
not needed in closed form.
-/

@[expose] public section

open Complex Filter Topology Metric Set
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### `𝔰𝔲(n)`-valued fields -/

section LieFields

variable (n : Type*) [Fintype n] (Y : Type*)

/-- **The inclusion of `𝔰𝔲(n)`-valued fields** into the matrix fields. -/
noncomputable def lieIncl : (Y → Matrix.tracelessSelfAdjoint n) →L[ℝ] (Y → Matrix n n ℂ) :=
  ContinuousLinearMap.pi fun l ↦ (Matrix.tracelessSelfAdjoint n).subtypeL ∘L
    ContinuousLinearMap.proj l

variable {n Y} in
@[simp]
theorem lieIncl_apply (X : Y → Matrix.tracelessSelfAdjoint n) (l : Y) :
    lieIncl n Y X l = (X l : Matrix n n ℂ) :=
  rfl

variable {n Y} in
theorem lieIncl_mem_tracelessFields (X : Y → Matrix.tracelessSelfAdjoint n) :
    lieIncl n Y X ∈ tracelessFields n Y :=
  fun l ↦ (X l).2.2

variable {n Y} in
theorem lieIncl_injective : Function.Injective (lieIncl n Y) := fun _ _ h ↦
  funext fun l ↦ Subtype.ext (congrFun h l)

variable [DecidableEq n]

/-- **The projection onto the `𝔰𝔲(n)`-valued fields**: linkwise the traceless part of the
Hermitian part. -/
noncomputable def lieProj : (Y → Matrix n n ℂ) →L[ℝ] (Y → Matrix.tracelessSelfAdjoint n) :=
  ContinuousLinearMap.pi fun l ↦ (Matrix.tracelessPart n ∘L
    LinearMap.toContinuousLinearMap (realPart : Matrix n n ℂ →ₗ[ℝ] selfAdjoint (Matrix n n ℂ)))
      ∘L ContinuousLinearMap.proj l

variable {n Y}

theorem fieldStar_lieIncl (X : Y → Matrix.tracelessSelfAdjoint n) :
    fieldStar (lieIncl n Y X) = lieIncl n Y X :=
  funext fun l ↦ (X l).2.1

theorem coe_lieProj_apply (Z : Y → Matrix n n ℂ) (l : Y) :
    (lieProj n Y Z l : Matrix n n ℂ) = Matrix.tracelessPart n (realPart (Z l)) :=
  rfl

/-- **`lieProj` is a left inverse of `lieIncl`.** -/
theorem lieProj_lieIncl (X : Y → Matrix.tracelessSelfAdjoint n) :
    lieProj n Y (lieIncl n Y X) = X := by
  funext l
  have h : (realPart ((X l : Matrix n n ℂ)) : selfAdjoint (Matrix n n ℂ)) =
      Matrix.tracelessToSelfAdjoint n (X l) :=
    selfAdjoint.realPart_coe (x := Matrix.tracelessToSelfAdjoint n (X l))
  change Matrix.tracelessPart n (realPart (X l : Matrix n n ℂ)) = X l
  rw [h, Matrix.tracelessPart_tracelessToSelfAdjoint]

/-- **`lieIncl` is a right inverse of `lieProj` on the Hermitian traceless fields.** -/
theorem lieIncl_lieProj {Z : Y → Matrix n n ℂ} (hZ : fieldStar Z = Z)
    (htr : Z ∈ tracelessFields n Y) : lieIncl n Y (lieProj n Y Z) = Z := by
  funext l
  have hl : star (Z l) = Z l := congrFun hZ l
  have hre : ((realPart (Z l) : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) = Z l := by
    rw [realPart_apply_coe, hl, ← two_smul ℝ (Z l), smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  rw [lieIncl_apply, coe_lieProj_apply, Matrix.coe_tracelessPart, hre, htr l, Complex.zero_re,
    zero_div, zero_smul, sub_zero]

end LieFields

/-! ### The linearised average and its right inverse on `𝔰𝔲(n)`-valued fields -/

section Linear

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (n : Type*) [Fintype n] [DecidableEq n]
  (L N : ℕ) [NeZero L] [NeZero N]

/-- **The linearised block average** `Q` on `𝔰𝔲(n)`-valued fields. -/
noncomputable def lieQ : (LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) →L[ℝ]
    (LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) :=
  lieProj n _ ∘L ((fderiv ℂ (coarseLogC (A := Matrix n n ℂ) (ι := ι) L N) 0).restrictScalars ℝ)
    ∘L lieIncl n _

/-- **Bałaban's right inverse** `h` on `𝔰𝔲(n)`-valued fields. -/
noncomputable def lieH : (LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) →L[ℝ]
    (LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) :=
  lieProj n _ ∘L ((axialBondFieldCLM (Matrix n n ℂ) L N).restrictScalars ℝ) ∘L lieIncl n _

variable {n L N}

theorem lieIncl_lieQ (X : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) :
    lieIncl n _ (lieQ (ι := ι) n L N X) = linearAverageC L N (lieIncl n _ X) := by
  have hQ : fderiv ℂ (coarseLogC (A := Matrix n n ℂ) (ι := ι) L N) 0 (lieIncl n _ X) =
      linearAverageC L N (lieIncl n _ X) := fderiv_coarseLogC_zero_apply _
  simp only [lieQ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', hQ]
  refine lieIncl_lieProj ?_ (linearAverageC_mem_tracelessFields (lieIncl_mem_tracelessFields X))
  have h := linearAverageC_star (L := L) (N := N) (lieIncl n _ X)
  rw [show (fun l ↦ star (lieIncl n _ X l)) = lieIncl n _ X from fieldStar_lieIncl X] at h
  funext c
  exact (congrFun h c).symm

theorem lieIncl_lieH (B : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) :
    lieIncl n _ (lieH (ι := ι) n L N B) = axialBondFieldC L N (lieIncl n _ B) := by
  simp only [lieH, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    axialBondFieldCLM_apply]
  refine lieIncl_lieProj ?_ (axialBondFieldC_mem_tracelessFields (lieIncl_mem_tracelessFields B))
  rw [← axialBondFieldC_fieldStar, fieldStar_lieIncl]

/-- **`h` is a right inverse of `Q`** on `𝔰𝔲(n)`-valued fields. -/
theorem lieQ_lieH (B : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) :
    lieQ (ι := ι) n L N (lieH n L N B) = B := by
  refine lieIncl_injective ?_
  rw [lieIncl_lieQ, lieIncl_lieH, linearAverageC_axialBondFieldC]

/-- **`h` vanishes off the axial bonds.** -/
theorem lieH_apply_eq_zero (B : LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n)
    {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : l ∉ Set.range (axialBondLink L N)) :
    lieH (ι := ι) n L N B l = 0 := by
  have h := congrFun (lieIncl_lieH (L := L) (N := N) B) l
  rw [lieIncl_apply, axialBondFieldC_eq_zero _ hl] at h
  exact Subtype.ext h

end Linear

/-! ### The chart map -/

section MulChart

variable {Y A : Type*} [Fintype Y] [CStarAlgebra A]

/-- **Bałaban's multiplicative chart is analytic at the flat field**, jointly in the background
and the field. -/
theorem analyticAt_mulChart_zero :
    AnalyticAt ℂ (fun q : (Y → A) × (Y → A) ↦ mulChart q.1 q.2) 0 := by
  obtain ⟨ρ, hρ, han, -⟩ := NormedSpace.exists_ball_localLog A
  refine analyticAt_mulChart han fun l ↦ ?_
  simp [hρ]

omit [Fintype Y] in
/-- **The multiplicative chart has derivative `id` in the field at the flat background.** -/
theorem fderiv_mulChart_zero_inr [Finite Y] (Z : Y → A) :
    fderiv ℂ (fun q : (Y → A) × (Y → A) ↦ mulChart q.1 q.2) 0 (0, Z) = Z := by
  have := Fintype.ofFinite Y
  have hm := (analyticAt_mulChart_zero (Y := Y) (A := A)).differentiableAt.hasFDerivAt
  have h1 : HasFDerivAt (fun B : Y → A ↦ mulChart 0 B)
      ((fderiv ℂ (fun q : (Y → A) × (Y → A) ↦ mulChart q.1 q.2) 0).comp
        (ContinuousLinearMap.inr ℂ (Y → A) (Y → A))) 0 := by
    have hin : HasFDerivAt (fun B : Y → A ↦ ((0 : Y → A), B))
        (ContinuousLinearMap.inr ℂ (Y → A) (Y → A)) 0 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have := hm.comp (0 : Y → A) (by simpa using hin)
    simpa using this
  have h2 : HasFDerivAt (fun B : Y → A ↦ mulChart 0 B) (ContinuousLinearMap.id ℂ _) 0 :=
    (hasFDerivAt_id _).congr_of_eventuallyEq (eventually_mulChart_zero.mono fun B hB ↦ hB)
  have := congrArg (fun T : (Y → A) →L[ℂ] (Y → A) ↦ T Z) (h1.unique h2)
  simpa using this

end MulChart

section Chart

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N] (o : List ι)
  (G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
    LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)

variable (n L N) in
/-- **The background field** `Z(b)` of a coarse field `b` for the coarse constraint `G` (the
double-contour constraint `coarseLogC L N` of CMP 109 (0.4), or the constraint (0.12)
`barycentricCoarseLogC L N r`): the axial-gauge constrained critical field of the `SU(n)` problem
(`specialUnitaryBackgroundField`), as a matrix field. -/
noncomputable def chartBackground (b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) :
    LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ :=
  ((specialUnitaryBackgroundField n L N o G (tracelessProj n _ b)).1 :
    LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)

variable (n L N) in
/-- **The relative coordinate** `-i log (exp (i Z) exp (-i Z(b)))` of a fine field `Z` with respect
to the background field of its coarse field `b = G Z` (at (0.4) `b = -i log M(exp (i Z))`). -/
noncomputable def chartRel (Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) :
    LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ :=
  mulChart (-chartBackground n L N o G (G Z)) Z

variable (n L N) in
/-- **The free projection** `1 - h Q` onto the kernel of `Q`. -/
noncomputable def lieFreeProj :
    (LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) →L[ℝ]
      (LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) :=
  ContinuousLinearMap.id ℝ _ - lieH n L N ∘L lieQ n L N

variable (n L N) in
/-- **The chart map** on `𝔰𝔲(n)`-valued fine fields for the coarse constraint `G`:
`Ψ(X) = (1 - h Q) Re(rel(X)) + h Re(G X)` (at (0.4) `G X = -i log M(exp (i X))`). Its free-link
part is the relative coordinate, its coarse part (`lieQ ∘ Ψ`) the coarse field. -/
noncomputable def chartMap
    (X : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) :
    LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n :=
  lieFreeProj n L N (lieProj n _ (chartRel n L N o G (lieIncl n _ X))) +
    lieH n L N (lieProj n _ (G (lieIncl n _ X)))

variable {o G}

theorem chartBackground_zero (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) :
    chartBackground n L N o G 0 = 0 := by
  have h := (isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField (n := n)
    (L := L) (N := N) ho ho' hG).1
  simp [chartBackground, h]

theorem analyticAt_chartBackground (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) :
    AnalyticAt ℂ (chartBackground n L N o G) 0 := by
  have hψ := (isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField (n := n)
    (L := L) (N := N) ho ho' hG).2.1
  rw [← map_zero (tracelessProj n (LatticeLink (ι → ZMod N) ι))] at hψ
  have h1 := hψ.comp ((tracelessProj n (LatticeLink (ι → ZMod N) ι)).analyticAt 0)
  have h2 := ((ContinuousLinearMap.fst ℂ (tracelessAxialFields n L N o)
    (StrongDual ℂ (tracelessFields n (LatticeLink (ι → ZMod N) ι)))).analyticAt _).comp h1
  exact ((tracelessAxialFields n L N o).subtypeL.analyticAt _).comp h2

theorem chartRel_zero (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) :
    chartRel n L N o G 0 = 0 := by
  simp only [chartRel, hG.1, chartBackground_zero ho ho' hG, neg_zero]
  funext l
  simp [mulChart, (NormedSpace.localLog_spec ℂ (Matrix n n ℂ)).2.1]

theorem analyticAt_chartRel (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) :
    AnalyticAt ℂ (chartRel n L N o G) 0 := by
  have hB : AnalyticAt ℂ (fun Z ↦ chartBackground n L N o G (G Z)) 0 :=
    (analyticAt_chartBackground (n := n) (L := L) (N := N) ho ho' hG).comp_of_eq hG.2.1 hG.1
  have hp : AnalyticAt ℂ (fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
      (-chartBackground n L N o G (G Z), Z)) 0 := hB.neg.prod analyticAt_id
  have hp0 : ((fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
      (-chartBackground n L N o G (G Z), Z)) 0) = 0 := by
    simp [hG.1, chartBackground_zero ho ho' hG]
  have hm : AnalyticAt ℂ (fun q : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ×
      (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ↦ mulChart q.1 q.2)
      ((fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
        (-chartBackground n L N o G (G Z), Z)) 0) := by
    rw [hp0]
    exact analyticAt_mulChart_zero
  exact AnalyticAt.comp (f := fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
    (-chartBackground n L N o G (G Z), Z)) hm hp

/-- **The derivative of the relative coordinate is `id` on the kernel of `G′(0)`.** -/
theorem fderiv_chartRel_of_eq_zero (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    {Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ} (hZ : fderiv ℂ G 0 Z = 0) :
    fderiv ℂ (chartRel n L N o G) 0 Z = Z := by
  have hB := analyticAt_chartBackground (n := n) (L := L) (N := N) ho ho' hG
  rw [← hG.1] at hB
  have hBC := hB.differentiableAt.hasFDerivAt.comp (0 : LatticeLink _ ι → Matrix n n ℂ)
    hG.2.1.differentiableAt.hasFDerivAt
  have hp := hBC.neg.prodMk (hasFDerivAt_id (𝕜 := ℂ)
    (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ))
  have hp0 : ((fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
      (-chartBackground n L N o G (G Z), Z)) 0) = 0 := by
    simp [hG.1, chartBackground_zero ho ho' hG]
  set m := fun q : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ×
    (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) ↦ mulChart q.1 q.2
  have hm : HasFDerivAt m (fderiv ℂ m 0) ((fun Z : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix n n ℂ ↦ (-chartBackground n L N o G (G Z), Z)) 0) := by
    rw [hp0]
    exact analyticAt_mulChart_zero.differentiableAt.hasFDerivAt
  have hR := HasFDerivAt.comp (f := fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
    (-chartBackground n L N o G (G Z), Z))
    (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) hm hp
  have hR' : fderiv ℂ (chartRel n L N o G) 0 = _ := hR.fderiv
  rw [hR']
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    neg_apply, hZ, map_zero, neg_zero, ContinuousLinearMap.id_apply]
  exact fderiv_mulChart_zero_inr Z

/-! ### The derivative of the chart map at the flat field -/

variable (n L N o G) in
/-- **The derivative of the chart map at the flat field**:
`D₀ = (1 - h Q) Re(rel′(0)) + h Re(G′(0))`, and `Re G′(0) = Q` on `𝔰𝔲(n)` fields when `G` has
linearisation `linearAverageC` (`chartDeriv_injective`). -/
noncomputable def chartDeriv :
    (LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) →L[ℝ]
      (LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) :=
  (lieFreeProj n L N ∘L lieProj n _) ∘L
      (((fderiv ℂ (chartRel n L N o G) 0).restrictScalars ℝ) ∘L lieIncl n _) +
    (lieH n L N ∘L lieProj n _) ∘L (((fderiv ℂ G 0).restrictScalars ℝ) ∘L lieIncl n _)

theorem lieQ_lieFreeProj (Y : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) :
    lieQ n L N (lieFreeProj n L N Y) = 0 := by
  simp [lieFreeProj, lieQ_lieH]

/-- **The coarse part of the chart map is the coarse field**: `Q Ψ(X) = Re(G X)`. -/
theorem lieQ_chartMap (X : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) :
    lieQ n L N (chartMap n L N o G X) = lieProj n _ (G (lieIncl n _ X)) := by
  rw [chartMap, map_add, lieQ_lieFreeProj, zero_add, lieQ_lieH]

theorem analyticAt_chartMap (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) :
    AnalyticAt ℝ (chartMap n L N o G) 0 := by
  have hR := (analyticAt_chartRel (n := n) (L := L) (N := N) ho ho' hG).restrictScalars
    (𝕜 := ℝ)
  have hC := hG.2.1.restrictScalars (𝕜 := ℝ)
  rw [← map_zero (lieIncl n (LatticeLink (ι → ZMod (L * N)) ι))] at hR hC
  have hI := (lieIncl n (LatticeLink (ι → ZMod (L * N)) ι)).analyticAt
    (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n)
  have h1 := ((lieFreeProj n L N ∘L lieProj n (LatticeLink (ι → ZMod (L * N)) ι)).analyticAt
    _).comp (hR.comp hI)
  have h2 := ((lieH n L N ∘L lieProj n (LatticeLink (ι → ZMod N) ι)).analyticAt _).comp
    (hC.comp hI)
  exact h1.add h2

theorem hasFDerivAt_chartMap (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) :
    HasFDerivAt (chartMap n L N o G) (chartDeriv n L N o G) 0 := by
  have hR := ((analyticAt_chartRel (n := n) (L := L) (N := N) ho
    ho' hG).differentiableAt.hasFDerivAt).restrictScalars ℝ
  have hC := (hG.2.1.differentiableAt.hasFDerivAt).restrictScalars ℝ
  rw [← map_zero (lieIncl n (LatticeLink (ι → ZMod (L * N)) ι))] at hR hC
  have hI := (lieIncl n (LatticeLink (ι → ZMod (L * N)) ι)).hasFDerivAt
    (x := (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n))
  have h1 := (lieFreeProj n L N ∘L lieProj n (LatticeLink (ι → ZMod (L * N)) ι)).hasFDerivAt.comp
    (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n)
    (hR.comp (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) hI)
  have h2 := (lieH n L N ∘L lieProj n (LatticeLink (ι → ZMod N) ι)).hasFDerivAt.comp
    (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n)
    (hC.comp (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) hI)
  exact h1.add h2

/-- **The derivative of the chart map at the flat field is injective**: on the kernel of `Q` it
is the identity (`fderiv_chartRel_of_eq_zero`), and `Q D₀ = Q` because `G` has linearisation
`linearAverageC`. -/
theorem chartDeriv_injective (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) :
    Function.Injective (chartDeriv n L N o G) := by
  refine (injective_iff_map_eq_zero (chartDeriv n L N o G)).2 fun X hX' ↦ ?_
  have hQX : fderiv ℂ G 0 (lieIncl n _ X) = lieIncl n _ (lieQ n L N X) := by
    rw [lieIncl_lieQ]
    exact fderiv_apply_eq_of_hasDerivAt_real_line hG.2.1.differentiableAt
      (by simpa using hG.2.2 (lieIncl n _ X))
  have hQ : lieQ n L N (chartDeriv n L N o G X) = lieQ n L N X := by
    simp only [chartDeriv, add_apply, ContinuousLinearMap.comp_apply,
      map_add, lieQ_lieFreeProj, zero_add, lieQ_lieH, ContinuousLinearMap.coe_restrictScalars',
      hQX, lieProj_lieIncl]
  have hQ0 : lieQ n L N X = 0 := by rw [← hQ, hX', map_zero]
  have hR := fderiv_chartRel_of_eq_zero (n := n) (L := L) (N := N) ho ho' hG
    (Z := lieIncl n _ X) (by rw [hQX, hQ0, map_zero])
  have hD : chartDeriv n L N o G X = X := by
    simp only [chartDeriv, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', hR, lieProj_lieIncl, hQX, hQ0, map_zero,
      add_zero, lieFreeProj, sub_apply, ContinuousLinearMap.id_apply,
      sub_zero]
  rw [← hD, hX']

theorem chartMap_zero (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0) :
    chartMap n L N o G 0 = 0 := by
  simp [chartMap, chartRel_zero ho ho' hG, hG.1]

/-- **Off the axial bonds the chart map is the relative coordinate.** -/
theorem chartMap_apply_of_not_mem
    (X : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n)
    {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : l ∉ Set.range (axialBondLink L N)) :
    chartMap n L N o G X l = lieProj n _ (chartRel n L N o G (lieIncl n _ X)) l := by
  rw [chartMap, Pi.add_apply, lieH_apply_eq_zero _ hl, add_zero, lieFreeProj, sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, Pi.sub_apply,
    lieH_apply_eq_zero _ hl, sub_zero]

end Chart

/-! ### Reality near the flat field and the fibre relation -/

section Reality

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N]

open Matrix.specialUnitaryGroup in
theorem expI_comp_eq_specialUnitaryField {Y : Type*} (X : Y → Matrix.tracelessSelfAdjoint n) :
    (fun l ↦ expI (X l)) =
      specialUnitaryField (lieIncl n Y X) (fieldStar_lieIncl X) (lieIncl_mem_tracelessFields X) :=
  funext fun _ ↦ Subtype.ext rfl

omit [DecidableEq n] in
theorem tendsto_lieIncl_zero {Y : Type*} :
    Tendsto (lieIncl n Y) (𝓝 0) (𝓝 0) := by
  simpa using (lieIncl n Y).continuous.tendsto 0

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **Near the flat field the coarse field of an `𝔰𝔲(n)` field is Hermitian and traceless**, for a
coarse constraint `G` commuting with the adjoint near `0` and mapping traceless fields to
traceless fields near `0` (at (0.4) `eventually_coarseLogC_star`,
`eventually_coarseLogC_mem_tracelessFields`; at (0.12) `eventually_barycentricCoarseLogC_star`,
`eventually_barycentricCoarseLogC_mem_tracelessFields`). -/
theorem eventually_lieIncl_lieProj_coarseLogC
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)) :
    ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n),
      lieIncl n _ (lieProj n _ (G (lieIncl n _ X))) = G (lieIncl n _ X) := by
  filter_upwards [tendsto_lieIncl_zero.eventually hGs, tendsto_lieIncl_zero.eventually hGt]
    with X h1 h2
  refine lieIncl_lieProj ?_ (h2 (lieIncl_mem_tracelessFields X))
  have hs : (fun l ↦ star (lieIncl n _ X l)) = lieIncl n _ X := fieldStar_lieIncl X
  rw [hs] at h1
  funext c
  exact (congrFun h1 c).symm

open Matrix.specialUnitaryGroup in
/-- **The block average in exponential coordinates** near the flat field:
`M(exp (i X)) = exp (i Re(-i log M(exp (i X))))`. -/
theorem eventually_blockAverage_expI :
    ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n),
      torusSpecialUnitaryBlockAverageMap L N (fun l ↦ expI (X l)) =
        fun c ↦ expI (lieProj n _ (coarseLogC L N (lieIncl n _ X)) c) := by
  filter_upwards [tendsto_lieIncl_zero.eventually
      (eventually_torusSpecialUnitaryBlockAverageMap_specialUnitaryField (n := n) (ι := ι)
        (L := L) (N := N)), eventually_lieIncl_lieProj_coarseLogC (G := coarseLogC L N)
      (eventually_coarseLogC_star (A := Matrix n n ℂ) (ι := ι) (L := L) (N := N))
      (eventually_coarseLogC_mem_tracelessFields (n := n) (ι := ι) (L := L) (N := N))]
    with X hM hre
  rw [expI_comp_eq_specialUnitaryField, expI_comp_eq_specialUnitaryField]
  exact hM (fieldStar_lieIncl X) (lieIncl_mem_tracelessFields X) _ (fieldStar_lieIncl _)
    (lieIncl_mem_tracelessFields _) hre.symm

/-- The local logarithm near `1` commutes with `⋆`, takes inverses to opposites, takes
determinant-one matrices to traceless ones and inverts `exp`. -/
theorem exists_ball_localLog_matrix : ∃ ρ > 0, ∀ a : Matrix n n ℂ, ‖a - 1‖ < ρ →
    (NormedSpace.localLog ℂ (Matrix n n ℂ) (star a) =
        star (NormedSpace.localLog ℂ (Matrix n n ℂ) a) ∧
      ∀ u : (Matrix n n ℂ)ˣ, (u : Matrix n n ℂ) = a →
        NormedSpace.localLog ℂ (Matrix n n ℂ) ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
          -NormedSpace.localLog ℂ (Matrix n n ℂ) a) ∧
    (a.det = 1 → (NormedSpace.localLog ℂ (Matrix n n ℂ) a).trace = 0) ∧
    NormedSpace.exp (NormedSpace.localLog ℂ (Matrix n n ℂ) a) = a := by
  have h := ((NormedSpace.eventually_localLog_star ℂ (Matrix n n ℂ)).and
    (NormedSpace.eventually_localLog_inv ℂ (Matrix n n ℂ))).and
    (eventually_trace_localLog_eq_zero.and (NormedSpace.localLog_spec ℂ (Matrix n n ℂ)).2.2.2.2)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨ρ, hρ, fun a ha ↦ hball (by rwa [dist_eq_norm])⟩

/-- **The relative coordinate near the flat field**: for `X` near `0`, `rel(X)` is Hermitian and
traceless, and `exp (i rel(X)) = exp (i X) exp (-i Z(G X))` linkwise, for a coarse constraint `G`
with the hypotheses of `isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField`,
commuting with the adjoint near `0` and mapping traceless fields to traceless fields near `0`
(at (0.4) `coarseLogC`; at (0.12) `barycentricCoarseLogC r` for small `r`). -/
theorem eventually_chartRel_spec {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    (hGt : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι) →
        G Z ∈ tracelessFields n (LatticeLink (ι → ZMod N) ι)) :
    ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n),
      lieIncl n _ (lieProj n _ (chartRel n L N o G (lieIncl n _ X))) =
        chartRel n L N o G (lieIncl n _ X) ∧
      ∀ l, NormedSpace.exp (I • chartRel n L N o G (lieIncl n _ X) l) =
        NormedSpace.exp (I • (X l : Matrix n n ℂ)) *
          NormedSpace.exp (I • -chartBackground n L N o G (G (lieIncl n _ X)) l) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  obtain ⟨ρ, hρ, hlog⟩ := exists_ball_localLog_matrix (n := n)
  have hψ := isSpecialUnitaryBackgroundFieldChart_specialUnitaryBackgroundField (n := n)
    (L := L) (N := N) ho ho' hG
  -- the coarse field and the background tend to `0`
  have hC : ContinuousAt (fun X : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.tracelessSelfAdjoint n ↦ G (lieIncl n _ X)) 0 :=
    hG.2.1.continuousAt.comp_of_eq (lieIncl n _).continuous.continuousAt (map_zero _)
  have hC0 : G (lieIncl n _ 0) = 0 := by rw [map_zero, hG.1]
  have hB : ContinuousAt (fun X : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.tracelessSelfAdjoint n ↦ chartBackground n L N o G (G (lieIncl n _ X))) 0 :=
    (analyticAt_chartBackground ho ho' hG).continuousAt.comp_of_eq hC hC0
  have hB0 : chartBackground n L N o G (G (lieIncl n _
      (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n))) = 0 := by
    rw [hC0, chartBackground_zero ho ho' hG]
  -- the products `exp (i X) exp (-i Z)` are near `1`
  have hP : ∀ᶠ X in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n),
      ∀ l, ‖NormedSpace.exp (I • (X l : Matrix n n ℂ)) *
        NormedSpace.exp (I • -chartBackground n L N o G (G (lieIncl n _ X)) l) - 1‖ < ρ := by
    refine Filter.eventually_all.2 fun l ↦ ?_
    have h1 : Tendsto (fun X : LatticeLink (ι → ZMod (L * N)) ι →
        Matrix.tracelessSelfAdjoint n ↦ NormedSpace.exp (I • (X l : Matrix n n ℂ)) *
          NormedSpace.exp (I • -chartBackground n L N o G (G (lieIncl n _ X)) l))
        (𝓝 0) (𝓝 1) := by
      have hx : Tendsto (fun X : LatticeLink (ι → ZMod (L * N)) ι →
          Matrix.tracelessSelfAdjoint n ↦ (X l : Matrix n n ℂ)) (𝓝 0) (𝓝 0) :=
        (continuous_subtype_val.comp (continuous_apply l)).tendsto' _ _ (by simp)
      have hz : Tendsto (fun X : LatticeLink (ι → ZMod (L * N)) ι →
          Matrix.tracelessSelfAdjoint n ↦
            -chartBackground n L N o G (G (lieIncl n _ X)) l) (𝓝 0) (𝓝 0) := by
        have h : ContinuousAt (fun X : LatticeLink (ι → ZMod (L * N)) ι →
            Matrix.tracelessSelfAdjoint n ↦
              -chartBackground n L N o G (G (lieIncl n _ X)) l) 0 :=
          ((continuous_apply l).continuousAt.comp hB).neg
        have h0 : -chartBackground n L N o G (G (lieIncl n _
            (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n))) l = 0 := by
          rw [hB0]
          simp
        exact h0 ▸ h.tendsto
      have := ((NormedSpace.exp_continuous.tendsto _).comp (hx.const_smul I)).mul
        ((NormedSpace.exp_continuous.tendsto _).comp (hz.const_smul I))
      simpa using this
    exact (h1.sub_const 1).norm.eventually (gt_mem_nhds (by simpa using hρ))
  -- the background is Hermitian
  have hb : Tendsto (fun X : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n ↦
      tracelessProj n _ (G (lieIncl n _ X))) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun X : LatticeLink (ι → ZMod (L * N)) ι →
        Matrix.tracelessSelfAdjoint n ↦ tracelessProj n _ (G (lieIncl n _ X))) 0 :=
      (tracelessProj n (LatticeLink (ι → ZMod N) ι)).continuous.continuousAt.comp hC
    have h0 : tracelessProj n _ (G (lieIncl n _
        (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n))) = 0 := by
      rw [hC0, map_zero]
    exact h0 ▸ h.tendsto
  filter_upwards [hP, eventually_lieIncl_lieProj_coarseLogC hGs hGt,
    hb.eventually (hψ.eventually_tracelessAxialStar hG.2.1 hGs)] with X hPX hre hstar
  set c := G (lieIncl n _ X) with hc_def
  have hcmem : c ∈ tracelessFields n _ := by
    rw [← hre]
    exact lieIncl_mem_tracelessFields _
  have hcstar : fieldStar c = c := by
    rw [← hre]
    exact fieldStar_lieIncl _
  have hbstar : tracelessStar n _ (tracelessProj n _ c) = tracelessProj n _ c := by
    rw [tracelessProj_of_mem hcmem]
    exact Subtype.ext hcstar
  have hZstar : fieldStar (chartBackground n L N o G c) = chartBackground n L N o G c :=
    congrArg Subtype.val (hstar hbstar).1
  have hZ0 : fieldStar (-chartBackground n L N o G c) = -chartBackground n L N o G c := by
    rw [map_neg, hZstar]
  have hZtr : -chartBackground n L N o G c ∈ tracelessFields n _ :=
    neg_mem (coe_mem_tracelessFields o _)
  have hrelStar : fieldStar (chartRel n L N o G (lieIncl n _ X)) =
      chartRel n L N o G (lieIncl n _ X) := by
    have h := mulChart_fieldStar (fun a ha ↦ (hlog a ha).1) hZ0 hPX
      (fun l ↦ by rw [show star ((X l : Matrix n n ℂ)) = X l from (X l).2.1]; exact hPX l)
    have hfs : fieldStar (fun l ↦ (X l : Matrix n n ℂ)) = fun l ↦ (X l : Matrix n n ℂ) :=
      fieldStar_lieIncl X
    rw [hfs] at h
    exact h.symm
  have hrelTr : chartRel n L N o G (lieIncl n _ X) ∈ tracelessFields n _ :=
    mulChart_mem_tracelessFields (fun a ha ↦ (hlog a ha).2.1) hZtr
      (lieIncl_mem_tracelessFields X) hPX
  exact ⟨lieIncl_lieProj hrelStar hrelTr, fun l ↦ exp_I_smul_mulChart (hlog _ (hPX l)).2.2⟩

end Reality

/-- The Borel structure of the `𝔰𝔲(n)`-valued fields of a torus (registered explicitly: the
search through the metric topology of the product does not find it). -/
instance instBorelSpaceLieFields {ι n : Type*} [Finite ι] [Fintype n] {M : ℕ} [NeZero M] :
    BorelSpace (LatticeLink (ι → ZMod M) ι → Matrix.tracelessSelfAdjoint n) := by
  classical
  exact Pi.borelSpace

/-! ### The splitting `(b, ξ) ↦ ξ + h b` -/

section Split

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (n : Type*) [Fintype n] [DecidableEq n]
  (L N : ℕ) [NeZero L] [NeZero N]


/-- **The free fields** `ker Q`, the fibre coordinates of the chart. -/
noncomputable abbrev freeFields :
    Submodule ℝ (LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) :=
  LinearMap.ker (lieQ (ι := ι) n L N).toLinearMap

/-- **The splitting** `F × ker Q → E`, `(b, ξ) ↦ h b + ξ`, a linear isomorphism. -/
noncomputable def chartSplit :
    ((LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) × freeFields (ι := ι) n L N)
      →L[ℝ] (LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) :=
  (lieH n L N).coprod (freeFields (ι := ι) n L N).subtypeL

variable {n L N}

theorem chartSplit_apply (p : (LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) ×
    freeFields (ι := ι) n L N) :
    chartSplit n L N p = lieH n L N p.1 + (p.2 : LatticeLink _ ι → _) :=
  rfl

theorem lieQ_chartSplit (p : (LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) ×
    freeFields (ι := ι) n L N) : lieQ n L N (chartSplit n L N p) = p.1 := by
  have h : lieQ n L N (p.2 : LatticeLink _ ι → _) = 0 := LinearMap.mem_ker.1 p.2.2
  rw [chartSplit_apply, map_add, lieQ_lieH, h, add_zero]

theorem chartSplit_injective : Function.Injective (chartSplit (ι := ι) n L N) := by
  intro p q h
  have h1 : p.1 = q.1 := by rw [← lieQ_chartSplit p, ← lieQ_chartSplit q, h]
  refine Prod.ext h1 (Subtype.ext ?_)
  have h2 := h
  rw [chartSplit_apply, chartSplit_apply, h1] at h2
  exact add_left_cancel h2

theorem finrank_prod_freeFields :
    Module.finrank ℝ ((LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) ×
      freeFields (ι := ι) n L N) =
    Module.finrank ℝ (LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) := by
  have hsurj : LinearMap.range (lieQ (ι := ι) n L N).toLinearMap = ⊤ :=
    LinearMap.range_eq_top.2 fun b ↦ ⟨lieH n L N b, lieQ_lieH b⟩
  have : Module.Free ℝ (freeFields (ι := ι) n L N) :=
    Module.Free.of_divisionRing ℝ (freeFields (ι := ι) n L N)
  rw [Module.finrank_prod, ← LinearMap.finrank_range_add_finrank_ker
    (lieQ (ι := ι) n L N).toLinearMap, hsurj, finrank_top]

variable (n L N) in
/-- **The inverse of the splitting**: `Y ↦ (Q Y, (1 - h Q) Y)`. -/
noncomputable def chartUnsplit :
    (LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) →L[ℝ]
      ((LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) ×
        freeFields (ι := ι) n L N) :=
  (lieQ n L N).prod ((lieFreeProj n L N).codRestrict (freeFields (ι := ι) n L N)
    fun Y ↦ LinearMap.mem_ker.2 (lieQ_lieFreeProj Y))

variable (n L N) in
/-- **The splitting as a continuous linear equivalence** `F × ker Q ≃ E`. -/
noncomputable def chartSplitEquiv :
    ((LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n) × freeFields (ι := ι) n L N)
      ≃L[ℝ] (LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n) :=
  ContinuousLinearEquiv.equivOfInverse (chartSplit (ι := ι) n L N) (chartUnsplit n L N)
    (fun p ↦ by
      refine Prod.ext (lieQ_chartSplit p) (Subtype.ext ?_)
      change lieFreeProj n L N (chartSplit n L N p) = (p.2 : LatticeLink _ ι → _)
      rw [lieFreeProj, sub_apply, ContinuousLinearMap.comp_apply, lieQ_chartSplit,
        ContinuousLinearMap.id_apply, chartSplit_apply, add_sub_cancel_left])
    (fun Y ↦ by
      change lieH n L N (lieQ n L N Y) + lieFreeProj n L N Y = Y
      rw [lieFreeProj, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        add_sub_cancel])

theorem coe_chartSplitEquiv :
    ⇑(chartSplitEquiv (ι := ι) n L N) = chartSplit (ι := ι) n L N :=
  rfl

end Split

/-! ### The local fibre chart -/

section FibreChart

open MeasureTheory Measure
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

local notation "𝔈" => LatticeLink (ι → ZMod (L * N)) ι → Matrix.tracelessSelfAdjoint n
local notation "𝔉" => LatticeLink (ι → ZMod N) ι → Matrix.tracelessSelfAdjoint n
local notation "𝔎" => freeFields (ι := ι) n L N
local notation "𝔛" => LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ
local notation "𝔜" => LatticeLink (ι → ZMod N) ι → Matrix.specialUnitaryGroup n ℂ

open Matrix.specialUnitaryGroup in
/-- **The local inverse of the chart map** and a good neighbourhood of the flat field: the chart
map is a local homeomorphism `Φ` at `0` (inverse function theorem, `chartDeriv_injective`), and on
a ball about `0` it is differentiable with injective derivative, the block average is
`exp (i Re(-i log M(exp i X)))`, and the ball lies in a prescribed ball. -/
theorem exists_localInverse_chartMap (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {r : ℝ} (hr : 0 < r) :
    ∃ (Φ : OpenPartialHomeomorph 𝔈 𝔈) (δ : ℝ), 0 < δ ∧
      (Φ : 𝔈 → 𝔈) = chartMap n L N o (coarseLogC L N) ∧
      (0 : 𝔈) ∈ Φ.source ∧ ∀ X ∈ ball (0 : 𝔈) δ, X ∈ Φ.source ∧
        HasFDerivAt (chartMap n L N o (coarseLogC L N))
          (fderiv ℝ (chartMap n L N o (coarseLogC L N)) X) X ∧
        Function.Injective (fderiv ℝ (chartMap n L N o (coarseLogC L N)) X) ∧
        torusSpecialUnitaryBlockAverageMap L N (fun l ↦ expI (X l)) =
          (fun c ↦ expI (lieProj n _ (coarseLogC L N (lieIncl n _ X)) c)) ∧
        X ∈ ball (0 : 𝔈) r ∧
        lieIncl n _ (lieProj n _ (coarseLogC L N (lieIncl n _ X))) =
          coarseLogC L N (lieIncl n _ X) ∧
        lieIncl n _ (lieProj n _ (chartRel n L N o (coarseLogC L N) (lieIncl n _ X))) =
          chartRel n L N o (coarseLogC L N) (lieIncl n _ X) ∧
        ∀ l, NormedSpace.exp (I • chartRel n L N o (coarseLogC L N) (lieIncl n _ X) l) =
          NormedSpace.exp (I • (X l : Matrix n n ℂ)) *
            NormedSpace.exp (I • -chartBackground n L N o (coarseLogC L N)
              (coarseLogC L N (lieIncl n _ X)) l) := by
  have hG₀ : coarseLogC (A := Matrix n n ℂ) (ι := ι) L N 0 = 0 ∧
      AnalyticAt ℂ (coarseLogC (A := Matrix n n ℂ) (ι := ι) L N) 0 ∧
      ∀ h : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ,
        HasDerivAt (fun t : ℝ ↦ coarseLogC L N (t • h)) (linearAverageC L N h) 0 :=
    ⟨coarseLogC_zero, analyticAt_coarseLogC_zero, hasDerivAt_coarseLogC_smul_zero⟩
  have hGs := eventually_coarseLogC_star (A := Matrix n n ℂ) (ι := ι) (L := L) (N := N)
  have hGt := eventually_coarseLogC_mem_tracelessFields (n := n) (ι := ι) (L := L) (N := N)
  have hinj := chartDeriv_injective (n := n) (L := L) (N := N) ho ho' hG₀
  set D : 𝔈 ≃L[ℝ] 𝔈 :=
    (LinearEquiv.ofInjectiveEndo (chartDeriv n L N o (coarseLogC L N)).toLinearMap
      hinj).toContinuousLinearEquiv
  have hDcoe : (D : 𝔈 →L[ℝ] 𝔈) = chartDeriv n L N o (coarseLogC L N) := by
    ext X
    rfl
  have hA := analyticAt_chartMap (n := n) (L := L) (N := N) ho ho' hG₀
  have hstrict : HasStrictFDerivAt (chartMap n L N o (coarseLogC L N)) (D : 𝔈 →L[ℝ] 𝔈) 0 := by
    rw [hDcoe, ← (hasFDerivAt_chartMap ho ho' hG₀).fderiv]
    exact hA.hasStrictFDerivAt
  obtain ⟨Φ, hΦ, h0src⟩ : ∃ Φ : OpenPartialHomeomorph 𝔈 𝔈,
      (Φ : 𝔈 → 𝔈) = chartMap n L N o (coarseLogC L N) ∧ (0 : 𝔈) ∈ Φ.source :=
    ⟨hstrict.toOpenPartialHomeomorph (chartMap n L N o (coarseLogC L N)),
      hstrict.toOpenPartialHomeomorph_coe,
      hstrict.mem_toOpenPartialHomeomorph_source⟩
  -- a good neighbourhood of the flat field
  have hdet0 : (fderiv ℝ (chartMap n L N o (coarseLogC L N)) 0).det ≠ 0 := by
    rw [(hasFDerivAt_chartMap ho ho' hG₀).fderiv]
    exact ContinuousLinearMap.det_ne_zero_of_injective hinj
  have hdet : ∀ᶠ X in 𝓝 (0 : 𝔈), (fderiv ℝ (chartMap n L N o (coarseLogC L N)) X).det ≠ 0 :=
    (ContinuousLinearMap.continuous_det.continuousAt.comp hA.fderiv.continuousAt).eventually_ne
      hdet0
  have hgood : ∀ᶠ X in 𝓝 (0 : 𝔈), X ∈ Φ.source ∧
      AnalyticAt ℝ (chartMap n L N o (coarseLogC L N)) X ∧
      (fderiv ℝ (chartMap n L N o (coarseLogC L N)) X).det ≠ 0 ∧
      torusSpecialUnitaryBlockAverageMap L N (fun l ↦ expI (X l)) =
        (fun c ↦ expI (lieProj n _ (coarseLogC L N (lieIncl n _ X)) c)) ∧
      X ∈ ball (0 : 𝔈) r ∧
      (lieIncl n _ (lieProj n _ (coarseLogC L N (lieIncl n _ X))) =
          coarseLogC L N (lieIncl n _ X) ∧
        lieIncl n _ (lieProj n _ (chartRel n L N o (coarseLogC L N) (lieIncl n _ X))) =
          chartRel n L N o (coarseLogC L N) (lieIncl n _ X) ∧
        ∀ l, NormedSpace.exp (I • chartRel n L N o (coarseLogC L N) (lieIncl n _ X) l) =
          NormedSpace.exp (I • (X l : Matrix n n ℂ)) *
            NormedSpace.exp (I • -chartBackground n L N o (coarseLogC L N)
              (coarseLogC L N (lieIncl n _ X)) l)) :=
    Filter.Eventually.and (Φ.open_source.mem_nhds h0src : ∀ᶠ X in 𝓝 (0 : 𝔈), X ∈ Φ.source)
      (hA.eventually_analyticAt.and (hdet.and (eventually_blockAverage_expI.and
        (Filter.Eventually.and
          (ball_mem_nhds (0 : 𝔈) hr : ∀ᶠ X in 𝓝 (0 : 𝔈), X ∈ ball (0 : 𝔈) r)
          ((eventually_lieIncl_lieProj_coarseLogC hGs hGt).and
            (eventually_chartRel_spec ho ho' hG₀ hGs hGt))))))
  obtain ⟨δ, hδ, hgoodδ⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  refine ⟨Φ, δ, hδ, hΦ, h0src, fun X hX ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hgoodδ X hX
  exact ⟨h1, h2.differentiableAt.hasFDerivAt, ContinuousLinearMap.injective_of_det_ne_zero h3,
    h4, h5, h6, h7, h8⟩

open Matrix.specialUnitaryGroup in
/-- **The inverse chart on a product of balls** `ball 0 a × ball 0 ε ⊆ F × ker Q`:
`G(b, ξ) = Φ⁻¹(h b + ξ)` is measurable and injective, lands in a prescribed ball, solves the
constraint `M(exp i G(b, ξ)) = exp i b`, and pushes `(λ_F ⊗ λ_K)` with a Jacobian `j ≠ 0` a.e. to
Lebesgue measure on its image (`exists_restrict_image_eq_map_withDensity`). -/
theorem exists_chartInverse (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (ν : Measure (Matrix.tracelessSelfAdjoint n)) [ν.IsAddHaarMeasure] {r rY : ℝ} (hr : 0 < r)
    (hrY : 0 < rY) :
    ∃ (G : 𝔉 × 𝔎 → 𝔈) (a ε : ℝ) (j : 𝔉 × 𝔎 → ℝ≥0∞), 0 < a ∧ a ≤ rY ∧ 0 < ε ∧
      Measurable G ∧
      (∀ p ∈ ball (0 : 𝔉) a ×ˢ ball (0 : 𝔎) ε, G p ∈ ball (0 : 𝔈) r ∧
        torusSpecialUnitaryBlockAverageMap L N (fun l ↦ expI (G p l)) =
          fun c ↦ expI (p.1 c)) ∧
      (∀ p ∈ ball (0 : 𝔉) a ×ˢ ball (0 : 𝔎) ε, ∀ l ∉ Set.range (axialBondLink L N),
        (expI (G p l) : Matrix n n ℂ) =
          NormedSpace.exp (I • ((p.2 : 𝔈) l : Matrix n n ℂ)) *
            NormedSpace.exp (I • chartBackground n L N o (coarseLogC L N) (lieIncl n _ p.1) l)) ∧
      InjOn G (ball (0 : 𝔉) a ×ˢ ball (0 : 𝔎) ε) ∧
      MeasurableSet (G '' (ball (0 : 𝔉) a ×ˢ ball (0 : 𝔎) ε)) ∧ Measurable j ∧
      (∀ᵐ p ∂((Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ ν).prod
        (Measure.addHaar : Measure 𝔎)).restrict (ball (0 : 𝔉) a ×ˢ ball (0 : 𝔎) ε), j p ≠ 0) ∧
      (Measure.pi fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ ν).restrict
          (G '' (ball (0 : 𝔉) a ×ˢ ball (0 : 𝔎) ε)) =
        ((((Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ ν).prod
          (Measure.addHaar : Measure 𝔎)).restrict
            (ball (0 : 𝔉) a ×ˢ ball (0 : 𝔎) ε)).withDensity j).map G := by
  classical
  obtain ⟨Φ, δ, hδ, hΦ, h0src, hgoodδ⟩ := exists_localInverse_chartMap (n := n) (L := L)
    (N := N) ho ho' hr
  have hΦ0 : Φ 0 = 0 := by
    rw [hΦ]
    exact chartMap_zero ho ho'
      ⟨coarseLogC_zero, analyticAt_coarseLogC_zero, hasDerivAt_coarseLogC_smul_zero⟩
  have hΦs0 : Φ.symm 0 = 0 := by
    have := Φ.left_inv h0src
    rwa [hΦ0] at this
  obtain ⟨V, hV_def⟩ : ∃ V : Set 𝔈, V = Φ.target ∩ Φ.symm ⁻¹' ball 0 δ := ⟨_, rfl⟩
  have hVo : IsOpen V := hV_def ▸ Φ.isOpen_inter_preimage_symm isOpen_ball
  have h0V : (0 : 𝔈) ∈ V := by
    rw [hV_def]
    refine ⟨hΦ0 ▸ Φ.map_source h0src, ?_⟩
    rw [Set.mem_preimage, hΦs0]
    exact mem_ball_self hδ
  have hLV : chartSplit (ι := ι) n L N ⁻¹' V ∈ 𝓝 (0 : 𝔉 × 𝔎) := by
    refine (chartSplit (ι := ι) n L N).continuous.continuousAt.preimage_mem_nhds ?_
    rw [map_zero]
    exact hVo.mem_nhds h0V
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hLV
  obtain ⟨a, ha, haε, harY⟩ : ∃ a, 0 < a ∧ a ≤ ε ∧ a ≤ rY :=
    ⟨min ε rY, lt_min hε hrY, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨s, hs_def⟩ : ∃ s : Set (𝔉 × 𝔎), s = ball (0 : 𝔉) a ×ˢ ball (0 : 𝔎) ε := ⟨_, rfl⟩
  have hsV : ∀ p ∈ s, chartSplit (ι := ι) n L N p ∈ Φ.target ∧
      Φ.symm (chartSplit (ι := ι) n L N p) ∈ ball (0 : 𝔈) δ := fun p hp ↦ by
    rw [hs_def] at hp
    have h := hεV (by
      rw [show (0 : 𝔉 × 𝔎) = ((0 : 𝔉), (0 : 𝔎)) from rfl, ← ball_prod_same]
      exact ⟨ball_subset_ball haε hp.1, hp.2⟩)
    rw [Set.mem_preimage, hV_def] at h
    exact h
  have hsm : MeasurableSet s := by
    rw [hs_def]
    exact isOpen_ball.measurableSet.prod isOpen_ball.measurableSet
  obtain ⟨G, hG_def⟩ : ∃ G : 𝔉 × 𝔎 → 𝔈, G = fun p ↦ Φ.symm (chartSplit (ι := ι) n L N p) :=
    ⟨_, rfl⟩
  have hGp : ∀ p, G p = Φ.symm (chartSplit (ι := ι) n L N p) := fun p ↦ by rw [hG_def]
  obtain ⟨W, hW_def⟩ : ∃ W : Set (𝔉 × 𝔎), W = chartSplit (ι := ι) n L N ⁻¹' Φ.target :=
    ⟨_, rfl⟩
  have hWo : IsOpen W := hW_def ▸ Φ.open_target.preimage (chartSplit (ι := ι) n L N).continuous
  have hsW : s ⊆ W := fun p hp ↦ by rw [hW_def]; exact (hsV p hp).1
  have hGcont : ContinuousOn G W := by
    rw [hG_def, hW_def]
    exact Φ.continuousOn_symm.comp (chartSplit (ι := ι) n L N).continuous.continuousOn
      fun p hp ↦ hp
  obtain ⟨Gm, hGm, hGmG⟩ : ∃ Gm : 𝔉 × 𝔎 → 𝔈, Measurable Gm ∧ ∀ p ∈ s, Gm p = G p :=
    ⟨W.piecewise G 0, hGcont.measurable_piecewise continuousOn_const hWo.measurableSet,
      fun p hp ↦ Set.piecewise_eq_of_mem _ _ _ (hsW hp)⟩
  -- derivatives
  have hderiv : ∀ p ∈ s, ∃ g' : (𝔉 × 𝔎) →L[ℝ] 𝔈, HasFDerivAt G g' p ∧ Function.Injective g' := by
    intro p hp
    obtain ⟨-, hdX, hinjX, -, -, -, -, -⟩ := hgoodδ _ (hsV p hp).2
    set DX : 𝔈 ≃L[ℝ] 𝔈 := (LinearEquiv.ofInjectiveEndo
      (fderiv ℝ (chartMap n L N o (coarseLogC L N))
        (Φ.symm (chartSplit (ι := ι) n L N p))).toLinearMap hinjX).toContinuousLinearEquiv
    have hΦX : HasFDerivAt Φ (DX : 𝔈 →L[ℝ] 𝔈) (Φ.symm (chartSplit (ι := ι) n L N p)) := by
      rw [hΦ]
      exact hdX
    have hsymm := Φ.hasFDerivAt_symm (hsV p hp).1 hΦX
    refine ⟨(DX.symm : 𝔈 →L[ℝ] 𝔈).comp (chartSplit (ι := ι) n L N), ?_,
      DX.symm.injective.comp chartSplit_injective⟩
    rw [hG_def]
    exact hsymm.comp p ((chartSplit (ι := ι) n L N).hasFDerivAt (x := p))
  choose! g' hg'G hg'inj using hderiv
  have hg' : ∀ p ∈ s, HasFDerivWithinAt Gm (g' p) s p := fun p hp ↦
    (hg'G p hp).hasFDerivWithinAt.congr (fun q hq ↦ hGmG q hq) (hGmG p hp)
  have hinjGm : InjOn Gm s := by
    intro p hp q hq h
    rw [hGmG p hp, hGmG q hq, hGp, hGp] at h
    exact chartSplit_injective (Φ.symm.injOn (hsV p hp).1 (hsV q hq).1 h)
  -- the change of variables
  have hlamE : (Measure.pi fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ ν).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  have hlamF : (Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ ν).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  have hlamP : ((Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ ν).prod
      (Measure.addHaar : Measure 𝔎)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨j, hj, hj0, hcv⟩ := exists_restrict_image_eq_map_withDensity
    (Measure.pi fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ ν)
    ((Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ ν).prod (Measure.addHaar : Measure 𝔎))
    finrank_prod_freeFields hGm hsm hg' hinjGm hg'inj
  -- measurability of the image
  have hUm : Measurable (chartUnsplit (ι := ι) n L N) :=
    ((lieQ n L N).continuous.measurable).prodMk
      ((lieFreeProj n L N).continuous.measurable.subtype_mk)
  have hLs : MeasurableSet (chartSplit (ι := ι) n L N '' s) := by
    have h : chartSplit (ι := ι) n L N '' s = chartUnsplit (ι := ι) n L N ⁻¹' s := by
      rw [← coe_chartSplitEquiv, ContinuousLinearEquiv.image_eq_preimage_symm]
      rfl
    rw [h]
    exact hUm hsm
  have hGsEq : Gm '' s = Φ.source ∩ Φ ⁻¹' (chartSplit (ι := ι) n L N '' s) := by
    rw [Set.image_congr hGmG, hG_def, ← Set.image_image,
      Φ.symm_image_eq_source_inter_preimage (by rintro _ ⟨p, hp, rfl⟩; exact (hsV p hp).1)]
  have hGsm : MeasurableSet (Gm '' s) := hGsEq ▸ Φ.measurableSet_source_inter_preimage hLs
  -- the fibre relation
  have hfib : ∀ p ∈ s, Gm p ∈ ball (0 : 𝔈) r ∧
      torusSpecialUnitaryBlockAverageMap L N (fun l ↦ expI (Gm p l)) =
        fun c ↦ expI (p.1 c) := by
    intro p hp
    obtain ⟨-, -, -, hM, hX, -, -, -⟩ := hgoodδ _ (hsV p hp).2
    have hΨ : chartMap n L N o (coarseLogC L N) (Φ.symm (chartSplit (ι := ι) n L N p)) =
        chartSplit (ι := ι) n L N p := by
      rw [← hΦ]
      exact Φ.right_inv (hsV p hp).1
    have hb' : lieProj n _ (coarseLogC L N (lieIncl n _ (Φ.symm (chartSplit (ι := ι) n L N p)))) =
        p.1 := by
      rw [← lieQ_chartMap (G := coarseLogC L N), hΨ, lieQ_chartSplit]
    rw [hGmG p hp, hGp]
    refine ⟨hX, ?_⟩
    rw [hM, hb']
  -- the free links
  have hfree : ∀ p ∈ s, ∀ l ∉ Set.range (axialBondLink L N),
      (expI (Gm p l) : Matrix n n ℂ) =
        NormedSpace.exp (I • ((p.2 : 𝔈) l : Matrix n n ℂ)) *
          NormedSpace.exp (I • chartBackground n L N o (coarseLogC L N) (lieIncl n _ p.1) l) := by
    intro p hp l hl
    let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
    obtain ⟨-, -, -, -, -, hre, hrel, hexp⟩ := hgoodδ _ (hsV p hp).2
    set X := Φ.symm (chartSplit (ι := ι) n L N p) with hX_def
    have hΨ : chartMap n L N o (coarseLogC L N) X = chartSplit (ι := ι) n L N p := by
      rw [← hΦ]
      exact Φ.right_inv (hsV p hp).1
    have hb' : lieProj n _ (coarseLogC L N (lieIncl n _ X)) = p.1 := by
      rw [← lieQ_chartMap (G := coarseLogC L N), hΨ, lieQ_chartSplit]
    have hc : coarseLogC L N (lieIncl n _ X) = lieIncl n _ p.1 := by rw [← hre, hb']
    have hξ : (p.2 : 𝔈) l = lieProj n _ (chartRel n L N o (coarseLogC L N) (lieIncl n _ X)) l := by
      have h := congrFun hΨ l
      rw [chartMap_apply_of_not_mem X hl, chartSplit_apply, Pi.add_apply,
        lieH_apply_eq_zero _ hl, zero_add] at h
      exact h.symm
    have hξ' : ((p.2 : 𝔈) l : Matrix n n ℂ) =
        chartRel n L N o (coarseLogC L N) (lieIncl n _ X) l := by
      rw [hξ, ← lieIncl_apply, hrel]
    have hcancel : NormedSpace.exp
        (I • -chartBackground n L N o (coarseLogC L N) (lieIncl n _ p.1) l) *
        NormedSpace.exp (I • chartBackground n L N o (coarseLogC L N) (lieIncl n _ p.1) l) = 1 := by
      rw [smul_neg, ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
        neg_add_cancel, NormedSpace.exp_zero]
    rw [hGmG p hp, hGp, ← hX_def, coe_expI, hξ', hexp l, hc, mul_assoc, hcancel, mul_one]
  rw [hs_def] at hsm hj0 hcv hGsm hinjGm hfib hfree
  exact ⟨Gm, a, ε, j, ha, harY, hε, hGm, hfib, hfree, hinjGm, hGsm, hj, hj0, hcv⟩

open Matrix.specialUnitaryGroup in
/-- **The local fibre chart of the special unitary block average** (research note RS12
`notes_measure_bridge.md` Theorem 3.2 and (3.35), leaf J1): for Haar measures on `SU(n)` and on
`𝔰𝔲(n)`, there are a coarse region `A` of positive Haar measure, a fine region `Ω`, a ball `S` of
free fields `ker Q` of positive measure and a chart `Θ` with Jacobian `J` such that the fine Haar
measure on `Ω` is `Θ_*((ν|_A ⊗ λ|_S).withDensity J)`, `M ∘ Θ = fst` on `A`, and `J ≠ 0` a.e.:
`IsLocalFibreChart`. -/
theorem exists_isLocalFibreChart_blockAverage (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (μ : Measure (Matrix.specialUnitaryGroup n ℂ)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] (ν : Measure (Matrix.tracelessSelfAdjoint n)) [ν.IsAddHaarMeasure] :
    ∃ (A : Set 𝔜) (Ω : Set 𝔛) (S : Set 𝔎) (Θ : 𝔜 × 𝔎 → 𝔛) (J : 𝔜 × 𝔎 → ℝ≥0∞)
      (lg : 𝔜 → 𝔉),
      Measure.IsLocalFibreChart (torusSpecialUnitaryBlockAverageMap L N)
        (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) A Ω Θ
        ((Measure.addHaar : Measure 𝔎).restrict S) J ∧
      0 < (Measure.pi fun _ ↦ μ) A ∧ 0 < (Measure.addHaar : Measure 𝔎) S ∧
      ∀ y ∈ A, ∀ ξ ∈ S, ∀ l ∉ Set.range (axialBondLink L N),
        (Θ (y, ξ) l : Matrix n n ℂ) = NormedSpace.exp (I • ((ξ : 𝔈) l : Matrix n n ℂ)) *
          NormedSpace.exp
            (I • chartBackground n L N o (coarseLogC L N) (lieIncl n _ (lg y)) l) := by
  classical
  -- exponential coordinates on the fine and coarse fields
  obtain ⟨rX, ⟨ρX, lgX, hρX, hρX0, hlgX, hlgXe, hexXTm, hμX⟩, hrX⟩ :=
    ((eventually_exists_pi_density (ι := LatticeLink (ι → ZMod (L * N)) ι) μ ν).and
      self_mem_nhdsWithin).exists
  obtain ⟨rY, ⟨ρY, lgY, hρY, hρY0, hlgY, hlgYe, hexYTm, hμY⟩, hrY⟩ :=
    ((eventually_exists_pi_density (ι := LatticeLink (ι → ZMod N) ι) μ ν).and
      self_mem_nhdsWithin).exists
  -- the inverse chart
  obtain ⟨G, a, ε, j, ha, harY, hε, hG, hfib, hfree, -, hGsm, hj, hj0, hcv⟩ :=
    exists_chartInverse (n := n) (L := L) (N := N) ho ho' ν hrX hrY
  obtain ⟨s, hs_def⟩ : ∃ s : Set (𝔉 × 𝔎), s = ball (0 : 𝔉) a ×ˢ ball (0 : 𝔎) ε := ⟨_, rfl⟩
  rw [← hs_def] at hfib hGsm hj0 hcv
  -- fine exponential coordinates composed with the inverse chart
  obtain ⟨exX, hexX_def⟩ : ∃ f : 𝔈 → 𝔛, f = fun x l ↦ expI (x l) := ⟨_, rfl⟩
  have hexX : Measurable exX := by
    rw [hexX_def]
    exact Measurable.of_eval fun l ↦ continuous_expI.measurable.comp (measurable_pi_apply l)
  obtain ⟨TX, hTX_def⟩ : ∃ T : Set 𝔈, T = Set.pi univ fun _ ↦
    ball (0 : Matrix.tracelessSelfAdjoint n) rX := ⟨_, rfl⟩
  rw [← hexX_def, ← hTX_def] at hμX hexXTm
  rw [← hTX_def] at hρX0
  have hlgXe' : ∀ x ∈ TX, lgX (exX x) = x := fun x hx ↦ by
    rw [hexX_def]; exact hlgXe x (hTX_def ▸ hx)
  have hexXT : InjOn exX TX := fun x hx y hy h ↦ by
    rw [← hlgXe' x hx, ← hlgXe' y hy, h]
  have hballX : ball (0 : 𝔈) rX = TX := by
    ext x
    rw [hTX_def, mem_ball_zero_iff, pi_norm_lt_iff hrX]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, mem_ball_zero_iff]
  have hGs : G '' s ⊆ TX := by
    rintro _ ⟨p, hp, rfl⟩
    rw [← hballX]
    exact (hfib p hp).1
  have hmeasΓ : MeasurableSet (exX '' (G '' s)) :=
    MeasurableSet.image_of_leftInvOn hexXTm hlgX hGsm hGs hlgXe'
  have hμΓ := restrict_image_comp_eq_map_withDensity hexX hexXT hρX hμX hG hGs hmeasΓ hj hcv
  -- coarse exponential coordinates
  obtain ⟨exY, hexY_def⟩ : ∃ f : 𝔉 → 𝔜, f = fun x l ↦ expI (x l) := ⟨_, rfl⟩
  have hexY : Measurable exY := by
    rw [hexY_def]
    exact Measurable.of_eval fun l ↦ continuous_expI.measurable.comp (measurable_pi_apply l)
  obtain ⟨TY, hTY_def⟩ : ∃ T : Set 𝔉, T = Set.pi univ fun _ ↦
    ball (0 : Matrix.tracelessSelfAdjoint n) rY := ⟨_, rfl⟩
  rw [← hexY_def, ← hTY_def] at hμY hexYTm
  rw [← hTY_def] at hρY0
  have hlgYe' : ∀ x ∈ TY, lgY (exY x) = x := fun x hx ↦ by
    rw [hexY_def]; exact hlgYe x (hTY_def ▸ hx)
  have hexYT : InjOn exY TY := fun x hx y hy h ↦ by
    rw [← hlgYe' x hx, ← hlgYe' y hy, h]
  have hballY : ball (0 : 𝔉) rY = TY := by
    ext x
    rw [hTY_def, mem_ball_zero_iff, pi_norm_lt_iff hrY]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, mem_ball_zero_iff]
  have hA'T : ball (0 : 𝔉) a ⊆ TY := by
    rw [← hballY]
    exact ball_subset_ball harY
  have hmeasA : MeasurableSet (exY '' ball (0 : 𝔉) a) :=
    MeasurableSet.image_of_leftInvOn hexYTm hlgY isOpen_ball.measurableSet hA'T hlgYe'
  have hνA : (Measure.pi fun _ ↦ μ).restrict (exY '' ball (0 : 𝔉) a) =
      (((Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ ν).restrict (ball (0 : 𝔉) a)).withDensity
        ρY).map exY := by
    have h := restrict_image_comp_eq_map_withDensity
      (lamP := Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ ν) hexY hexYT hρY hμY
      measurable_id (s := ball (0 : 𝔉) a) (by simpa using hA'T) (by simpa using hmeasA)
      measurable_const (j := 1) (by simp)
    simpa using h
  have hρY0' : ∀ᵐ b ∂(Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ ν).restrict
      (ball (0 : 𝔉) a), ρY b ≠ 0 :=
    (ae_restrict_of_ae_restrict_of_subset hA'T hρY0).mono fun b hb ↦ hb.1
  have hρYtop' : ∀ᵐ b ∂(Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ ν).restrict
      (ball (0 : 𝔉) a), ρY b ≠ ∞ :=
    (ae_restrict_of_ae_restrict_of_subset hA'T hρY0).mono fun b hb ↦ hb.2
  -- the Jacobian is a.e. nonzero
  have hρXG : ∀ᵐ p ∂((Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ ν).prod
      (Measure.addHaar : Measure 𝔎)).restrict s, ρX (G p) ≠ 0 := by
    have h1 : ∀ᵐ x ∂(Measure.pi fun _ : LatticeLink (ι → ZMod (L * N)) ι ↦ ν).restrict
        (G '' s), ρX x ≠ 0 :=
      (ae_restrict_of_ae_restrict_of_subset hGs hρX0).mono fun x hx ↦ hx.1
    rw [hcv] at h1
    have h2 := (ae_map_iff hG.aemeasurable (hρX (measurableSet_singleton 0).compl)).1 h1
    exact (withDensity_absolutelyContinuous' hj.aemeasurable hj0).ae_le h2
  have hjΓ0 : ∀ᵐ p ∂((Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ ν).prod
      (Measure.addHaar : Measure 𝔎)).restrict s, j p * ρX (G p) ≠ 0 := by
    filter_upwards [hj0, hρXG] with p h1 h2
    exact (ENNReal.mul_pos h1 h2).ne'
  -- the fibre relation
  have hfibY : ∀ b ∈ ball (0 : 𝔉) a, ∀ ξ ∈ ball (0 : 𝔎) ε,
      torusSpecialUnitaryBlockAverageMap L N ((exX ∘ G) (b, ξ)) = exY b := by
    intro b hb ξ hξ
    have h := (hfib (b, ξ) (hs_def ▸ ⟨hb, hξ⟩)).2
    rw [Function.comp_apply, hexX_def, hexY_def]
    exact h
  rw [hs_def] at hμΓ hjΓ0
  have hσF : SigmaFinite (Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ ν) :=
    Measure.pi.sigmaFinite _
  refine ⟨exY '' ball (0 : 𝔉) a, (exX ∘ G) '' (ball (0 : 𝔉) a ×ˢ ball (0 : 𝔎) ε),
    ball (0 : 𝔎) ε, _, _, lgY,
    isLocalFibreChart_of_density (hexX.comp hG) (hj.mul (hρX.comp hG))
      isOpen_ball.measurableSet isOpen_ball.measurableSet (mem_ball_self hε)
      (by rw [Set.image_comp]; exact hμΓ) hjΓ0 hexY hlgY (fun b hb ↦ hlgYe' b (hA'T hb)) hρY
      hνA hρY0' hρYtop' hfibY, ?_, Metric.measure_ball_pos _ _ hε, ?_⟩
  swap
  · rintro _ ⟨b, hb, rfl⟩ ξ hξ l hl
    simp only [Function.comp_apply, hξ, ↓reduceIte, hlgYe' b (hA'T hb), hexX_def]
    exact hfree (b, ξ) ⟨hb, hξ⟩ l hl
  refine pos_iff_ne_zero.2 fun h0 ↦ ?_
  have h1 : (Measure.pi fun _ ↦ μ).restrict (exY '' ball (0 : 𝔉) a) = 0 :=
    Measure.restrict_eq_zero.2 h0
  rw [hνA, Measure.map_eq_zero_iff hexY.aemeasurable,
    withDensity_eq_zero_iff hρY.aemeasurable] at h1
  have h2 : ∀ᵐ b ∂(Measure.pi fun _ : LatticeLink (ι → ZMod N) ι ↦ ν).restrict
      (ball (0 : 𝔉) a), False := by
    filter_upwards [h1, hρY0'] with b hb hb' using hb' hb
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h2
  exact (Metric.measure_ball_pos _ _ ha).ne' h2

end FibreChart

end LatticeGauge
