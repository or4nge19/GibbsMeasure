/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerFluctuation
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift
public import GibbsMeasure.Mathlib.Topology.Algebra.Star.SelfAdjoint
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticTorus

/-!
# The constant curvature background along the tower

A field with values in the one-parameter subgroup `exp (i ℝ t₀)` of the unitaries of a
C⋆-algebra (`lineField t₀ B`, `B` a real field) is abelian: its transports are the exponentials of
the path sums of `B` (`pathHolonomy_lineField`), and when its loops are within `π` of `1` its
double-contour block average is the exponential of the abelian block average of `B`
(`blockAverage_lineField`).

The **constant curvature fields with twist** are `B_{θ,c}(x, μ) = θ(x, e_μ) + c_μ` on `ℤ^ι`
(`linearCurvatureField`) for a biadditive `θ` and a constant `c`, of curvature
`θ(e_μ, e_ν) - θ(e_ν, e_μ)` on every plaquette (`pathSum_square_linearCurvatureField`), and their
restrictions to the torus `(ℤ/M)^ι` read on the lifts of the sites (`torusCurvatureField`). The
torus field is the push-forward of the field on `ℤ^ι` when the flux is quantized along `t₀`
(`IsTorusQuantizedAlong`: `exp (i θ(M v, w) t₀) = 1`; for `A = ℂ`, `t₀ = 1` this follows from
`MagneticKernel.IsTorusQuantized`, `IsTorusQuantized.isTorusQuantizedAlong_one`).

## Main results

* `blockAverage_linearCurvatureField`: the abelian block average of `B_{θ,c}` from `y` is
  `θ(y, L e_μ)` plus its value from `0`: the loops close, so only the straight path sees `y`.
* `torusBlockAverageMap_lineField_torusCurvatureField`: **the constant curvature fields with twist
  are closed under the block average**: on the torus `(ℤ/LN)^ι`, with the flux quantized along
  `t₀` and the loops of the average within `π`, the averaged field of `exp (i B_{θ,c} t₀)` is
  `exp (i B_{L²θ, c'} t₀)` on `(ℤ/N)^ι`, `c' = blockTwist L θ c`.
* `levelFieldN_lineField_torusCurvatureField`: **along the tower**, the averaged field of level
  `i` of the constant curvature field of the finest torus is the constant curvature field
  `exp (i B_{L^{2(K-i)} θ, c^{(i)}} t₀)` (`towerTwist`), exactly.

* `curvatureBackground L N K t₀ θ c s`: the background `exp (i B_{sθ, sc} t₀)` of the finest
  torus; `analyticAt_towerAverageDeriv_curvatureBackground`,
  `analyticAt_contourSliceDeriv_curvatureBackground`: **the linearised averages `Q_i(U_s)` and
  contour gauges `σ_m(U_s)` are analytic in `s`** on every field; `towerAverageJet`,
  `contourSliceJet`: **the averaging data of degree `j`**, their Taylor coefficients at `s = 0`
  (degree `0`: the flat field, `towerAverageJet_zero`, `contourSliceJet_zero`);
  `exists_hasSum_towerAverageJet`, `exists_hasSum_contourSliceJet`: `Q_i(U_s) = ∑_j s^j Q_i^{(j)}`
  for small `s`.

The twist `c^{(i)}` is a constant connection: it is a gradient on `ℤ^ι` but on the torus it carries
the holonomies `exp (i M c_μ t₀)` around the cycles, so it is part of the background. The family
`curvatureBackground` is defined for every `s`; at the fluxes `s` quantized along `t₀` it is the
constant curvature background, and its Taylor coefficients at `0` are determined by its values at
any set of quantized fluxes accumulating at `0`, since it is analytic.

Searched: Mathlib at the pin (`Commute.expUnitary_add`, `argSelfAdjoint_expUnitary`,
`HasFPowerSeriesOnBall.hasSum_iteratedFDeriv`, `iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod`);
carrier: `blockAverage_eq_expUnitary_sum`, `loopIndex`, `loopWeight` (`AbsoluteContinuity`),
`Abelian.blockAverage`, `Abelian.pathSum_eq_toAdd_pathHolonomy`, `Abelian.pathSum_gradient`
(`Abelian/BlockAverage`), `map_pathHolonomy` (`Path`), `pathEnd_blockLoopWord`
(`BlockAverage`), `curvatureField` (`ConstantCurvature`, the symmetric gauge on `ℤ^ι`, with
`diagPhase`), `MagneticKernel.IsTorusQuantized` (`MagneticTorus`).
-/

@[expose] public section

open Complex Filter Topology Finset

namespace LatticeGauge

/-! ### Fields along a one-parameter subgroup -/

section Line

variable {A : Type*} [CStarAlgebra A]

/-- The one-parameter subgroup `t ↦ exp (i t t₀)` as a homomorphism from `Multiplicative ℝ`. -/
noncomputable def expLine (t₀ : selfAdjoint A) : Multiplicative ℝ →* unitary A where
  toFun t := selfAdjoint.expUnitary (Multiplicative.toAdd t • t₀)
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, add_smul]
    refine Commute.expUnitary_add ?_
    simp only [selfAdjoint.val_smul]
    exact ((Commute.refl (t₀ : A)).smul_left _).smul_right _

theorem expLine_ofAdd (t₀ : selfAdjoint A) (t : ℝ) :
    expLine t₀ (Multiplicative.ofAdd t) = selfAdjoint.expUnitary (t • t₀) :=
  rfl

theorem expUnitary_smul_add (t₀ : selfAdjoint A) (a b : ℝ) :
    selfAdjoint.expUnitary ((a + b) • t₀) =
      selfAdjoint.expUnitary (a • t₀) * selfAdjoint.expUnitary (b • t₀) := by
  rw [← expLine_ofAdd, ofAdd_add, map_mul, expLine_ofAdd, expLine_ofAdd]

variable {X ι : Type*}

/-- **The field along a generator** `l ↦ exp (i B(l) t₀)` of a real field `B`. -/
noncomputable def lineField (t₀ : selfAdjoint A) (B : LatticeLink X ι → ℝ) :
    LatticeLink X ι → unitary A :=
  fun l ↦ selfAdjoint.expUnitary (B l • t₀)

/-- **The transports of a field along a generator** are the exponentials of the path sums. -/
theorem pathHolonomy_lineField [AddGroup X] (e : ι → X) (t₀ : selfAdjoint A)
    (B : LatticeLink X ι → ℝ) (x : X) (w : List (ι × Bool)) :
    pathHolonomy e (lineField t₀ B) x w =
      selfAdjoint.expUnitary (Abelian.pathSum e B x w • t₀) := by
  rw [Abelian.pathSum_eq_toAdd_pathHolonomy, ← expLine_ofAdd, ofAdd_toAdd, map_pathHolonomy]
  rfl

variable [Fintype ι] [DecidableEq ι]

/-- The loop weights of the double-contour average reproduce the abelian block average. -/
theorem sum_loopWeight_mul_pathSum [AddCommGroup X] (e : ι → X) (L : ℕ)
    (B : LatticeLink X ι → ℝ) (y : X) (μ : ι) :
    ∑ t ∈ loopIndex L, loopWeight L t * Abelian.pathSum e B y (blockLoopWord L μ t.2.1 t.2.2) +
        Abelian.pathSum e B y (List.replicate L (μ, true)) =
      Abelian.blockAverage e L B y μ := by
  rw [Abelian.blockAverage, loopIndex, Finset.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γ' _ ↦ ?_
  simp only [loopWeight]
  ring

/-- **The block average of a field along a generator** whose loops are within `π` of `1` is the
exponential of the abelian block average. -/
theorem blockAverage_lineField [AddCommGroup X] (e : ι → X) (L : ℕ) (t₀ : selfAdjoint A)
    (B : LatticeLink X ι → ℝ) (y : X) (μ : ι)
    (hsmall : ∀ t ∈ loopIndex L,
      ‖Abelian.pathSum e B y (blockLoopWord L μ t.2.1 t.2.2) • t₀‖ < Real.pi) :
    blockAverage e L (lineField t₀ B) y μ =
      selfAdjoint.expUnitary (Abelian.blockAverage e L B y μ • t₀) := by
  rw [blockAverage_eq_expUnitary_sum, pathHolonomy_lineField,
    Finset.sum_congr rfl fun t ht ↦ by
      rw [pathHolonomy_lineField, argSelfAdjoint_expUnitary (hsmall t ht), smul_smul],
    ← Finset.sum_smul, ← expUnitary_smul_add, sum_loopWeight_mul_pathSum]

omit [Fintype ι] [DecidableEq ι] in
/-- **Transport along a morphism of lattices**: for an additive map `π` sending the steps to the
steps, the transport of the pulled-back field is the transport of the field from the image. -/
theorem pathHolonomy_comp_map {X' G : Type*} [AddGroup X] [AddGroup X'] [Group G] {e : ι → X}
    {e' : ι → X'} (π : X →+ X') (hπ : ∀ μ, π (e μ) = e' μ) (U : LatticeLink X' ι → G) (x : X)
    (w : List (ι × Bool)) :
    pathHolonomy e (fun l ↦ U ⟨π l.site, l.dir⟩) x w = pathHolonomy e' U (π x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [pathHolonomy_cons, pathHolonomy_cons, ih]
    obtain ⟨μ, _ | _⟩ := s
    · simp [stepTransport, stepTarget, map_sub, hπ]
    · simp [stepTransport, stepTarget, map_add, hπ]

/-- **The block average along a morphism of lattices.** -/
theorem blockAverage_comp_map {X' : Type*} [AddGroup X] [AddGroup X'] {e : ι → X}
    {e' : ι → X'} (π : X →+ X') (hπ : ∀ μ, π (e μ) = e' μ) (L : ℕ)
    (U : LatticeLink X' ι → unitary A) (y : X) (μ : ι) :
    blockAverage e L (fun l ↦ U ⟨π l.site, l.dir⟩) y μ = blockAverage e' L U (π y) μ := by
  simp only [blockAverage_eq_expUnitary_sum, pathHolonomy_comp_map π hπ]

end Line

/-! ### Constant curvature fields with twist -/

section Curvature

variable {ι : Type*} [DecidableEq ι]

/-- **The constant curvature field with twist on `ℤ^ι`**: `B_{θ,c}(x, μ) = θ(x, e_μ) + c_μ`. -/
noncomputable def linearCurvatureField (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) :
    LatticeLink (ι → ℤ) ι → ℝ :=
  fun l ↦ θ l.site (Pi.single l.dir 1) + c l.dir

/-- **The constant curvature field with twist on the torus** `(ℤ/M)^ι`: `θ(x̃, e_μ) + c_μ`, `x̃` the
lift of the site to `[0, M)^ι` (`ZMod.torusLift`). -/
noncomputable def torusCurvatureField (M : ℕ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) :
    LatticeLink (ι → ZMod M) ι → ℝ :=
  fun l ↦ θ (ZMod.torusLift l.site) (Pi.single l.dir 1) + c l.dir

/-- **`B_{θ,c}` has constant curvature**: its sum around the square `x → x + e_μ → x + e_μ + e_ν →
x + e_ν → x` is `θ(e_μ, e_ν) - θ(e_ν, e_μ)`, independent of `x` and `c`. -/
theorem pathSum_square_linearCurvatureField (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ)
    (x : ι → ℤ) (μ ν : ι) :
    Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) x
        [(μ, true), (ν, true), (μ, false), (ν, false)] =
      θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1) := by
  simp only [Abelian.pathSum_cons, Abelian.pathSum_nil, stepTarget, ↓reduceIte,
    Bool.false_eq_true, linearCurvatureField, map_add, map_sub, AddMonoidHom.add_apply,
    AddMonoidHom.sub_apply]
  ring

/-- **The path sums of `B_{θ,c}` translate**: from `x + v` they gain `θ(v, d)`, `d` the
displacement of the path. -/
theorem pathSum_linearCurvatureField_add (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ)
    (x v : ι → ℤ) (w : List (ι × Bool)) :
    Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) (x + v) w =
      Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) x w +
        θ v (pathEnd (Pi.single · 1) 0 w) := by
  rw [pathEnd_eq_add_sum, zero_add]
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [Abelian.pathSum_cons, Abelian.pathSum_cons, List.map_cons, List.sum_cons, map_add]
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTarget, Bool.false_eq_true, ↓reduceIte]
      have e₁ : x + v - Pi.single μ 1 = x - Pi.single μ 1 + v := by abel
      rw [e₁, ih]
      simp only [linearCurvatureField, map_add, AddMonoidHom.add_apply, map_neg]
      ring
    · simp only [stepTarget, ↓reduceIte]
      have e₁ : x + v + Pi.single μ 1 = x + Pi.single μ 1 + v := by abel
      rw [e₁, ih]
      simp only [linearCurvatureField, map_add, AddMonoidHom.add_apply]
      ring

/-- **The path sums of the twist along a closed path vanish**: the constant field `c` is the
gradient of `x ↦ ∑ c_μ x_μ`. -/
theorem pathSum_linearCurvatureField_eq_of_pathEnd_eq (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (c : ι → ℝ) [Finite ι] {x : ι → ℤ} {w : List (ι × Bool)}
    (hw : pathEnd (Pi.single · 1) x w = x) :
    Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) x w =
      Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ 0) x w := by
  have := Fintype.ofFinite ι
  have hsplit : linearCurvatureField θ c = linearCurvatureField θ 0 +
      Abelian.gradient (Pi.single · 1) (fun x : ι → ℤ ↦ ∑ μ, c μ * (x μ : ℝ)) := by
    funext l
    simp only [linearCurvatureField, Pi.add_apply, Pi.zero_apply, add_zero,
      Abelian.gradient_apply, LatticeLink.target, Pi.add_apply]
    rw [← Finset.sum_sub_distrib]
    simp only [Int.cast_add, mul_add, add_sub_cancel_left, Pi.single_apply, Int.cast_ite,
      Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hsplit, Abelian.pathSum_add, Abelian.pathSum_gradient, hw, sub_self, add_zero]

end Curvature

/-! ### Quantization along a generator and the torus field -/

section Torus

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [DecidableEq ι]

/-- **Flux quantization along the generator `t₀`** on the torus `(ℤ/M)^ι`:
`exp (i θ(M v, w) t₀) = 1` for all `v, w`. -/
def IsTorusQuantizedAlong (M : ℕ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (t₀ : selfAdjoint A) : Prop :=
  ∀ v w : ι → ℤ, selfAdjoint.expUnitary (θ ((M : ℤ) • v) w • t₀) = 1

omit [DecidableEq ι] in
/-- **Quantization of the coarse flux**: if `θ` is quantized on `(ℤ/LM)^ι`, then `L² θ` is
quantized on `(ℤ/M)^ι`. -/
theorem IsTorusQuantizedAlong.sq_smul {L M : ℕ} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}
    {t₀ : selfAdjoint A} (h : IsTorusQuantizedAlong (L * M) θ t₀) :
    IsTorusQuantizedAlong M ((L ^ 2 : ℝ) • θ) t₀ := by
  intro v w
  have e₂ : (((L * M : ℕ) : ℤ) • v) = (L : ℤ) • ((M : ℤ) • v) := by
    rw [smul_smul, Nat.cast_mul]
  have e₁ : ((L ^ 2 : ℝ) • θ) ((M : ℤ) • v) w = θ (((L * M : ℕ) : ℤ) • v) ((L : ℤ) • w) := by
    rw [e₂, map_zsmul θ (L : ℤ) ((M : ℤ) • v), AddMonoidHom.zsmul_apply,
      map_zsmul (θ ((M : ℤ) • v)) (L : ℤ) w, AddMonoidHom.smul_apply, AddMonoidHom.smul_apply]
    generalize θ ((M : ℤ) • v) w = x
    rw [smul_eq_mul, smul_smul, zsmul_eq_mul]
    push_cast
    ring
  rw [e₁]
  exact h v _

omit [DecidableEq ι] in
/-- For `A = ℂ` and `t₀ = 1`, the torus quantization of the phase `e^{iθ}` of `MagneticTorus`
gives quantization along `1`. -/
theorem _root_.MagneticKernel.IsTorusQuantized.isTorusQuantizedAlong_one {M : ℕ}
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} (h : MagneticKernel.IsTorusQuantized M θ) :
    IsTorusQuantizedAlong M θ (1 : selfAdjoint ℂ) := by
  intro v w
  have h₁ := (h w v).2
  apply Subtype.ext
  rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, selfAdjoint.val_one, ←
    Complex.exp_eq_exp_ℂ]
  simp only [MagneticKernel.phase] at h₁
  simpa [mul_comm] using h₁

/-- The projection `ℤ^ι → (ℤ/M)^ι`. -/
def torusCast (M : ℕ) : (ι → ℤ) →+ (ι → ZMod M) :=
  AddMonoidHom.pi fun μ ↦ (Int.castAddHom (ZMod M)).comp (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ)

omit [DecidableEq ι] in
theorem torusCast_apply (M : ℕ) (v : ι → ℤ) (μ : ι) : torusCast M v μ = (v μ : ZMod M) :=
  rfl

theorem torusCast_single (M : ℕ) (μ : ι) :
    torusCast M (Pi.single μ 1) = Pi.single μ (1 : ZMod M) := by
  funext ν
  by_cases h : ν = μ <;> simp [h, torusCast_apply]

/-- **The torus field is the push-forward of the field on `ℤ^ι`** under quantization. -/
theorem lineField_torusCurvatureField_torusCast {M : ℕ} [NeZero M]
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A} (hq : IsTorusQuantizedAlong M θ t₀)
    (c : ι → ℝ) (l : LatticeLink (ι → ℤ) ι) :
    lineField t₀ (torusCurvatureField M θ c) ⟨torusCast M l.site, l.dir⟩ =
      lineField t₀ (linearCurvatureField θ c) l := by
  have hv := ZMod.eq_torusLift_add_mul (m := fun _ : ι ↦ M) l.site
  set q : ι → ℤ := fun i ↦ l.site i / M with hq'
  have hlift : ZMod.torusLift (torusCast M l.site) = l.site - (M : ℤ) • q := by
    funext i
    have h := congrFun hv i
    simp only [Pi.add_apply] at h
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change _ = l.site i - (M : ℤ) * (l.site i / M)
    change ZMod.torusLift (fun i ↦ ((l.site i : ℤ) : ZMod M)) i = _
    linarith
  have hz : selfAdjoint.expUnitary ((-θ ((M : ℤ) • q) (Pi.single l.dir 1)) • t₀) = 1 := by
    have h := hq (-q) (Pi.single l.dir 1)
    rwa [smul_neg, map_neg, AddMonoidHom.neg_apply] at h
  simp only [lineField, torusCurvatureField, linearCurvatureField, hlift, map_sub,
    AddMonoidHom.sub_apply]
  rw [show θ l.site (Pi.single l.dir 1) - θ ((M : ℤ) • q) (Pi.single l.dir 1) + c l.dir =
      (θ l.site (Pi.single l.dir 1) + c l.dir) + (-θ ((M : ℤ) • q) (Pi.single l.dir 1)) by ring,
    expUnitary_smul_add, hz, mul_one]

end Torus

/-! ### The block average of the constant curvature fields -/

section Average

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The abelian block average of `B_{θ,c}`**: from `y` it is `θ(y, L e_μ)` plus its value from
`0`. -/
theorem blockAverage_linearCurvatureField (L : ℕ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ)
    (y : ι → ℤ) (μ : ι) :
    Abelian.blockAverage (Pi.single · 1) L (linearCurvatureField θ c) y μ =
      θ y (L • Pi.single μ 1) +
        Abelian.blockAverage (Pi.single · 1) L (linearCurvatureField θ c) 0 μ := by
  have hloop (n : ι → ℤ) (Γ Γ' : List (ι × Bool)) (hΓ : Γ ∈ contourFamily n)
      (hΓ' : Γ' ∈ contourFamily n) :
      Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) y (blockLoopWord L μ Γ Γ') =
        Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) 0 (blockLoopWord L μ Γ Γ') := by
    have h := pathSum_linearCurvatureField_add θ c 0 y (blockLoopWord L μ Γ Γ')
    rw [zero_add, pathEnd_blockLoopWord hΓ hΓ', map_zero, add_zero] at h
    exact h
  have hstraight := pathSum_linearCurvatureField_add θ c 0 y (List.replicate L (μ, true))
  rw [zero_add, pathEnd_replicate, zero_add] at hstraight
  rw [Abelian.blockAverage, Abelian.blockAverage, hstraight]
  have hsum : ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
        ∑ Γ' ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
          Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) y (blockLoopWord L μ Γ Γ') =
      ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
        ∑ Γ' ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
          Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) 0
            (blockLoopWord L μ Γ Γ') :=
    Finset.sum_congr rfl fun n _ ↦ congrArg _ <| Finset.sum_congr rfl fun Γ hΓ ↦ congrArg _ <|
      Finset.sum_congr rfl fun Γ' hΓ' ↦ by rw [hloop n Γ Γ' hΓ hΓ']
  rw [hsum]
  ring

variable (L : ℕ) in
/-- **The twist of the averaged field**: `c'_μ = θ(h, L e_μ) + (M B_{θ,c})(0, μ)`, `h` the offset
`⌊L/2⌋` of the block centres. -/
noncomputable def blockTwist (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (μ : ι) : ℝ :=
  θ (fun _ ↦ ((L / 2 : ℕ) : ℤ)) (L • Pi.single μ 1) +
    Abelian.blockAverage (Pi.single · 1) L (linearCurvatureField θ c) 0 μ

variable (L) in
/-- The path sum of the curvature `θ` around the loop `t` of the double-contour average. -/
noncomputable def loopFlux (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (μ : ι)
    (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) : ℝ :=
  Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ 0) 0 (blockLoopWord L μ t.2.1 t.2.2)

omit [Fintype ι] in
theorem loopFlux_smul (L : ℕ) (r : ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (μ : ι)
    (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) :
    loopFlux L (r • θ) μ t = r * loopFlux L θ μ t := by
  have h : linearCurvatureField (r • θ) 0 = r • linearCurvatureField θ (0 : ι → ℝ) := by
    funext l
    simp [linearCurvatureField]
  rw [loopFlux, loopFlux, h, Abelian.pathSum_smul]

/-- **The constant curvature fields with twist are closed under the block average**: with the flux
quantized along `t₀` on `(ℤ/LN)^ι` and the loops of the average within `π`, the averaged field of
`exp (i B_{θ,c} t₀)` is `exp (i B_{L²θ, c'} t₀)` on `(ℤ/N)^ι`, `c' = blockTwist L θ c`. -/
theorem torusBlockAverageMap_lineField_torusCurvatureField {L N : ℕ} [NeZero L] [NeZero N]
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A}
    (hq : IsTorusQuantizedAlong (L * N) θ t₀)
    (hsmall : ∀ μ, ∀ t ∈ loopIndex L, ‖loopFlux L θ μ t • t₀‖ < Real.pi) (c : ι → ℝ) :
    torusBlockAverageMap L N (lineField t₀ (torusCurvatureField (L * N) θ c)) =
      lineField t₀ (torusCurvatureField N ((L ^ 2 : ℝ) • θ) (blockTwist L θ c)) := by
  funext l
  obtain ⟨z, μ⟩ := l
  set y : ι → ℤ := (L : ℤ) • ZMod.torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ) with hy
  have hcentre : torusCast (L * N) y = torusBlockCenter L N z := by
    funext ν
    have hyν : y ν = ((L * (z ν).val + L / 2 : ℕ) : ℤ) := by
      rw [hy]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ZMod.torusLift_apply, Nat.cast_add,
        Nat.cast_mul]
    rw [torusCast_apply, hyν, Int.cast_natCast]
    rfl
  have hpull : (fun l : LatticeLink (ι → ℤ) ι ↦
      lineField t₀ (torusCurvatureField (L * N) θ c) ⟨torusCast (L * N) l.site, l.dir⟩) =
        lineField t₀ (linearCurvatureField θ c) :=
    funext fun l ↦ lineField_torusCurvatureField_torusCast hq c l
  have h := blockAverage_comp_map (torusCast (L * N)) (torusCast_single (L * N)) L
    (lineField t₀ (torusCurvatureField (L * N) θ c)) y μ
  rw [hpull, hcentre] at h
  have hval : Abelian.blockAverage (Pi.single · 1) L (linearCurvatureField θ c) y μ =
      ((L ^ 2 : ℝ) • θ) (ZMod.torusLift z) (Pi.single μ 1) + blockTwist L θ c μ := by
    rw [blockAverage_linearCurvatureField, blockTwist, hy, map_add θ, AddMonoidHom.add_apply,
      map_zsmul θ (L : ℤ) (ZMod.torusLift z), AddMonoidHom.zsmul_apply,
      map_nsmul (θ (ZMod.torusLift z)) L (Pi.single μ 1), AddMonoidHom.smul_apply,
      AddMonoidHom.smul_apply]
    generalize θ (ZMod.torusLift z) (Pi.single μ 1) = x
    simp only [smul_eq_mul, zsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  change blockAverage (Pi.single · 1) L _ (torusBlockCenter L N z) μ = _
  rw [← h, blockAverage_lineField _ L t₀ _ y μ fun t ht ↦ ?_, hval]
  · rfl
  · obtain ⟨n, Γ, Γ'⟩ := t
    have hm := Finset.mem_sigma.1 ht
    have hp := Finset.mem_product.1 hm.2
    have hclose := pathEnd_blockLoopWord (e := (Pi.single · (1 : ℤ))) (L := L) (μ := μ) hp.1
      hp.2 y
    rw [pathSum_linearCurvatureField_eq_of_pathEnd_eq θ c hclose]
    have h0 := pathSum_linearCurvatureField_add θ 0 0 y (blockLoopWord L μ Γ Γ')
    rw [zero_add, pathEnd_blockLoopWord hp.1 hp.2, map_zero, add_zero] at h0
    rw [h0]
    exact hsmall μ _ ht

end Average

/-! ### Along the tower -/

section Tower

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}
  [NeZero L] [NeZero N]

variable (L) in
/-- **The twists of the tower**: `c^{(0)} = c` on the finest torus and
`c^{(d+1)} = blockTwist L ((L²)^d θ) c^{(d)}` at depth `d + 1`. -/
noncomputable def towerTwist (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) : ℕ → ι → ℝ
  | 0 => c
  | d + 1 => blockTwist L (((L : ℝ) ^ 2) ^ d • θ) (towerTwist θ c d)

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The quantization of the levels**: if `θ` is quantized on the finest torus, `(L²)^{K-j} θ` is
quantized on the torus of level `j`. -/
theorem IsTorusQuantizedAlong.level {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A}
    (hq : IsTorusQuantizedAlong (towerSize L N K) θ t₀) {j : ℕ} (hj : j ≤ K) :
    IsTorusQuantizedAlong (towerSize L N j) (((L : ℝ) ^ 2) ^ (K - j) • θ) t₀ := by
  induction hj using Nat.decreasingInduction with
  | self => simpa using hq
  | of_succ j hjK ih =>
    have h := IsTorusQuantizedAlong.sq_smul (L := L) (M := towerSize L N j) ih
    rwa [smul_smul, ← pow_succ', show K - (j + 1) + 1 = K - j by omega] at h

/-- **The averaged fields of a constant curvature field along the tower**: with the flux
quantized along `t₀` on the finest torus and the loops of the averages of every level within `π`,
the averaged field of level `i ≤ K` of `exp (i B_{θ,c} t₀)` is the constant curvature field
`exp (i B_{(L²)^{K-i} θ, c^{(K-i)}} t₀)` of the torus of level `i`. -/
theorem levelFieldN_lineField_torusCurvatureField {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}
    {t₀ : selfAdjoint A} (hq : IsTorusQuantizedAlong (towerSize L N K) θ t₀)
    (hsmall : ∀ d < K, ∀ μ, ∀ t ∈ loopIndex L,
      ‖loopFlux L (((L : ℝ) ^ 2) ^ d • θ) μ t • t₀‖ < Real.pi)
    (c : ι → ℝ) {i : ℕ} (hi : i ≤ K) :
    levelFieldN A L N K (lineField t₀ (torusCurvatureField (towerSize L N K) θ c)) i =
      lineField t₀ (torusCurvatureField (towerSize L N i) (((L : ℝ) ^ 2) ^ (K - i) • θ)
        (towerTwist L θ c (K - i))) := by
  induction hi using Nat.decreasingInduction with
  | self => simp [towerTwist]
  | of_succ i hiK ih =>
    rw [levelFieldN_succ _ hiK, ih]
    have hd : K - i = K - (i + 1) + 1 := by omega
    have hq' := hq.level (L := L) (N := N) (show i + 1 ≤ K by omega)
    have h := torusBlockAverageMap_lineField_torusCurvatureField (L := L)
      (N := towerSize L N i) hq' (hsmall (K - (i + 1)) (by omega))
      (towerTwist L θ c (K - (i + 1)))
    rw [hd, towerTwist, pow_succ' ((L : ℝ) ^ 2) (K - (i + 1)), ← smul_smul]
    exact h

end Tower

/-! ### The averaging data at the constant curvature background -/

section Jets

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}
  [NeZero L] [NeZero N]

omit [NeZero L] [NeZero N] in
theorem torusBlockAverageMap_one (M : ℕ) :
    torusBlockAverageMap (A := A) (ι := ι) L M 1 = 1 := by
  funext c
  simp [torusBlockAverageMap, blockAverage_eq_expUnitary_sum, pathHolonomy_one,
    Unitary.argSelfAdjoint_one]

omit [NeZero L] [NeZero N] in
theorem levelFieldN_one (i : ℕ) :
    levelFieldN A L N K (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i = 1 := by
  by_cases hi : i ≤ K
  · induction hi using Nat.decreasingInduction with
    | self => exact levelFieldN_self _
    | of_succ i hiK ih =>
      rw [levelFieldN_succ _ hiK, ih]
      exact torusBlockAverageMap_one _
  · funext c
    simp [levelFieldN, show ¬ i < K + 1 by omega]

omit [NeZero L] [NeZero N] in
theorem averageFrame_one (o : List ι) (m : ℕ) (x : ι → ZMod (towerSize L N K)) :
    averageFrame A L N K o 1 m x = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [averageFrame_succ, ih, mul_one, averageStep, levelFieldN_one]
    exact pathHolonomy_one _ _ _

omit [NeZero L] [NeZero N] in
theorem towerLoopsNear_one {r : ℝ} (hr : 0 < r) :
    TowerLoopsNear A L N K r (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) := by
  intro i _ c t _
  rw [levelFieldN_one]
  calc _ = ‖((1 : unitary A) : A) - 1‖ := by
        congr 3
        exact pathHolonomy_one _ _ _
    _ < r := by simpa using hr

variable (L N K) in
/-- **The constant curvature background of curvature `s θ` and twist `s c`** on the finest torus
of the tower: `exp (i B_{sθ, sc} t₀)`. At the fluxes `s` quantized along `t₀` its averaged fields
are constant curvature fields (`levelFieldN_lineField_torusCurvatureField`). -/
noncomputable def curvatureBackground (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (c : ι → ℝ) (s : ℝ) : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
  lineField t₀ (torusCurvatureField (towerSize L N K) (s • θ) (s • c))

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem curvatureBackground_zero (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (c : ι → ℝ) : curvatureBackground (ι := ι) L N K t₀ θ c 0 = 1 := by
  funext l
  simp [curvatureBackground, lineField, torusCurvatureField, selfAdjoint.expUnitary_zero]

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem coe_curvatureBackground_apply (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (c : ι → ℝ) (s : ℝ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    (curvatureBackground L N K t₀ θ c s l : A) =
      NormedSpace.exp (s • (I • (torusCurvatureField (towerSize L N K) θ c l • (t₀ : A)))) := by
  simp only [curvatureBackground, lineField, selfAdjoint.expUnitary_coe, selfAdjoint.val_smul,
    torusCurvatureField, AddMonoidHom.smul_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [← mul_add, mul_smul, smul_comm s I]

/-- The twisted background `(s, Y) ↦ exp (i Y) U_{sθ, sc}` is jointly analytic. -/
theorem analyticAt_coe_twistField_curvatureBackground (t₀ : selfAdjoint A)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
    (p₀ : ℝ × FineField ι A L N K) :
    AnalyticAt ℝ (fun p : ℝ × FineField ι A L N K ↦
      (twistField (curvatureBackground L N K t₀ θ c p.1) p.2 l : A)) p₀ := by
  have h₁ : AnalyticAt ℝ (fun p : ℝ × FineField ι A L N K ↦
      (twistField (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p.2 l : A)) p₀ :=
    (analyticAt_coe_twistField 1 l p₀.2).comp analyticAt_snd
  have h₂ : AnalyticAt ℝ (fun p : ℝ × FineField ι A L N K ↦
      (curvatureBackground L N K t₀ θ c p.1 l : A)) p₀ := by
    simp only [coe_curvatureBackground_apply]
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (analyticAt_fst.smul analyticAt_const)
  refine (h₁.mul h₂).congr (Eventually.of_forall fun p ↦ ?_)
  simp [twistField]

end Jets

/-! ### The jets of the linearised averages at the constant curvature background -/

section JetsTower

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}
  [NeZero L] [NeZero N] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ)

/-- **A family of field coordinates analytic in `(s, Y)` has derivatives in `Y` analytic in `s`**:
if `G : ℝ × E → (X → selfAdjoint A)` is analytic near `(0, 0)` and `G s = G (s, ·)`, then for
every `Y`, `s ↦ fderiv (G (s, ·)) 0 Y` is analytic at `0`. The derivative is read through the
direction `τ ↦ (s, τ Y)`, so that no space of operators on self-adjoint fields enters. -/
theorem analyticAt_fderiv_apply_of_analyticAt {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype X] {G : ℝ × E → X → selfAdjoint A} (hG : AnalyticAt ℝ G (0, 0))
    (Y : E) : AnalyticAt ℝ (fun s ↦ fderiv ℝ (fun Z ↦ G (s, Z)) 0 Y) 0 := by
  -- the coordinates in `A` along the line
  set H : ℝ × ℝ → X → A := fun q x ↦ (G (q.1, q.2 • Y) x : A) with hH
  have hlin : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ ((q.1, q.2 • Y) : ℝ × E)) (0, 0) :=
    analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const)
  have hHa : AnalyticAt ℝ H (0, 0) := by
    refine analyticAt_pi_iff.2 fun x ↦ ?_
    have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ G (q.1, q.2 • Y)) (0, 0) :=
      hG.comp_of_eq (f := fun q : ℝ × ℝ ↦ ((q.1, q.2 • Y) : ℝ × E)) hlin (by simp)
    exact ((((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ selfAdjoint A) x)).analyticAt _).comp
        h1
  -- for `s` near `0`, the derivative in `Y` is the derivative of `H` in the second variable
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ((fderiv ℝ (fun Z ↦ G (s, Z)) 0 Y x : selfAdjoint A) : A) =
      fderiv ℝ H (s, 0) (0, 1) x := by
    have hpt : Tendsto (fun s : ℝ ↦ ((s, 0) : ℝ × E)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
    have hpt' : Tendsto (fun s : ℝ ↦ ((s, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
    filter_upwards [hpt.eventually hG.eventually_analyticAt,
      hpt'.eventually hHa.eventually_analyticAt] with s hs hs' x
    have hGs : HasFDerivAt (fun Z ↦ G (s, Z)) (fderiv ℝ (fun Z ↦ G (s, Z)) 0) 0 :=
      (hs.differentiableAt.comp (0 : E) (hasFDerivAt_prodMk_right s (0 : E)).differentiableAt
        ).hasFDerivAt
    have h₁ : HasDerivAt (fun τ : ℝ ↦ ((G (s, τ • Y) x : selfAdjoint A) : A))
        ((fderiv ℝ (fun Z ↦ G (s, Z)) 0 Y x : selfAdjoint A) : A) 0 := by
      have hτ : HasDerivAt (fun τ : ℝ ↦ τ • Y) Y 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
      have hGs' : HasFDerivAt (fun Z ↦ G (s, Z)) (fderiv ℝ (fun Z ↦ G (s, Z)) 0)
          ((0 : ℝ) • Y) := by
        rw [zero_smul]
        exact hGs
      have hc := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := E) (E := X → selfAdjoint A) (0 : ℝ)
        hGs' hτ
      exact (((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ selfAdjoint A) x)).hasFDerivAt
          |>.comp_hasDerivAt (0 : ℝ) hc
    have h₂ : HasDerivAt (fun τ : ℝ ↦ H (s, τ) x) (fderiv ℝ H (s, 0) (0, 1) x) 0 := by
      have hτ : HasDerivAt (fun τ : ℝ ↦ ((s, τ) : ℝ × ℝ)) (0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id 0)
      have hc := hs'.differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hτ
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ A) x).hasFDerivAt
        |>.comp_hasDerivAt (0 : ℝ) hc
    exact h₁.unique h₂
  -- analyticity of the right-hand side, then of the self-adjoint values
  refine analyticAt_pi_iff.2 fun x ↦ AnalyticAt.of_coe_selfAdjoint ?_
  have h₃ : AnalyticAt ℝ (fun s : ℝ ↦ fderiv ℝ H ((s, 0) : ℝ × ℝ) (0, 1) x) 0 := by
    have h₄ : AnalyticAt ℝ (fun s : ℝ ↦ fderiv ℝ H ((s, 0) : ℝ × ℝ)) 0 :=
      hHa.fderiv.comp_of_eq (f := fun s : ℝ ↦ ((s, 0) : ℝ × ℝ))
        (analyticAt_id.prod analyticAt_const) rfl
    have h₅ : AnalyticAt ℝ (fun T : (ℝ × ℝ) →L[ℝ] (X → A) ↦ T (0, 1) x) (fderiv ℝ H (0, 0)) :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ A) x)).comp
        (ContinuousLinearMap.apply ℝ (X → A) ((0, 1) : ℝ × ℝ))).analyticAt _
    exact h₅.comp_of_eq (f := fun s : ℝ ↦ fderiv ℝ H ((s, 0) : ℝ × ℝ)) h₄ rfl
  refine h₃.congr ?_
  filter_upwards [hev] with s hs
  exact (hs x).symm

/-- **The linearised averages at the constant curvature background are analytic in `s`**: for
every field `Y`, `s ↦ Q_i(U_{sθ, sc}) Y` is analytic at `s = 0`, for every level `i ≤ K`. -/
theorem analyticAt_towerAverageDeriv_curvatureBackground {i : ℕ} (hi : i ≤ K)
    (Y : FineField ι A L N K) :
    AnalyticAt ℝ (fun s ↦ towerAverageDeriv (curvatureBackground L N K t₀ θ c s) i Y) 0 := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  set F : ℝ × FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
    fun p ↦ twistField (curvatureBackground L N K t₀ θ c p.1) p.2 with hFdef
  set U : ℝ × FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
    fun p ↦ curvatureBackground L N K t₀ θ c p.1 with hUdef
  have hF : ∀ l, AnalyticAt ℝ (fun p ↦ (F p l : A)) (0, 0) := fun l ↦
    analyticAt_coe_twistField_curvatureBackground t₀ θ c l _
  have hU : ∀ l, AnalyticAt ℝ (fun p ↦ (U p l : A)) (0, 0) := fun l ↦ by
    have h := analyticAt_coe_twistField_curvatureBackground (L := L) (N := N) (K := K) t₀ θ c l
      (0, 0)
    have h' := h.comp_of_eq (x := ((0 : ℝ), (0 : FineField ι A L N K)))
      (f := fun p : ℝ × FineField ι A L N K ↦ (p.1, (0 : FineField ι A L N K)))
      (analyticAt_fst.prod analyticAt_const) rfl
    refine h'.congr (Eventually.of_forall fun p ↦ ?_)
    simp [U, twistField_zero]
  have h1 : F (0, 0) = 1 := by simp [F, curvatureBackground_zero, twistField_zero]
  have h1' : U (0, 0) = 1 := by simp [U, curvatureBackground_zero]
  have hF0 : TowerLoopsNear A L N K r (F (0, 0)) := by rw [h1]; exact towerLoopsNear_one hr
  have hU0 : TowerLoopsNear A L N K r (U (0, 0)) := by rw [h1']; exact towerLoopsNear_one hr
  set G : ℝ × FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A :=
    fun p c ↦ Unitary.argSelfAdjoint (levelFieldN A L N K (F p) i c *
      (levelFieldN A L N K (U p) i c)⁻¹) with hGdef
  have hG : AnalyticAt ℝ G (0, 0) := by
    refine analyticAt_pi_iff.2 fun c ↦ AnalyticAt.of_coe_selfAdjoint ?_
    refine H (f := fun p ↦ levelFieldN A L N K (F p) i c * (levelFieldN A L N K (U p) i c)⁻¹)
      ?_ ?_
    · simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      refine (analyticAt_coe_levelFieldN_of_arg (fun hf h₀ ↦ H hf h₀) hF hF0 hi c).mul ?_
      exact (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _ |>.comp
        (analyticAt_coe_levelFieldN_of_arg (fun hf h₀ ↦ H hf h₀) hU hU0 hi c)
    · simp [h1, h1', levelFieldN_one, hr]
  exact analyticAt_fderiv_apply_of_analyticAt hG Y

/-- **The linearised contour gauges at the constant curvature background are analytic in `s`**:
for every field `Y`, `s ↦ σ_m(U_{sθ, sc}) Y` is analytic at `s = 0`, for every depth `m ≤ K`. -/
theorem analyticAt_contourSliceDeriv_curvatureBackground (o : List ι) {m : ℕ} (hm : m ≤ K)
    (Y : FineField ι A L N K) :
    AnalyticAt ℝ (fun s ↦ contourSliceDeriv o (curvatureBackground L N K t₀ θ c s) m Y) 0 := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  set F : ℝ × FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
    fun p ↦ twistField (curvatureBackground L N K t₀ θ c p.1) p.2 with hFdef
  set U : ℝ × FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
    fun p ↦ curvatureBackground L N K t₀ θ c p.1 with hUdef
  have hF : ∀ l, AnalyticAt ℝ (fun p ↦ (F p l : A)) (0, 0) := fun l ↦
    analyticAt_coe_twistField_curvatureBackground t₀ θ c l _
  have hU : ∀ l, AnalyticAt ℝ (fun p ↦ (U p l : A)) (0, 0) := fun l ↦ by
    have h := analyticAt_coe_twistField_curvatureBackground (L := L) (N := N) (K := K) t₀ θ c l
      (0, 0)
    have h' := h.comp_of_eq (x := ((0 : ℝ), (0 : FineField ι A L N K)))
      (f := fun p : ℝ × FineField ι A L N K ↦ (p.1, (0 : FineField ι A L N K)))
      (analyticAt_fst.prod analyticAt_const) rfl
    refine h'.congr (Eventually.of_forall fun p ↦ ?_)
    simp [U, twistField_zero]
  have h1 : F (0, 0) = 1 := by simp [F, curvatureBackground_zero, twistField_zero]
  have h1' : U (0, 0) = 1 := by simp [U, curvatureBackground_zero]
  have hF0 : TowerLoopsNear A L N K r (F (0, 0)) := by rw [h1]; exact towerLoopsNear_one hr
  have hU0 : TowerLoopsNear A L N K r (U (0, 0)) := by rw [h1']; exact towerLoopsNear_one hr
  set G : ℝ × FineField ι A L N K → (ι → ZMod (towerSize L N K)) → selfAdjoint A :=
    fun p x ↦ Unitary.argSelfAdjoint ((averageFrame A L N K o (U p) m x)⁻¹ *
      averageFrame A L N K o (F p) m x) with hGdef
  have hG : AnalyticAt ℝ G (0, 0) := by
    refine analyticAt_pi_iff.2 fun x ↦ AnalyticAt.of_coe_selfAdjoint ?_
    refine H (f := fun p ↦ (averageFrame A L N K o (U p) m x)⁻¹ *
      averageFrame A L N K o (F p) m x) ?_ ?_
    · simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      refine AnalyticAt.mul ?_ (analyticAt_coe_averageFrame_of_arg o (fun hf h₀ ↦ H hf h₀) hF hF0
        hm x)
      exact (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _ |>.comp
        (analyticAt_coe_averageFrame_of_arg o (fun hf h₀ ↦ H hf h₀) hU hU0 hm x)
    · simp [h1, h1', averageFrame_one, hr]
  exact analyticAt_fderiv_apply_of_analyticAt hG Y

/-- **The averaging data of degree `j`** at the constant curvature background, on the field `Y`:
the `j`-th Taylor coefficient at `s = 0` of `s ↦ Q_i(U_{sθ, sc}) Y` (`towerAverageDeriv`,
`curvatureBackground`). -/
noncomputable def towerAverageJet (i j : ℕ) (Y : FineField ι A L N K) :
    LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A :=
  ((j.factorial : ℝ))⁻¹ •
    iteratedDeriv j (fun s ↦ towerAverageDeriv (curvatureBackground L N K t₀ θ c s) i Y) 0

/-- **The contour data of degree `j`** at the constant curvature background, on the field `Y`:
the `j`-th Taylor coefficient at `s = 0` of `s ↦ σ_m(U_{sθ, sc}) Y`. -/
noncomputable def contourSliceJet (o : List ι) (m j : ℕ) (Y : FineField ι A L N K) :
    (ι → ZMod (towerSize L N K)) → selfAdjoint A :=
  ((j.factorial : ℝ))⁻¹ •
    iteratedDeriv j (fun s ↦ contourSliceDeriv o (curvatureBackground L N K t₀ θ c s) m Y) 0

/-- The averaging data of degree `0` are the linearised averages at the flat field. -/
theorem towerAverageJet_zero (i : ℕ) (Y : FineField ι A L N K) :
    towerAverageJet t₀ θ c i 0 Y = towerAverageDeriv 1 i Y := by
  simp [towerAverageJet, curvatureBackground_zero]

/-- The contour data of degree `0` are the linearised contour gauges at the flat field. -/
theorem contourSliceJet_zero (o : List ι) (m : ℕ) (Y : FineField ι A L N K) :
    contourSliceJet t₀ θ c o m 0 Y = contourSliceDeriv o 1 m Y := by
  simp [contourSliceJet, curvatureBackground_zero]

/-- A function analytic at `0` is the sum of its Taylor series near `0`. -/
theorem _root_.AnalyticAt.exists_hasSum_iteratedDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F} (hf : AnalyticAt ℝ f 0) :
    ∃ ε > 0, ∀ s : ℝ, |s| < ε →
      HasSum (fun j ↦ s ^ j • (((j.factorial : ℝ))⁻¹ • iteratedDeriv j f 0)) (f s) := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos)
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  have hs' : s ∈ Metric.eball (0 : ℝ) r := hball (by simpa [Real.dist_eq, sub_zero] using hs)
  have h := hp.hasSum_iteratedFDeriv hs'
  rw [zero_add] at h
  refine h.congr_fun fun j ↦ ?_
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_smul, smul_smul]
  simp [Finset.prod_const, Finset.card_univ, mul_comm]

/-- **The linearised averages are the sums of their jets**: for `|s|` small,
`Q_i(U_{sθ, sc}) Y = ∑_j s^j Q_i^{(j)} Y`. -/
theorem exists_hasSum_towerAverageJet {i : ℕ} (hi : i ≤ K) (Y : FineField ι A L N K) :
    ∃ ε > 0, ∀ s : ℝ, |s| < ε →
      HasSum (fun j ↦ s ^ j • towerAverageJet t₀ θ c i j Y)
        (towerAverageDeriv (curvatureBackground L N K t₀ θ c s) i Y) :=
  (analyticAt_towerAverageDeriv_curvatureBackground t₀ θ c hi Y).exists_hasSum_iteratedDeriv

/-- **The linearised contour gauges are the sums of their jets**: for `|s|` small,
`σ_m(U_{sθ, sc}) Y = ∑_j s^j σ_m^{(j)} Y`. -/
theorem exists_hasSum_contourSliceJet (o : List ι) {m : ℕ} (hm : m ≤ K)
    (Y : FineField ι A L N K) : ∃ ε > 0, ∀ s : ℝ, |s| < ε →
      HasSum (fun j ↦ s ^ j • contourSliceJet t₀ θ c o m j Y)
        (contourSliceDeriv o (curvatureBackground L N K t₀ θ c s) m Y) :=
  (analyticAt_contourSliceDeriv_curvatureBackground t₀ θ c o hm Y).exists_hasSum_iteratedDeriv

end JetsTower

end LatticeGauge
