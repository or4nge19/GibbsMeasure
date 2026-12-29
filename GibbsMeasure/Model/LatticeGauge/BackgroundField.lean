/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Mathlib.Analysis.Analytic.LagrangeMultiplier
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProd
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockAverage
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional
public import GibbsMeasure.Model.LatticeGauge.FlatHessian

/-!
# The background field: the constrained critical point of the Wilson action

T. Bałaban, *Variational problem and background fields in renormalization group method for
lattice gauge theories*, CMP 102 (1985), 277–309, Theorem 1 (p. 279, (8)–(10): a minimal orbit
in the space (8) of regular configurations with fixed averages, the unique critical orbit in the
space (6)) and Proposition 9 (§G: in the axial gauge the minimal configuration `U_k(V′V₀)` extends
to an analytic function of small `G^c`-valued `V′`): for coarse data `V` near the flat field the
Wilson action has a unique regular critical orbit on `{U | M(U) = V}`. This file proves the
statement in a neighbourhood of the flat field, for one averaging step on the torus `(ℤ/LN)^ι`,
with the gauge group the unitary group of a finite-dimensional C⋆-algebra `A` with a faithful
positive trace `τ`;
for `A = M_n(ℂ)`, `τ = Tr` (the gauge group `U(n)`) with no hypothesis left
(`exists_backgroundField_matrix`).

**Objects.** Complexified fields `exp (i Z)` (`expField`), `Z : link → A`; their transports along a
real line `t ↦ exp (i t h)` are products of exponentials (`coe_pathHolonomy_expField_smul`,
`List.expProd`, with the step generators `stepGen`, `pathGens`). The holomorphic Wilson action
`∑_p (τ 1 - (τ U(∂p) + τ U(∂p)⁻¹) / 2)` of `U = exp (i Z) W` at a background `W` in a group
acting on `A` (`wilsonActionC`, the unit-weight instance of the weighted action
`weightedWilsonActionC`; the flat field is `W = 1`, `wilsonActionC_one`; analytic at every
background, `analyticAt_wilsonActionC`), the analytic double-contour average
(0.4) `exp (∑ₜ wₜ log U(loopₜ)) U(straight)` with the analytic local logarithm
(`blockAverageC`, `averageLogC`, `NormedSpace.localLog`), and the constraint
`-i log M(exp (i Z))` on the coarse links of the torus (`coarseLogC`). The axial gauge: the fields
vanishing on the links of the axial trees of the blocks (`axialFields`, `axialLinks`), on which
the objective is `axialWilson` and the constraint of a coarse constraint `G` is
`axialConstraint G`. The chart is built for every `G` vanishing and analytic at `0` with
linearisation `Q = linearAverageC` (and, for real data and covariance, commuting with the
adjoint and with conjugation near `0`): the double-contour constraint `coarseLogC`
(CMP 109 (0.4)) here, the constraint (0.12) `barycentricCoarseLogC r` in
`BackgroundField/BarycentricConstraint.lean`.

**The flat field.** All are analytic at `Z = 0` (`analyticAt_wilsonActionC`,
`analyticAt_coarseLogC_zero`). The flat field is a critical point of the action
(`fderiv_wilsonActionC_zero`); the Hessian there is `(Z, W) ↦ ∑_p τ (curl Z (p) curl W (p))`
(`fderiv_fderiv_wilsonActionC_zero_apply`, `fderiv_fderiv_axialWilson_zero_apply_apply`, with
`curlC`; the traced second derivative of a product of exponentials, `List.trace_expProdDeriv₂`,
in real and imaginary parts, `trace_expProdDeriv₂_complex`), and the derivative of the constraint
is the abelian block average `Q h = ∑ₜ wₜ h(loopₜ) + h(straight)`
(`hasDerivAt_coarseLogC_smul_zero`, `fderiv_axialConstraint_zero_apply`, `linearAverageC`). For a
faithful positive trace the Hessian is nondegenerate on `ker Q` as soon as the closed axial fields
in `ker Q` vanish (`axial_nondegenerate`: test against `Z⋆`, `curlC_star`,
`linearAverageC_star`).

**The linear input** is the abelian block average of the carrier
(`Model/LatticeGauge/Abelian/BlockAverage.lean`) in every real coordinate of `A`
(`map_neg_I_smul_sum_pathGens`, `map_linearAverageC`, `map_curlC`): the face field is a right
inverse of `Q` on the axial fields (`faceFieldC`, `linearAverageC_faceFieldC`, from
`Abelian.torusBlockAverage_faceField`), and the closed axial fields in `ker Q` vanish
(`eq_zero_of_curlC_eq_zero`, from `Abelian.eq_zero_of_curl_eq_zero`).

**Theorem** (`exists_backgroundField`; `exists_backgroundField_of_linear` with the linear input
as hypotheses). The constrained critical point continues analytically from the flat field: for
coarse data `b` near `0` there is a unique constrained critical point `Z b` of the holomorphic
Wilson action on `{-i log M(exp (i Z)) = b}` near `0`, with multiplier, analytic in `b`
(`AnalyticAt.exists_constrainedCritical`); in the group variables the constraint is
`M(exp (i Z)) = exp (i b)` (`eventually_exp_coarseLogC`), and `Z b = O(b)` in the sup norm.

**Real data.** The adjoint `Z ↦ Z⋆` (`fieldStar`, `axialStar`) is the real structure
`u ↦ (u⁻¹)⋆` of `G^c` on the exponential fields (`coe_pathHolonomy_expField_star`); the action is
real on it (`wilsonActionC_star`, for `τ (a⋆) = conj (τ a)`, which holds for a positive
functional, `map_star_of_forall_mul_star_nonneg`) and the constraint is equivariant
(`eventually_coarseLogC_star`). Derivatives transform accordingly
(`fderiv_apply_map_of_eventually_eq_real`), so by uniqueness Hermitian data (`V` unitary) give a
Hermitian background field with real multiplier (`eventually_axialStar_backgroundField`,
`conjDual`). On Hermitian fields the complex objects are the carrier's: `exp (i Z)` is a unitary
field (`unitaryField`), the holomorphic action is the plaquette action of `Re τ`
(`wilsonActionC_eq_plaquetteAction`), the analytic average is the double-contour average (0.4)
with the principal logarithm (`eventually_blockAverageC_eq_blockAverage`, from
`NormedSpace.eventually_localLog_coe_unitary`), and the constraint is the argument of the
carrier's block-averaging map (`eventually_coarseLogC_eq_arg`): `-i log M(exp (i Z)) = b` is
`torusBlockAverageMap (exp (i Z)) = exp (i b)` (`eventually_torusBlockAverageMap_unitaryField`).

**Covariance.** A constant gauge transformation `g ∈ G^c` acts by `Z ↦ g Z g⁻¹` (`fieldConj`,
`axialConj`; it preserves the axial gauge): the exponential field is gauge transformed
(`expField_fieldConj`), the action is invariant (`wilsonActionC_fieldConj`), the constraint is
covariant (`eventually_coarseLogC_fieldConj`, from `NormedSpace.eventually_localLog_units_conj`),
and by uniqueness `Z (g b g⁻¹) = g (Z b) g⁻¹` (`eventually_axialConj_backgroundField`).

**Differences from the quoted statement** ([CA] Thm. 4.233, Def. 4.264). (1) One averaging step
on the torus, not the `k`-fold average `M^k` on the nested domains `Ω_j` of CMP 99a. (2) The
neighbourhoods are those of the implicit function theorem on the finite lattice: they depend on
the volume, and no constant of (7)–(10) (`a₁`, `B₃`, `M(ε₁)`) is produced; `Z b = O(b)` has a
volume-dependent constant; the volume-uniform version needs the decay of the inverse of the
bordered Hessian in sup norms. (3) Uniqueness is local in the axial chart, not among all regular
configurations. (4) The minimum property is not proved in this file; it is
`IsBackgroundFieldChart.eventually_isMinOn` (`BackgroundField/Minimum.lean`). (5) The covariance
(181) is proved here for constant gauge transformations, with a neighbourhood depending on `g`;
for site-dependent `v` near `1` it is `IsBackgroundFieldChart.eventually_axialGaugeChart`
(`BackgroundField/Covariance.lean`). (6) The gauge group is `U(n)`; `SU(n)`, with traceless
constraint values, is `exists_backgroundField_specialUnitary`
(`BackgroundField/SpecialUnitary.lean`).
-/

@[expose] public section

open Complex Filter Topology NormedSpace ComplexConjugate Asymptotics

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### Exponential fields and their transports along lines -/

section ExpField

variable [AddCommGroup X] (e : ι → X)

/-- The exponential field `l ↦ exp (i Z(l))` of a complex matrix field, with values in the
units: the complexified configurations `G^c = GL(n, ℂ)` near `1`. -/
noncomputable def expField (Z : LatticeLink X ι → A) :
    LatticeLink X ι → Aˣ :=
  fun l ↦ expUnit (I • Z l)

omit [AddCommGroup X] in
@[simp]
theorem coe_expField (Z : LatticeLink X ι → A) (l : LatticeLink X ι) :
    (expField Z l : A) = exp (I • Z l) :=
  coe_expUnit _

omit [AddCommGroup X] in
@[simp]
theorem coe_expField_inv (Z : LatticeLink X ι → A) (l : LatticeLink X ι) :
    ((expField Z l)⁻¹ : Aˣ) = exp (-(I • Z l)) :=
  coe_expUnit_inv _

/-- The generator `± i h(l)` of the step `s` from `x`: `i h(x, μ)` forward, `-i h(x - e μ, μ)`
backward. -/
noncomputable def stepGen (h : LatticeLink X ι → A) (x : X) (s : ι × Bool) :
    A :=
  if s.2 then I • h ⟨x, s.1⟩ else -(I • h ⟨x - e s.1, s.1⟩)

/-- The generators of the steps of a path. -/
noncomputable def pathGens (h : LatticeLink X ι → A) :
    X → List (ι × Bool) → List (A)
  | _, [] => []
  | x, s :: w => stepGen e h x s :: pathGens h (stepTarget e x s) w

@[simp]
theorem pathGens_nil (h : LatticeLink X ι → A) (x : X) : pathGens e h x [] = [] :=
  rfl

@[simp]
theorem pathGens_cons (h : LatticeLink X ι → A) (x : X) (s : ι × Bool)
    (w : List (ι × Bool)) :
    pathGens e h x (s :: w) = stepGen e h x s :: pathGens e h (stepTarget e x s) w :=
  rfl

/-- **The transport of `exp (i t h)` along a path is a product of exponentials along the line
`t`**: `U(w) = ∏ exp (t gₖ)` with the generators `gₖ = ± i h(lₖ)` of the steps. -/
theorem coe_pathHolonomy_expField_smul (h : LatticeLink X ι → A) (t : ℝ) (x : X)
    (w : List (ι × Bool)) :
    ((pathHolonomy e (expField (t • h)) x w : Aˣ) : A) =
      List.expProd (pathGens e h x w) t := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathHolonomy_cons, Units.val_mul, ih, pathGens_cons, List.expProd_cons]
    congr 1
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTransport, stepGen, Bool.false_eq_true, ↓reduceIte, coe_expField_inv,
        Pi.smul_apply, smul_neg, smul_comm t I]
    · simp only [stepTransport, stepGen, ↓reduceIte, coe_expField, Pi.smul_apply,
        smul_comm t I]

theorem pathGens_append (h : LatticeLink X ι → A) (x : X) (w₁ w₂ : List (ι × Bool)) :
    pathGens e h x (w₁ ++ w₂) = pathGens e h x w₁ ++ pathGens e h (pathEnd e x w₁) w₂ := by
  induction w₁ generalizing x with
  | nil => rfl
  | cons s w ih => simp [ih]

theorem stepGen_stepTarget_not (h : LatticeLink X ι → A) (x : X) (s : ι × Bool) :
    stepGen e h (stepTarget e x s) (s.1, !s.2) = -stepGen e h x s := by
  obtain ⟨μ, _ | _⟩ := s <;> simp [stepGen, stepTarget]

/-- The generators of the reversed path sum to minus those of the path. -/
theorem sum_pathGens_invRev (h : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    (pathGens e h (pathEnd e x w) (FreeGroup.invRev w)).sum = -(pathGens e h x w).sum := by
  induction w generalizing x with
  | nil => simp [FreeGroup.invRev]
  | cons s w ih =>
    rw [FreeGroup.invRev_cons, pathEnd_cons, pathGens_append, List.sum_append, ih,
      pathEnd_invRev]
    simp [FreeGroup.invRev, stepGen_stepTarget_not]

end ExpField

/-! ### The holomorphic Wilson action and the analytic block average -/

section Analytic

variable [AddCommGroup X] [Fintype X] [Fintype ι] (e : ι → X)

omit [AddCommGroup X] in
theorem analyticAt_apply_link (l : LatticeLink X ι) (Z₀ : LatticeLink X ι → A) :
    AnalyticAt ℂ (fun Z : LatticeLink X ι → A ↦ Z l) Z₀ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink X ι ↦ A) l).analyticAt Z₀

variable {Γ : Type*} [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A]

omit [AddCommGroup X] [Fintype X] [Fintype ι] in
/-- At the flat background `exp (i Z) W` is `exp (i Z)`. -/
@[simp]
theorem expField_mul_smulOneHom_one (Z : LatticeLink X ι → A) :
    expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ (1 : LatticeLink X ι → Γ)) =
      expField Z := by
  funext l
  simp

/-- **The transports of `exp (i Z) W` are analytic in `Z`**, at a background `W` in a group `Γ`
acting on `A` by left multiplication (`exp (i Z) W` read in the units through `g ↦ g • 1`). -/
theorem analyticAt_coe_pathHolonomy_expField_mul (W : LatticeLink X ι → Γ) (x : X)
    (w : List (ι × Bool)) (Z₀ : LatticeLink X ι → A) :
    AnalyticAt ℂ (fun Z ↦ ((pathHolonomy e
      (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) x w : Aˣ) : A)) Z₀ := by
  induction w generalizing x with
  | nil => simpa using analyticAt_const
  | cons s w ih =>
    simp only [pathHolonomy_cons, Units.val_mul]
    refine AnalyticAt.mul ?_ (ih _)
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTransport, Bool.false_eq_true, ↓reduceIte, Pi.mul_apply, mul_inv_rev,
        Units.val_mul, coe_expField_inv]
      exact analyticAt_const.mul (AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _)
        ((analyticAt_apply_link _ Z₀).fun_const_smul.neg))
    · simp only [stepTransport, ↓reduceIte, Pi.mul_apply, Units.val_mul, coe_expField]
      exact (AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _)
        (analyticAt_apply_link _ Z₀).fun_const_smul).mul analyticAt_const

/-- **The transports of `exp (i Z)` are analytic in `Z`.** -/
theorem analyticAt_pathHolonomy_expField (x : X) (w : List (ι × Bool))
    (Z₀ : LatticeLink X ι → A) :
    AnalyticAt ℂ (fun Z ↦ ((pathHolonomy e (expField Z) x w : Aˣ) : A))
      Z₀ := by
  simpa using analyticAt_coe_pathHolonomy_expField_mul e (1 : LatticeLink X ι → Aˣ) x w Z₀

variable [LinearOrder ι]

/-- **The weighted holomorphic Wilson action** at a background `W` (in a group `Γ` acting on `A` by
left multiplication: the unitary group, or the units) of the complexified configuration
`V = exp (i Z) W`, read in the units through `g ↦ g • 1`, for a trace `τ` (`τ = Tr` on
`A = M_n(ℂ)`) and a plaquette weight `c`: `∑_p c(p) (τ 1 - (τ V(∂p) + τ V(∂p)⁻¹) / 2)`, the
counterterm family `A³(c, U)` of [CA] Definition 10.4:def-typed-families in holomorphic form. The
Wilson action `wilsonActionC` is its unit-weight instance. -/
noncomputable def weightedWilsonActionC (τ : A →L[ℂ] ℂ) (c : LatticePlaquette X ι → ℂ)
    (W : LatticeLink X ι → Γ) (Z : LatticeLink X ι → A) : ℂ :=
  ∑ p : LatticePlaquette X ι, c p * (τ 1 - (τ ((plaquetteHolonomy e
      (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) p : Aˣ) : A) +
    τ (((plaquetteHolonomy e
      (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) p)⁻¹ : Aˣ) : A)) / 2)

/-- **The holomorphic Wilson action** at a background `W`: the unit-weight instance of
`weightedWilsonActionC`, `∑_p (τ 1 - (τ V(∂p) + τ V(∂p)⁻¹) / 2)`, `V = exp (i Z) W` (rs19 (R5-1),
with `η Z` read as `Z`). At the flat background it is the action of `exp (i Z)`
(`wilsonActionC_one`), which is `∑_p (τ 1 - Re τ U(∂p))` for unitary `U` and a trace with
`τ (a⋆) = conj (τ a)` (`wilsonActionC_eq_plaquetteAction`; T. Bałaban, CMP 109 (1987), (0.2), with
the trace not normalised). -/
noncomputable def wilsonActionC (τ : A →L[ℂ] ℂ) (W : LatticeLink X ι → Γ)
    (Z : LatticeLink X ι → A) : ℂ :=
  weightedWilsonActionC e τ 1 W Z

/-- **The holomorphic Wilson action as a plaquette sum**, at any background. -/
theorem wilsonActionC_eq (τ : A →L[ℂ] ℂ) (W : LatticeLink X ι → Γ) (Z : LatticeLink X ι → A) :
    wilsonActionC e τ W Z = ∑ p : LatticePlaquette X ι, (τ 1 - (τ ((plaquetteHolonomy e
      (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) p : Aˣ) : A) +
    τ (((plaquetteHolonomy e
      (expField Z * ((MonoidHom.smulOneHom : Γ →* A).toHomUnits ∘ W)) p)⁻¹ : Aˣ) : A)) / 2) := by
  simp only [wilsonActionC, weightedWilsonActionC, Pi.one_apply, one_mul]

/-- **The weighted holomorphic Wilson action at the flat background** is that of `exp (i Z)`, for
any group `Γ`. -/
theorem weightedWilsonActionC_flat (τ : A →L[ℂ] ℂ) (c : LatticePlaquette X ι → ℂ)
    (Z : LatticeLink X ι → A) :
    weightedWilsonActionC e τ c (1 : LatticeLink X ι → Γ) Z =
      ∑ p : LatticePlaquette X ι, c p * (τ 1 - (τ ((plaquetteHolonomy e (expField Z) p : Aˣ) : A) +
        τ (((plaquetteHolonomy e (expField Z) p)⁻¹ : Aˣ) : A)) / 2) := by
  rw [weightedWilsonActionC, expField_mul_smulOneHom_one]

/-- **The holomorphic Wilson action at the flat background** is that of `exp (i Z)`, for any
group `Γ`. -/
theorem wilsonActionC_one (τ : A →L[ℂ] ℂ) (Z : LatticeLink X ι → A) :
    wilsonActionC e τ (1 : LatticeLink X ι → Γ) Z =
      ∑ p : LatticePlaquette X ι, (τ 1 - (τ ((plaquetteHolonomy e (expField Z) p : Aˣ) : A) +
        τ (((plaquetteHolonomy e (expField Z) p)⁻¹ : Aˣ) : A)) / 2) := by
  simp only [wilsonActionC, weightedWilsonActionC_flat, Pi.one_apply, one_mul]

/-- The word of the boundary of a plaquette. -/
def plaquetteWord (p : LatticePlaquette X ι) : List (ι × Bool) :=
  [(p.dir1, true), (p.dir2, true), (p.dir1, false), (p.dir2, false)]

omit [Fintype X] [Fintype ι] in
theorem plaquetteHolonomy_eq_pathHolonomy {G : Type*} [Group G] (U : LatticeLink X ι → G)
    (p : LatticePlaquette X ι) :
    plaquetteHolonomy e U p = pathHolonomy e U p.site (plaquetteWord p) :=
  squareHolonomy_eq_pathHolonomy U p.site p.dir1 p.dir2

omit [Fintype X] [Fintype ι] in
theorem plaquetteHolonomy_inv_eq_pathHolonomy {G : Type*} [Group G] (U : LatticeLink X ι → G)
    (p : LatticePlaquette X ι) :
    (plaquetteHolonomy e U p)⁻¹ = pathHolonomy e U p.site (FreeGroup.invRev (plaquetteWord p)) := by
  rw [plaquetteHolonomy_eq_pathHolonomy, ← pathHolonomy_invRev, plaquetteWord, pathEnd_square]

/-- **The weighted holomorphic Wilson action is analytic**, at any background. -/
theorem analyticAt_weightedWilsonActionC (τ : A →L[ℂ] ℂ) (c : LatticePlaquette X ι → ℂ)
    (W : LatticeLink X ι → Γ) (Z₀ : LatticeLink X ι → A) :
    AnalyticAt ℂ (weightedWilsonActionC e τ c W) Z₀ := by
  unfold weightedWilsonActionC
  refine Finset.analyticAt_fun_sum _ fun p _ ↦
    analyticAt_const.mul (analyticAt_const.sub ((AnalyticAt.add ?_ ?_).div_const))
  · simp only [plaquetteHolonomy_eq_pathHolonomy]
    exact (τ.analyticAt _).comp (analyticAt_coe_pathHolonomy_expField_mul e W _ _ Z₀)
  · simp only [plaquetteHolonomy_inv_eq_pathHolonomy]
    exact (τ.analyticAt _).comp (analyticAt_coe_pathHolonomy_expField_mul e W _ _ Z₀)

/-- **The holomorphic Wilson action is analytic**, at any background. -/
theorem analyticAt_wilsonActionC (τ : A →L[ℂ] ℂ) (W : LatticeLink X ι → Γ)
    (Z₀ : LatticeLink X ι → A) : AnalyticAt ℂ (wilsonActionC e τ W) Z₀ :=
  analyticAt_weightedWilsonActionC e τ 1 W Z₀

end Analytic

/-! ### The analytic double-contour average -/

section Average

variable [AddCommGroup X] (e : ι → X) [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] [CStarAlgebra A] in
@[simp]
theorem pathHolonomy_one {G : Type*} [Group G] (x : X) (w : List (ι × Bool)) :
    pathHolonomy e (1 : LatticeLink X ι → G) x w = 1 := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih => simp [ih, stepTransport]

omit [AddCommGroup X] [Fintype ι] [DecidableEq ι] in
@[simp]
theorem expField_zero : expField (0 : LatticeLink X ι → A) = 1 := by
  funext l
  simp [expField]

/-- The analytic generator of the double-contour average (0.4):
`∑ₜ wₜ log U(loopₜ)`, with the analytic local logarithm. -/
noncomputable def averageLogC (L : ℕ) (Z : LatticeLink X ι → A) (y : X) (μ : ι) :
    A :=
  ∑ t ∈ loopIndex L, (loopWeight L t : ℂ) • localLog ℂ (A)
    ((pathHolonomy e (expField Z) y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) :
      A)

/-- **The analytic double-contour average** (0.4) of the complexified configuration `exp (i Z)`
on the coarse link from `y` along `μ`: `exp (∑ₜ wₜ log U(loopₜ)) U(straight)`. -/
noncomputable def blockAverageC (L : ℕ) (Z : LatticeLink X ι → A) (y : X) (μ : ι) :
    A :=
  exp (averageLogC e L Z y μ) *
    ((pathHolonomy e (expField Z) y (List.replicate L (μ, true)) : Aˣ) :
      A)

@[simp]
theorem averageLogC_zero (L : ℕ) (y : X) (μ : ι) : averageLogC (A := A) e L 0 y μ = 0 := by
  simp [averageLogC, (localLog_spec ℂ A).2.1]

@[simp]
theorem blockAverageC_zero (L : ℕ) (y : X) (μ : ι) : blockAverageC (A := A) e L 0 y μ = 1 := by
  simp [blockAverageC]

variable [Fintype X]

theorem analyticAt_averageLogC_zero (L : ℕ) (y : X) (μ : ι) :
    AnalyticAt ℂ (fun Z ↦ averageLogC (A := A) e L Z y μ) 0 := by
  unfold averageLogC
  refine Finset.analyticAt_fun_sum _ fun t _ ↦ AnalyticAt.fun_const_smul ?_
  refine AnalyticAt.comp (f := fun Z : LatticeLink X ι → A ↦
    ((pathHolonomy e (expField Z) y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) :
      A)) ?_ (analyticAt_pathHolonomy_expField e _ _ 0)
  simp only [expField_zero, pathHolonomy_one, Units.val_one]
  exact (localLog_spec ℂ A).1

theorem analyticAt_blockAverageC_zero (L : ℕ) (y : X) (μ : ι) :
    AnalyticAt ℂ (fun Z ↦ blockAverageC (A := A) e L Z y μ) 0 := by
  unfold blockAverageC
  refine AnalyticAt.mul ?_ (analyticAt_pathHolonomy_expField e _ _ 0)
  exact AnalyticAt.comp (f := fun Z : LatticeLink X ι → A ↦ averageLogC e L Z y μ)
    (exp_analytic (𝕂 := ℂ) _) (analyticAt_averageLogC_zero e L y μ)

/-- `log` of the analytic double-contour average is analytic at `Z = 0`. -/
theorem analyticAt_localLog_blockAverageC_zero (L : ℕ) (y : X) (μ : ι) :
    AnalyticAt ℂ (fun Z ↦ localLog ℂ A (blockAverageC (A := A) e L Z y μ)) 0 := by
  refine AnalyticAt.comp (f := fun Z : LatticeLink X ι → A ↦ blockAverageC e L Z y μ) ?_
    (analyticAt_blockAverageC_zero e L y μ)
  simp only [blockAverageC_zero]
  exact (localLog_spec ℂ A).1

end Average

/-! ### The constraint on the torus -/

section Constraint

variable [Fintype ι] [DecidableEq ι] {L N : ℕ}

variable (L N) in
/-- **The constraint**: `-i log` of the analytic double-contour average (0.4) on every coarse
link of the torus `(ℤ/N)^ι`, read from the centre of its initial block. For a Hermitian field `Z`
near `0` it is the argument of the coarse link of the unitary field `exp (i Z)` under the
carrier's block-averaging map (`eventually_coarseLogC_eq_arg`). -/
noncomputable def coarseLogC (Z : LatticeLink (ι → ZMod (L * N)) ι → A) :
    LatticeLink (ι → ZMod N) ι → A :=
  fun c ↦ -(I • localLog ℂ (A)
    (blockAverageC (Pi.single · 1) L Z (torusBlockCenter L N c.site) c.dir))

@[simp]
theorem coarseLogC_zero : coarseLogC (A := A) (ι := ι) L N 0 = 0 := by
  funext c
  simp only [coarseLogC, blockAverageC_zero, (localLog_spec ℂ A).2.1, smul_zero,
    neg_zero, Pi.zero_apply]

/-- **The constraint reads the configuration only**: `-i log M(exp (i Z))` depends on `Z` through
`exp (i Z)`. -/
theorem coarseLogC_congr {Z Z' : LatticeLink (ι → ZMod (L * N)) ι → A}
    (h : expField Z = expField Z') : coarseLogC L N Z = coarseLogC L N Z' := by
  funext c
  simp only [coarseLogC, blockAverageC, averageLogC, h]

theorem analyticAt_coarseLogC_zero [NeZero L] [NeZero N] :
    AnalyticAt ℂ (coarseLogC (A := A) (ι := ι) L N) 0 :=
  analyticAt_pi_iff.2 fun _ ↦
    (analyticAt_localLog_blockAverageC_zero _ L _ _).fun_const_smul.fun_neg

/-- **The constraint in the group variables**: near the flat field
`exp (i (-i log M(exp (i Z)))) = M(exp (i Z))`, so `coarseLogC Z = b` says
`M(exp (i Z)) = exp (i b)` on every coarse link. -/
theorem eventually_exp_coarseLogC [NeZero L] [NeZero N] :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ c,
      NormedSpace.exp (I • coarseLogC L N Z c) =
        blockAverageC (Pi.single · 1) L Z (torusBlockCenter L N c.site) c.dir := by
  refine Filter.eventually_all.2 fun c ↦ ?_
  have hM : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
      blockAverageC (Pi.single · 1) L Z (torusBlockCenter L N c.site) c.dir) (𝓝 0) (𝓝 1) := by
    simpa using (analyticAt_blockAverageC_zero (A := A) (Pi.single · 1) L
      (torusBlockCenter L N c.site) c.dir).continuousAt.tendsto
  filter_upwards [hM.eventually (localLog_spec ℂ A).2.2.2.2] with Z hZ
  rw [coarseLogC, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, hZ]

end Constraint

/-! ### The linearisation at the flat field -/

section Linear

variable [AddCommGroup X] (e : ι → X)

theorem pathHolonomy_expField_smul_eq (h : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    (fun t : ℝ ↦ ((pathHolonomy e (expField (t • h)) x w : Aˣ) : A)) =
      List.expProd (pathGens e h x w) :=
  funext fun t ↦ coe_pathHolonomy_expField_smul e h t x w

/-- The transport of `exp (i t h)` along a path has derivative `∑ₖ gₖ` at `t = 0`. -/
theorem hasDerivAt_pathHolonomy_expField_smul_zero (h : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) :
    HasDerivAt (fun t : ℝ ↦ ((pathHolonomy e (expField (t • h)) x w : Aˣ) : A))
      (pathGens e h x w).sum 0 := by
  rw [pathHolonomy_expField_smul_eq]
  simpa using List.hasDerivAt_expProd (pathGens e h x w) 0

/-- `log` of the transport of `exp (i t h)` along a path has derivative `∑ₖ gₖ` at `t = 0`. -/
theorem hasDerivAt_localLog_pathHolonomy_expField_smul_zero (h : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) :
    HasDerivAt (fun t : ℝ ↦ localLog ℂ A ((pathHolonomy e (expField (t • h)) x w : Aˣ) : A))
      (pathGens e h x w).sum 0 := by
  have h₀ : ((pathHolonomy e (expField ((0 : ℝ) • h)) x w : Aˣ) : A) = 1 := by simp
  exact ((localLog_spec ℂ A).2.2.1.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_pathHolonomy_expField_smul_zero e h x w) h₀.symm

variable [Fintype ι] [DecidableEq ι]

/-- The derivative at `t = 0` of the analytic generator of `exp (i t h)`:
`∑ₜ wₜ ∑ gₖ(loopₜ)`. -/
theorem hasDerivAt_averageLogC_smul_zero (L : ℕ) (h : LatticeLink X ι → A) (y : X) (μ : ι) :
    HasDerivAt (fun t : ℝ ↦ averageLogC e L (t • h) y μ)
      (∑ t ∈ loopIndex L, (loopWeight L t : ℂ) •
        (pathGens e h y (blockLoopWord L μ t.2.1 t.2.2)).sum) 0 := by
  unfold averageLogC
  exact HasDerivAt.fun_sum fun t _ ↦
    (hasDerivAt_localLog_pathHolonomy_expField_smul_zero e h y _).fun_const_smul _

/-- The derivative at `t = 0` of the analytic double-contour average of `exp (i t h)`. -/
theorem hasDerivAt_blockAverageC_smul_zero (L : ℕ) (h : LatticeLink X ι → A) (y : X) (μ : ι) :
    HasDerivAt (fun t : ℝ ↦ blockAverageC e L (t • h) y μ)
      ((∑ t ∈ loopIndex L, (loopWeight L t : ℂ) •
        (pathGens e h y (blockLoopWord L μ t.2.1 t.2.2)).sum) +
          (pathGens e h y (List.replicate L (μ, true))).sum) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ ↦ exp (averageLogC e L (t • h) y μ))
      (∑ t ∈ loopIndex L, (loopWeight L t : ℂ) •
        (pathGens e h y (blockLoopWord L μ t.2.1 t.2.2)).sum) 0 := by
    have := (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := A)).comp_hasDerivAt_of_eq (0 : ℝ)
      (hasDerivAt_averageLogC_smul_zero e L h y μ) (by simp)
    rw [one_apply_eq_self] at this
    exact this
  have h₂ := HasDerivAt.mul h₁ (hasDerivAt_pathHolonomy_expField_smul_zero e h y
    (List.replicate L (μ, true)))
  refine h₂.congr_deriv ?_
  simp

end Linear

/-! ### The linearised constraint at the flat field -/

section LinearConstraint

variable [Fintype ι] [DecidableEq ι] {L N : ℕ}

variable (L N) in
/-- **The linearised block average at the flat field** (the abelian average `Q`): on the coarse
link `c` from the block centre `y` along `μ`,
`∑ₜ wₜ h(loopₜ) + h(straight)`, `h(w)` the sum of `h` along `w` (`-i` times the sum of the step
generators). -/
noncomputable def linearAverageC (h : LatticeLink (ι → ZMod (L * N)) ι → A) :
    LatticeLink (ι → ZMod N) ι → A :=
  fun c ↦ -(I • ((∑ t ∈ loopIndex L, (loopWeight L t : ℂ) •
    (pathGens (Pi.single · 1) h (torusBlockCenter L N c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2)).sum) +
    (pathGens (Pi.single · 1) h (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true))).sum))

/-- **The constraint along a line**: `t ↦ (-i log M(exp (i t h)))` has derivative `Q h` at
`t = 0`. -/
theorem hasDerivAt_coarseLogC_smul_zero (h : LatticeLink (ι → ZMod (L * N)) ι → A) :
    HasDerivAt (fun t : ℝ ↦ coarseLogC L N (t • h)) (linearAverageC L N h) 0 := by
  refine hasDerivAt_pi.2 fun c ↦ ?_
  have h₁ := ((localLog_spec ℂ A).2.2.1.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_blockAverageC_smul_zero (Pi.single · 1) L h (torusBlockCenter L N c.site) c.dir)
    (by simp)
  exact (h₁.fun_const_smul I).fun_neg

end LinearConstraint

/-! ### The holomorphic Wilson action near the flat field -/

section LinearWilson

variable [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι] (e : ι → X) (τ : A →L[ℂ] ℂ)

/-- **The curl** of a field at a plaquette, `h(l₁) + h(l₂) - h(l₃) - h(l₄)` around its boundary
(`-i` times the sum of the step generators). -/
noncomputable def curlC (h : LatticeLink X ι → A) (p : LatticePlaquette X ι) : A :=
  LatticeGauge.curl e h p

omit [Fintype X] [Fintype ι] in
/-- The curl is `-i` times the sum of the step generators around the plaquette. -/
theorem curlC_eq_pathGens (h : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    curlC e h p = -(I • (pathGens e h p.site (plaquetteWord p)).sum) := by
  have h₁ : p.site + e p.dir1 + e p.dir2 - e p.dir1 = p.site + e p.dir2 := by abel
  have h₂ : p.site + e p.dir2 - e p.dir2 = p.site := by abel
  simp only [curlC, LatticeGauge.curl_apply, plaquetteWord, pathGens_cons, pathGens_nil,
    stepGen, stepTarget, ite_true, Bool.false_eq_true, ite_false, h₁, h₂,
    List.sum_cons, List.sum_nil, add_zero]
  simp only [smul_add, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  abel

omit [Fintype X] [Fintype ι] in
theorem sum_pathGens_invRev_plaquetteWord (h : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))).sum =
      -(pathGens e h p.site (plaquetteWord p)).sum := by
  have := sum_pathGens_invRev e h p.site (plaquetteWord p)
  rwa [plaquetteWord, pathEnd_square] at this

theorem wilsonActionC_smul (h : LatticeLink X ι → A) (t : ℝ) :
    wilsonActionC e τ (1 : LatticeLink X ι → unitary A) (t • h) =
      ∑ p : LatticePlaquette X ι,
      (τ 1 - (τ (List.expProd (pathGens e h p.site (plaquetteWord p)) t) +
        τ (List.expProd (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))) t)) / 2) := by
  simp only [wilsonActionC_one, plaquetteHolonomy_inv_eq_pathHolonomy]
  simp only [plaquetteHolonomy_eq_pathHolonomy, coe_pathHolonomy_expField_smul]

/-- The derivative of the Wilson action along the line `t h`. -/
noncomputable def wilsonLineDeriv (h : LatticeLink X ι → A) (t : ℝ) : ℂ :=
  ∑ p : LatticePlaquette X ι,
    -((τ (List.expProdDeriv (pathGens e h p.site (plaquetteWord p)) t) +
      τ (List.expProdDeriv (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))) t)) / 2)

theorem hasDerivAt_wilsonActionC_smul (h : LatticeLink X ι → A) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ wilsonActionC e τ (1 : LatticeLink X ι → unitary A) (t • h))
      (wilsonLineDeriv e τ h t) t := by
  simp only [wilsonActionC_smul, wilsonLineDeriv]
  refine HasDerivAt.fun_sum fun p _ ↦ ?_
  have h₁ := (τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
    (List.hasDerivAt_expProd (pathGens e h p.site (plaquetteWord p)) t)
  have h₂ := (τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (List.hasDerivAt_expProd
    (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))) t)
  have := ((h₁.add h₂).div_const 2).const_sub (τ 1)
  simpa [neg_div] using this

theorem hasDerivAt_wilsonLineDeriv_zero (h : LatticeLink X ι → A) :
    HasDerivAt (wilsonLineDeriv e τ h) (∑ p : LatticePlaquette X ι,
      -((τ (List.expProdDeriv₂ (pathGens e h p.site (plaquetteWord p))) +
        τ (List.expProdDeriv₂ (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))))) / 2))
      0 := by
  unfold wilsonLineDeriv
  refine HasDerivAt.fun_sum fun p _ ↦ ?_
  have h₁ := (τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (List.hasDerivAt_expProdDeriv_zero (pathGens e h p.site (plaquetteWord p)))
  have h₂ := (τ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (List.hasDerivAt_expProdDeriv_zero (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))))
  exact ((h₁.add h₂).div_const 2).neg

/-- **The flat field is a critical point of the holomorphic Wilson action.** -/
theorem fderiv_wilsonActionC_zero :
    fderiv ℂ (wilsonActionC e τ (1 : LatticeLink X ι → unitary A)) 0 = 0 := by
  ext1 h
  rw [zero_apply]
  refine fderiv_apply_eq_of_hasDerivAt_real_line
    (analyticAt_wilsonActionC e τ 1 0).differentiableAt ?_
  have h₁ := hasDerivAt_wilsonActionC_smul e τ h 0
  simp only [zero_add]
  refine h₁.congr_deriv ?_
  simp [wilsonLineDeriv, sum_pathGens_invRev_plaquetteWord]

omit [Fintype X] [Fintype ι] [LinearOrder ι] in
/-- **Under a complex trace the commutators drop out**: `τ (f''(0)) = τ ((∑ xᵢ)²)` for
`f(t) = exp (t x₁) ⋯ exp (t xₘ)`, from the real and imaginary parts of `τ`. -/
theorem trace_expProdDeriv₂_complex (hτ : ∀ a b, τ (a * b) = τ (b * a)) (Xs : List A) :
    τ (List.expProdDeriv₂ Xs) = τ (Xs.sum * Xs.sum) := by
  have hre := List.trace_expProdDeriv₂ (Complex.reLm.comp (τ.restrictScalars ℝ).toLinearMap)
    (fun a b ↦ by simp [hτ a b]) Xs
  have him := List.trace_expProdDeriv₂ (Complex.imLm.comp (τ.restrictScalars ℝ).toLinearMap)
    (fun a b ↦ by simp [hτ a b]) Xs
  exact Complex.ext (by simpa using hre) (by simpa using him)

omit [Fintype X] [Fintype ι] in
/-- The second-order coefficient of the Wilson action along a line, under a trace. -/
theorem wilsonSecond_eq (hτ : ∀ a b, τ (a * b) = τ (b * a)) (h : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) :
    -((τ (List.expProdDeriv₂ (pathGens e h p.site (plaquetteWord p))) +
        τ (List.expProdDeriv₂ (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))))) / 2) =
      τ (curlC e h p * curlC e h p) := by
  rw [trace_expProdDeriv₂_complex τ hτ, trace_expProdDeriv₂_complex τ hτ,
    sum_pathGens_invRev_plaquetteWord, neg_mul_neg, curlC_eq_pathGens]
  simp only [neg_mul_neg, smul_mul_smul_comm, I_mul_I, map_smul, smul_eq_mul]
  ring

/-- **The Hessian of the holomorphic Wilson action at the flat field** is the sum of the squares
of the curls: `f″(0) h h = ∑_p τ (curl h (p)²)`, for a trace `τ`. -/
theorem fderiv_fderiv_wilsonActionC_zero_apply (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (h : LatticeLink X ι → A) :
    fderiv ℂ (fderiv ℂ (wilsonActionC e τ (1 : LatticeLink X ι → unitary A))) 0 h h =
      ∑ p : LatticePlaquette X ι, τ (curlC e h p * curlC e h p) := by
  rw [fderiv_fderiv_apply_eq_of_hasDerivAt_real_line (analyticAt_wilsonActionC e τ 1 0)
    (Eventually.of_forall fun t ↦ by simpa using hasDerivAt_wilsonActionC_smul e τ h t)
    (hasDerivAt_wilsonLineDeriv_zero e τ h)]
  exact Finset.sum_congr rfl fun p _ ↦ wilsonSecond_eq e τ hτ h p

end LinearWilson

/-! ### Star -/

section Star

variable [AddCommGroup X] (e : ι → X)

theorem stepGen_star (h : LatticeLink X ι → A) (x : X) (s : ι × Bool) :
    stepGen e (fun l ↦ star (h l)) x s = -star (stepGen e h x s) := by
  obtain ⟨μ, _ | _⟩ := s <;> simp [stepGen, star_smul, conj_I]

theorem sum_pathGens_star (h : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    (pathGens e (fun l ↦ star (h l)) x w).sum = -star (pathGens e h x w).sum := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih => simp [ih, stepGen_star, star_add, add_comm]

theorem curlC_star [LinearOrder ι] (h : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    curlC e (fun l ↦ star (h l)) p = star (curlC e h p) := by
  simp [curlC_eq_pathGens, sum_pathGens_star, star_smul, conj_I]

variable [Fintype ι] [DecidableEq ι] {L N : ℕ}

/-- The linearised block average commutes with the adjoint: `Q h⋆ = (Q h)⋆`. -/
theorem linearAverageC_star (h : LatticeLink (ι → ZMod (L * N)) ι → A) :
    linearAverageC L N (fun l ↦ star (h l)) = fun c ↦ star (linearAverageC L N h c) := by
  funext c
  simp only [linearAverageC, sum_pathGens_star, star_neg, star_smul, conj_I, star_add,
    star_sum, Complex.star_def, Complex.conj_ofReal, smul_neg, Finset.sum_neg_distrib,
    neg_smul, neg_neg]
  rw [← neg_add, smul_neg, neg_neg]

end Star

/-! ### Linearity of the curl -/

section Curl

variable [AddCommGroup X] (e : ι → X)

theorem sum_pathGens_add (h h' : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    (pathGens e (h + h') x w).sum = (pathGens e h x w).sum + (pathGens e h' x w).sum := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    obtain ⟨μ, _ | _⟩ := s <;> simp only [pathGens_cons, List.sum_cons, ih, stepGen,
      Pi.add_apply, smul_add, neg_add, Bool.false_eq_true, ↓reduceIte] <;> abel

theorem sum_pathGens_neg (h : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    (pathGens e (-h) x w).sum = -(pathGens e h x w).sum := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    obtain ⟨μ, _ | _⟩ := s <;> simp only [pathGens_cons, List.sum_cons, ih, stepGen,
      Pi.neg_apply, smul_neg, neg_neg, neg_add, Bool.false_eq_true, ↓reduceIte]

variable [LinearOrder ι]

theorem curlC_add (h h' : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    curlC e (h + h') p = curlC e h p + curlC e h' p := by
  simp only [curlC_eq_pathGens, sum_pathGens_add, smul_add, neg_add]

theorem curlC_sub (h h' : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    curlC e (h - h') p = curlC e h p - curlC e h' p := by
  rw [sub_eq_add_neg, curlC_add, sub_eq_add_neg]
  simp only [curlC_eq_pathGens, sum_pathGens_neg, smul_neg, neg_neg]

end Curl

/-! ### The constrained problem in the axial gauge -/

section Axial

variable [Fintype ι] [DecidableEq ι] {L N : ℕ} (o : List ι)

variable (L N) in
/-- The links of the axial trees of the blocks (in the order `o`). -/
def axialLinks : Set (LatticeLink (ι → ZMod (L * N)) ι) :=
  {l | ∃ x, torusAxialLink o x = some l}

variable (L N A) in
/-- **The fields in the axial gauge**: the fields vanishing on the links of the axial trees of the
blocks, CMP 102 Sect. F (`U = exp (i Z)` is `1` on the trees). -/
def axialFields : Submodule ℂ (LatticeLink (ι → ZMod (L * N)) ι → A) where
  carrier := {Z | ∀ l ∈ axialLinks L N o, Z l = 0}
  add_mem' hZ hW l hl := by simp [hZ l hl, hW l hl]
  zero_mem' l _ := rfl
  smul_mem' c Z hZ l hl := by simp [hZ l hl]

omit [Fintype ι] in
theorem star_mem_axialFields {Z : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hZ : Z ∈ axialFields A L N o) : (fun l ↦ star (Z l)) ∈ axialFields A L N o :=
  fun l hl ↦ by simp [hZ l hl]

variable [LinearOrder ι] [NeZero L] [NeZero N] (τ : A →L[ℂ] ℂ)

variable (A L N) in
/-- The holomorphic Wilson action on the axial fields. -/
noncomputable def axialWilson (Z : axialFields A L N o) : ℂ :=
  wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A)

variable (A L N) in
/-- **The constraint on the axial fields** of a coarse constraint `G` (the double-contour
constraint `coarseLogC`, CMP 109 (0.4); the constraint (0.12) `barycentricCoarseLogC r`). -/
noncomputable def axialConstraint
    (G : (LatticeLink (ι → ZMod (L * N)) ι → A) → LatticeLink (ι → ZMod N) ι → A)
    (Z : axialFields A L N o) : LatticeLink (ι → ZMod N) ι → A :=
  G (Z : LatticeLink (ι → ZMod (L * N)) ι → A)

theorem analyticAt_axialWilson (Z₀ : axialFields A L N o) :
    AnalyticAt ℂ (axialWilson A L N o τ) Z₀ :=
  (analyticAt_wilsonActionC _ τ 1 _).comp ((axialFields A L N o).subtypeL.analyticAt Z₀)

omit [LinearOrder ι] in
theorem analyticAt_axialConstraint_zero
    {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → LatticeLink (ι → ZMod N) ι → A}
    (hG : AnalyticAt ℂ G 0) : AnalyticAt ℂ (axialConstraint A L N o G) 0 :=
  AnalyticAt.comp (f := fun Z : axialFields A L N o ↦
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A)) (by simpa using hG)
    ((axialFields A L N o).subtypeL.analyticAt 0)

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
@[simp]
theorem axialConstraint_zero
    (G : (LatticeLink (ι → ZMod (L * N)) ι → A) → LatticeLink (ι → ZMod N) ι → A) :
    axialConstraint A L N o G 0 = G 0 :=
  rfl

theorem fderiv_axialWilson_zero : fderiv ℂ (axialWilson A L N o τ) 0 = 0 := by
  ext1 Z
  rw [zero_apply]
  refine fderiv_apply_eq_of_hasDerivAt_real_line
    (analyticAt_axialWilson (L := L) (N := N) o τ 0).differentiableAt ?_
  have h₁ := hasDerivAt_wilsonActionC_smul (Pi.single · 1) τ
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A) 0
  simp only [zero_add]
  refine h₁.congr_deriv ?_
  simp [wilsonLineDeriv, sum_pathGens_invRev_plaquetteWord]

omit [LinearOrder ι] in
/-- **The derivative of the constraint at the flat field** is the linearised block average, for
every constraint `G` analytic at `0` whose derivative along every line is `linearAverageC`
(`hasDerivAt_coarseLogC_smul_zero`; at (0.12) `eventually_barycentricCoarseLogC`). -/
theorem fderiv_axialConstraint_zero_apply
    {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → LatticeLink (ι → ZMod N) ι → A}
    (hGa : AnalyticAt ℂ G 0)
    (hGd : ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (Z : axialFields A L N o) :
    fderiv ℂ (axialConstraint A L N o G) 0 Z =
      linearAverageC L N (Z : LatticeLink (ι → ZMod (L * N)) ι → A) := by
  refine fderiv_apply_eq_of_hasDerivAt_real_line
    (analyticAt_axialConstraint_zero o hGa).differentiableAt ?_
  simpa [axialConstraint] using hGd (Z : LatticeLink (ι → ZMod (L * N)) ι → A)

/-- The Hessian of the axial Wilson action at `0` on the diagonal. -/
theorem fderiv_fderiv_axialWilson_zero_apply (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (Z : axialFields A L N o) :
    fderiv ℂ (fderiv ℂ (axialWilson A L N o τ)) 0 Z Z =
      ∑ p : LatticePlaquette (ι → ZMod (L * N)) ι, τ (curlC (Pi.single · 1)
        (Z : LatticeLink (ι → ZMod (L * N)) ι → A) p * curlC (Pi.single · 1)
          (Z : LatticeLink (ι → ZMod (L * N)) ι → A) p) := by
  rw [fderiv_fderiv_apply_eq_of_hasDerivAt_real_line
    (analyticAt_axialWilson (L := L) (N := N) o τ 0)
    (Eventually.of_forall fun t ↦ by
      simpa [axialWilson] using hasDerivAt_wilsonActionC_smul (Pi.single · 1) τ
        (Z : LatticeLink (ι → ZMod (L * N)) ι → A) t)
    (hasDerivAt_wilsonLineDeriv_zero (Pi.single · 1) τ
      (Z : LatticeLink (ι → ZMod (L * N)) ι → A))]
  exact Finset.sum_congr rfl fun p _ ↦ wilsonSecond_eq _ τ hτ _ p

/-- **The Hessian of the axial Wilson action at `0`** is `(Z, W) ↦ ∑_p τ (curl Z (p) curl W (p))`
(polarization of the diagonal, the Hessian being symmetric). -/
theorem fderiv_fderiv_axialWilson_zero_apply_apply (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (Z W : axialFields A L N o) :
    fderiv ℂ (fderiv ℂ (axialWilson A L N o τ)) 0 Z W =
      ∑ p : LatticePlaquette (ι → ZMod (L * N)) ι, τ (curlC (Pi.single · 1)
        (Z : LatticeLink (ι → ZMod (L * N)) ι → A) p * curlC (Pi.single · 1)
          (W : LatticeLink (ι → ZMod (L * N)) ι → A) p) := by
  set B := fderiv ℂ (fderiv ℂ (axialWilson A L N o τ)) 0
  have hsym : B W Z = B Z W :=
    ((analyticAt_axialWilson (L := L) (N := N) o τ 0).contDiffAt.isSymmSndFDerivAt_of_omega).eq W Z
  have hp := fderiv_fderiv_axialWilson_zero_apply o τ hτ (Z + W)
  have hm := fderiv_fderiv_axialWilson_zero_apply o τ hτ (Z - W)
  simp only [Submodule.coe_add, Submodule.coe_sub, curlC_add, curlC_sub, map_add, map_sub,
    add_apply, sub_apply, add_mul, mul_add, sub_mul, mul_sub] at hp hm
  have hc (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
      τ (curlC (Pi.single · 1) (W : LatticeLink (ι → ZMod (L * N)) ι → A) p *
        curlC (Pi.single · 1) (Z : LatticeLink (ι → ZMod (L * N)) ι → A) p) =
      τ (curlC (Pi.single · 1) (Z : LatticeLink (ι → ZMod (L * N)) ι → A) p *
        curlC (Pi.single · 1) (W : LatticeLink (ι → ZMod (L * N)) ι → A) p) := hτ _ _
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hc] at hp hm
  rw [hsym] at hp hm
  linear_combination (hp - hm) / 4

end Axial

/-! ### The background field at the flat field -/

section Main

open scoped ComplexOrder

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]
  (o : List ι) (τ : A →L[ℂ] ℂ)
  {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → LatticeLink (ι → ZMod N) ι → A}

/-- **Nondegeneracy of the constrained Hessian at the flat field.** For a faithful positive
trace `τ` and a constraint `G` analytic at `0` with linearisation `Q = linearAverageC`, if the
closed axial fields with `Q h = 0` vanish, then the Hessian of the Wilson action is nondegenerate
on the kernel of the linearised constraint: for `Z` in the kernel with `f″(0) Z W = 0` for every
`W` in the kernel, `W = Z⋆` gives `∑_p τ (curl Z (p) curl Z (p)⋆) = 0`, hence `curl Z = 0`,
hence `Z = 0`. -/
theorem axial_nondegenerate (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    (hGa : AnalyticAt ℂ G 0)
    (hGd : ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hker : ∀ h ∈ axialFields A L N o, (∀ p, curlC (Pi.single · 1) h p = 0) →
      linearAverageC L N h = 0 → h = 0)
    (Z : axialFields A L N o) (hZ : fderiv ℂ (axialConstraint A L N o G) 0 Z = 0)
    (hZW : ∀ W, fderiv ℂ (axialConstraint A L N o G) 0 W = 0 →
      fderiv ℂ (fderiv ℂ (axialWilson A L N o τ)) 0 Z W = 0) : Z = 0 := by
  rw [fderiv_axialConstraint_zero_apply o hGa hGd] at hZ
  set W : axialFields A L N o := ⟨fun l ↦ star ((Z : LatticeLink (ι → ZMod (L * N)) ι → A) l),
    star_mem_axialFields o Z.2⟩ with hW
  have hWQ : fderiv ℂ (axialConstraint A L N o G) 0 W = 0 := by
    rw [fderiv_axialConstraint_zero_apply o hGa hGd]
    change linearAverageC L N (fun l ↦ star ((Z : LatticeLink (ι → ZMod (L * N)) ι → A) l)) = 0
    rw [linearAverageC_star, hZ]
    funext c
    simp
  have h0 := hZW W hWQ
  rw [fderiv_fderiv_axialWilson_zero_apply_apply o τ hτ] at h0
  change ∑ p, τ (curlC (Pi.single · 1) (Z : LatticeLink (ι → ZMod (L * N)) ι → A) p *
    curlC (Pi.single · 1) (fun l ↦ star ((Z : LatticeLink (ι → ZMod (L * N)) ι → A) l)) p) =
      0 at h0
  simp only [curlC_star] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ hpos _).1 h0
  exact Subtype.ext (hker _ Z.2 (fun p ↦ hfaith _ (h1 p (Finset.mem_univ p))) hZ)

/-- **The background field at the flat field**, reduction of T. Bałaban, CMP 102 (1985),
Theorem 1 and Proposition 9 (in exponential coordinates near the flat field, on the torus
`(ℤ/LN)^ι` with one averaging step; the constants are not quantified) to the linear input, for
every coarse constraint `G` vanishing and analytic at `0` with linearisation
`Q = linearAverageC` (the double-contour constraint `coarseLogC`, `exists_backgroundField`; the
constraint (0.12) `barycentricCoarseLogC r` for small `r`,
`eventually_isBackgroundFieldChart_backgroundField_barycentric`). Let `τ` be a faithful positive
trace on a finite-dimensional C⋆-algebra `A` (`A = M_n(ℂ)`, `τ = Tr`: the gauge group `U(n)`),
and assume the linear input at the flat field: `Q` is onto from the axial fields, and the closed
axial fields with `Q h = 0` vanish. Then there is `ψ = (Z, λ)`, analytic at `0` with
`ψ 0 = (0, 0)`, such that for coarse data `b` near `0` (complex: `V = exp (i b)` in `G^c` near
`1`) the axial field `Z b` satisfies the constraint `G (Z b) = b` and is a critical point of the
holomorphic Wilson action on the constraint set, with Lagrange multiplier `λ b`; near
`(0, 0, 0)` these are the only constrained critical points. -/
theorem exists_backgroundField_of_linear [FiniteDimensional ℂ A] (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    (hG : G 0 = 0 ∧ AnalyticAt ℂ G 0 ∧
      ∀ h, HasDerivAt (fun t : ℝ ↦ G (t • h)) (linearAverageC L N h) 0)
    (hsurj : ∀ B : LatticeLink (ι → ZMod N) ι → A, ∃ h ∈ axialFields A L N o,
      linearAverageC L N h = B)
    (hker : ∀ h ∈ axialFields A L N o, (∀ p, curlC (Pi.single · 1) h p = 0) →
      linearAverageC L N h = 0 → h = 0) :
    ∃ ψ : (LatticeLink (ι → ZMod N) ι → A) →
        axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A),
      ψ 0 = (0, 0) ∧ AnalyticAt ℂ ψ 0 ∧
      (∀ᶠ b in 𝓝 0, axialConstraint A L N o G (ψ b).1 = b ∧
        fderiv ℂ (axialWilson A L N o τ) (ψ b).1 =
          (ψ b).2 ∘L fderiv ℂ (axialConstraint A L N o G) (ψ b).1) ∧
      ∀ᶠ p in 𝓝 ((0, (0, 0)) : (LatticeLink (ι → ZMod N) ι → A) ×
          (axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A))),
        (axialConstraint A L N o G p.2.1 = p.1 ∧ fderiv ℂ (axialWilson A L N o τ) p.2.1 =
          p.2.2 ∘L fderiv ℂ (axialConstraint A L N o G) p.2.1) ↔ ψ p.1 = p.2 := by
  have hsurj' : Function.Surjective (fderiv ℂ (axialConstraint A L N o G) 0) := fun B ↦ by
    obtain ⟨h, hh, hQ⟩ := hsurj B
    exact ⟨⟨h, hh⟩, by rw [fderiv_axialConstraint_zero_apply o hG.2.1 hG.2.2]; exact hQ⟩
  have h := AnalyticAt.exists_constrainedCritical (analyticAt_axialWilson (L := L) (N := N) o τ 0)
    (analyticAt_axialConstraint_zero o hG.2.1) (fderiv_axialWilson_zero o τ) hsurj'
    (axial_nondegenerate o τ hτ hpos hfaith hG.2.1 hG.2.2 hker)
  rw [axialConstraint_zero, hG.1] at h
  exact h

end Main

/-! ### The linear input from the abelian block average -/

section LinearInput

variable [Fintype ι] [DecidableEq ι] {L N : ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- **Real coordinates of the path sums**: for a real-linear functional `φ`, `φ` of the signed sum
of `h` along a path (`-i` times the sum of the step generators) is the abelian path sum of
`φ ∘ h`. -/
theorem map_neg_I_smul_sum_pathGens [AddCommGroup X] (e : ι → X) (φ : A →L[ℝ] ℝ)
    (h : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    φ (-(I • (pathGens e h x w).sum)) = Abelian.pathSum e (fun l ↦ φ (h l)) x w := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathGens_cons, List.sum_cons, smul_add, neg_add, map_add, ih, Abelian.pathSum_cons]
    congr 1
    obtain ⟨μ, _ | _⟩ := s <;>
      simp [stepGen, smul_smul, I_mul_I]

theorem map_linearAverageC (φ : A →L[ℝ] ℝ) (h : LatticeLink (ι → ZMod (L * N)) ι → A)
    (c : LatticeLink (ι → ZMod N) ι) :
    φ (linearAverageC L N h c) =
      Abelian.torusBlockAverage L N (fun l ↦ φ (h l)) c := by
  have hsplit : linearAverageC L N h c =
      ∑ t ∈ loopIndex L, loopWeight L t • -(I • (pathGens (Pi.single · 1) h
        (torusBlockCenter L N c.site) (blockLoopWord L c.dir t.2.1 t.2.2)).sum) +
      -(I • (pathGens (Pi.single · 1) h (torusBlockCenter L N c.site)
        (List.replicate L (c.dir, true))).sum) := by
    simp only [linearAverageC, smul_add, neg_add, Finset.smul_sum, Finset.sum_neg_distrib,
      smul_neg, smul_comm I, Complex.coe_smul]
  rw [hsplit, map_add, map_sum, Abelian.torusBlockAverage_apply, Abelian.blockAverage,
    map_neg_I_smul_sum_pathGens]
  congr 1
  simp only [map_smul, map_neg_I_smul_sum_pathGens, smul_eq_mul, loopIndex, Finset.sum_sigma,
    Finset.sum_product, loopWeight, Finset.mul_sum, mul_assoc]

variable (L N) in
/-- **The face field** of a coarse field `B` with values in `A`: `B (z, μ)` on the links leaving
the block `z` across its face along `μ`, `0` elsewhere (`Abelian.faceField` in each real
coordinate). -/
noncomputable def faceFieldC (B : LatticeLink (ι → ZMod N) ι → A) :
    LatticeLink (ι → ZMod (L * N)) ι → A :=
  fun l ↦ if torusBlockOffset L N l.site l.dir = (L : ℤ) - (L / 2 : ℕ) - 1 then
    B ⟨torusBlockIndex L N l.site, l.dir⟩ else 0

omit [Fintype ι] [DecidableEq ι] in
theorem map_faceFieldC (φ : A →L[ℝ] ℝ) (B : LatticeLink (ι → ZMod N) ι → A) :
    (fun l ↦ φ (faceFieldC L N B l)) = Abelian.faceField L N (fun c ↦ φ (B c)) := by
  funext l
  rw [Abelian.faceField_apply, faceFieldC]
  split_ifs <;> simp

omit [Fintype ι] in
theorem faceFieldC_mem_axialFields [NeZero L] [NeZero N] (o : List ι)
    (B : LatticeLink (ι → ZMod N) ι → A) :
    faceFieldC L N B ∈ axialFields A L N o := fun l ⟨x, hx⟩ ↦ by
  have := Abelian.torusBlockOffset_site_add_one_lt hx
  rw [faceFieldC, ite_eq_right_iff.2 fun h ↦ absurd h (by omega)]

/-- **The face field is a right inverse of the linearised block average**, `Q (face B) = B`: the
abelian `Abelian.torusBlockAverage_faceField` in every real coordinate. -/
theorem linearAverageC_faceFieldC [NeZero L] [NeZero N] (B : LatticeLink (ι → ZMod N) ι → A) :
    linearAverageC L N (faceFieldC L N B) = B := by
  funext c
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_)
  rw [map_sub, map_linearAverageC, map_faceFieldC, Abelian.torusBlockAverage_faceField,
    sub_self]

end LinearInput

section LinearKernel

variable [Fintype ι] [LinearOrder ι] {L N : ℕ}

omit [Fintype ι] in
theorem map_curlC [AddCommGroup X] (e : ι → X) (φ : A →L[ℝ] ℝ)
    (h : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    φ (curlC e h p) = Abelian.curl e (fun l ↦ φ (h l)) p := by
  rw [curlC_eq_pathGens, map_neg_I_smul_sum_pathGens, Abelian.curl_apply]
  have h₁ : p.site + e p.dir1 + e p.dir2 - e p.dir1 = p.site + e p.dir2 := by abel
  have h₂ : p.site + e p.dir2 - e p.dir2 = p.site := by abel
  simp [plaquetteWord, Abelian.pathSum_cons, stepTarget, h₁, h₂]
  ring

/-- **The closed axial fields in `ker Q` vanish**: the abelian `Abelian.eq_zero_of_curl_eq_zero`
in every real coordinate. -/
theorem eq_zero_of_curlC_eq_zero [NeZero L] [NeZero N] {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {h : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hh : h ∈ axialFields A L N o) (hcurl : ∀ p, curlC (Pi.single · 1) h p = 0)
    (hQ : linearAverageC L N h = 0) : h = 0 := by
  funext l
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
  have h₀ := Abelian.eq_zero_of_curl_eq_zero ho ho' (A := fun l ↦ φ (h l)) ?_
    (fun x l hl ↦ by rw [hh l ⟨x, hl⟩, map_zero]) ?_
  · exact congrFun h₀ l
  · funext p
    rw [← map_curlC, hcurl p, map_zero, Pi.zero_apply]
  · funext c
    rw [← map_linearAverageC, hQ, Pi.zero_apply, map_zero, Pi.zero_apply]

end LinearKernel

/-! ### The real structure: adjoint fields -/

section Adjoint

variable [AddCommGroup X] (e : ι → X)

/-- **The transports of the adjoint field**: `U_{Z⋆}(w) = (U_Z(w)⁻¹)⋆`, the real structure
`u ↦ (u⁻¹)⋆` of `G^c` whose fixed points are the unitaries. -/
theorem coe_pathHolonomy_expField_star (Z : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) :
    ((pathHolonomy e (expField fun l ↦ star (Z l)) x w : Aˣ) : A) =
      star (((pathHolonomy e (expField Z) x w)⁻¹ : Aˣ) : A) := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathHolonomy_cons, pathHolonomy_cons, Units.val_mul, ih, mul_inv_rev, Units.val_mul,
      star_mul]
    congr 1
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTransport, Bool.false_eq_true, ↓reduceIte, coe_expField_inv, inv_inv,
        coe_expField, star_exp, star_smul, Complex.star_def, conj_I, neg_smul]
    · simp only [stepTransport, ↓reduceIte, coe_expField, coe_expField_inv, star_exp, star_neg,
        star_smul, Complex.star_def, conj_I, neg_smul, neg_neg]

/-- The holonomy of a plaquette of the adjoint field. -/
theorem coe_plaquetteHolonomy_expField_star [LinearOrder ι] (Z : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) :
    ((plaquetteHolonomy e (expField fun l ↦ star (Z l)) p : Aˣ) : A) =
      star (((plaquetteHolonomy e (expField Z) p)⁻¹ : Aˣ) : A) := by
  rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy,
    coe_pathHolonomy_expField_star]

theorem coe_plaquetteHolonomy_expField_star_inv [LinearOrder ι] (Z : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) :
    (((plaquetteHolonomy e (expField fun l ↦ star (Z l)) p)⁻¹ : Aˣ) : A) =
      star ((plaquetteHolonomy e (expField Z) p : Aˣ) : A) := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [coe_plaquetteHolonomy_expField_star, ← star_mul, Units.mul_inv, star_one]

/-- **The holomorphic Wilson action is real** on the real structure: `f (Z⋆) = conj (f Z)`, for a
trace with `τ (a⋆) = conj (τ a)`. -/
theorem wilsonActionC_star [Fintype X] [Fintype ι] [LinearOrder ι] (τ : A →L[ℂ] ℂ)
    (hτstar : ∀ a, τ (star a) = conj (τ a)) (Z : LatticeLink X ι → A) :
    wilsonActionC e τ (1 : LatticeLink X ι → unitary A) (fun l ↦ star (Z l)) =
      conj (wilsonActionC e τ (1 : LatticeLink X ι → unitary A) Z) := by
  have h1 : τ 1 = conj (τ 1) := by rw [← hτstar, star_one]
  simp only [wilsonActionC_one, coe_plaquetteHolonomy_expField_star,
    coe_plaquetteHolonomy_expField_star_inv, hτstar, map_sum, map_sub, map_div₀, map_add,
    map_ofNat]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← h1, add_comm]

section AdjointLog

variable [Finite X]

theorem tendsto_pathHolonomy_expField_zero [Finite ι] (x : X) (w : List (ι × Bool)) :
    Tendsto (fun Z : LatticeLink X ι → A ↦ ((pathHolonomy e (expField Z) x w : Aˣ) : A))
      (𝓝 0) (𝓝 1) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite ι
  have := (analyticAt_pathHolonomy_expField e x w (0 : LatticeLink X ι → A)).continuousAt.tendsto
  simpa using this

theorem tendsto_pathHolonomy_expField_inv_zero [Finite ι] (x : X) (w : List (ι × Bool)) :
    Tendsto (fun Z : LatticeLink X ι → A ↦ (((pathHolonomy e (expField Z) x w)⁻¹ : Aˣ) : A))
      (𝓝 0) (𝓝 1) := by
  simp only [← pathHolonomy_invRev]
  exact tendsto_pathHolonomy_expField_zero e _ _

/-- **The logarithm of a transport of the adjoint field** near the flat field:
`log U_{Z⋆}(w) = -(log U_Z(w))⋆`. -/
theorem eventually_localLog_pathHolonomy_expField_star [Finite ι] (x : X)
    (w : List (ι × Bool)) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      localLog ℂ A ((pathHolonomy e (expField fun l ↦ star (Z l)) x w : Aˣ) : A) =
        -star (localLog ℂ A ((pathHolonomy e (expField Z) x w : Aˣ) : A)) := by
  filter_upwards [(tendsto_pathHolonomy_expField_zero e x w).eventually
      (eventually_localLog_inv ℂ A),
    (tendsto_pathHolonomy_expField_inv_zero e x w).eventually (eventually_localLog_star ℂ A)]
    with Z h₁ h₂
  rw [coe_pathHolonomy_expField_star, h₂, h₁ _ rfl, star_neg]

variable [Fintype ι] [DecidableEq ι]

/-- The analytic generator of the adjoint field: `Y(Z⋆) = -Y(Z)⋆` near the flat field. -/
theorem eventually_averageLogC_star (L : ℕ) (y : X) (μ : ι) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      averageLogC e L (fun l ↦ star (Z l)) y μ = -star (averageLogC e L Z y μ) := by
  filter_upwards [(loopIndex (ι := ι) L).eventually_all.2 fun t _ ↦
    eventually_localLog_pathHolonomy_expField_star e y (blockLoopWord L μ t.2.1 t.2.2)] with Z h
  simp only [averageLogC, star_sum, star_smul, Complex.star_def, Complex.conj_ofReal,
    ← Finset.sum_neg_distrib, ← smul_neg]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [h t ht]

/-- **The analytic average of the adjoint field** is the real structure of the average:
`M(Z⋆) = (M(Z)⁻¹)⋆` near the flat field. -/
theorem eventually_blockAverageC_star (L : ℕ) (y : X) (μ : ι) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      blockAverageC e L (fun l ↦ star (Z l)) y μ =
        star (((expUnit (averageLogC e L Z y μ) *
          pathHolonomy e (expField Z) y (List.replicate L (μ, true)))⁻¹ : Aˣ) : A) := by
  filter_upwards [eventually_averageLogC_star e L y μ] with Z h
  rw [blockAverageC, h, coe_pathHolonomy_expField_star, mul_inv_rev, Units.val_mul, star_mul,
    coe_expUnit_inv, star_exp, star_neg]

variable {L N : ℕ}

omit [Finite X] in
/-- **The constraint of the adjoint field** near the flat field: `-i log M(Z⋆) = (-i log M(Z))⋆`.
-/
theorem eventually_coarseLogC_star [NeZero L] [NeZero N] :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      coarseLogC L N (fun l ↦ star (Z l)) = fun c ↦ star (coarseLogC L N Z c) := by
  have hc (c : LatticeLink (ι → ZMod N) ι) : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      coarseLogC L N (fun l ↦ star (Z l)) c = star (coarseLogC L N Z c) := by
    set y := torusBlockCenter L N c.site
    set μ := c.dir
    have hM : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        blockAverageC (Pi.single · 1) L Z y μ) (𝓝 0) (𝓝 1) := by
      have := (analyticAt_blockAverageC_zero (A := A) (Pi.single · 1) L y μ).continuousAt.tendsto
      simpa using this
    have hY : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        NormedSpace.exp (-averageLogC (Pi.single · 1) L Z y μ)) (𝓝 0) (𝓝 1) := by
      have h := (analyticAt_averageLogC_zero (A := A) (Pi.single · 1) L y μ).continuousAt.tendsto
      have h' := (continuous_exp_cstar (A := A)).continuousAt.tendsto.comp h.neg
      simpa [Function.comp_def] using h'
    have hMinv : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        (((expUnit (averageLogC (Pi.single · 1) L Z y μ) *
          pathHolonomy (Pi.single · 1) (expField Z) y (List.replicate L (μ, true)))⁻¹ : Aˣ) : A))
        (𝓝 0) (𝓝 1) := by
      simp only [mul_inv_rev, Units.val_mul, coe_expUnit_inv]
      simpa using (tendsto_pathHolonomy_expField_inv_zero (Pi.single · 1) y
        (List.replicate L (μ, true))).mul hY
    filter_upwards [eventually_blockAverageC_star (A := A) (Pi.single · 1) L y μ,
      hM.eventually (eventually_localLog_inv ℂ A),
      hMinv.eventually (eventually_localLog_star ℂ A)] with Z h₀ h₁ h₂
    simp only [coarseLogC]
    rw [h₀, h₂, h₁ _ (by simp [blockAverageC])]
    simp only [star_neg, star_smul, Complex.star_def, conj_I, smul_neg, neg_smul, neg_neg, y, μ]
  filter_upwards [Filter.eventually_all.2 hc] with Z hZ
  funext c
  exact hZ c

end AdjointLog

end Adjoint

/-! ### Real data give Hermitian background fields -/

section RealData

variable {Y : Type*}

/-- The adjoint of a field, a real continuous linear map. -/
noncomputable def fieldStar : (Y → A) →L[ℝ] (Y → A) where
  toFun Z := fun l ↦ star (Z l)
  map_add' Z W := by funext l; simp [star_add]
  map_smul' r Z := by
    funext l
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal, Complex.coe_smul]
  cont := continuous_pi fun l ↦ continuous_star.comp (continuous_apply l)

@[simp]
theorem fieldStar_apply (Z : Y → A) (l : Y) : fieldStar Z l = star (Z l) :=
  rfl

theorem fieldStar_fieldStar (Z : Y → A) : fieldStar (fieldStar Z) = Z := by
  funext l
  simp

theorem fieldStar_smul (c : ℂ) (Z : Y → A) : fieldStar (c • Z) = conj c • fieldStar Z := by
  funext l
  simp [star_smul]

/-- The conjugate `v ↦ conj (m v⋆)` of a complex linear functional `m` on the fields. -/
noncomputable def conjDual [Fintype Y] (m : StrongDual ℂ (Y → A)) : StrongDual ℂ (Y → A) where
  toFun v := conj (m (fieldStar v))
  map_add' v w := by simp [map_add]
  map_smul' c v := by simp [fieldStar_smul, map_smul]
  cont := Complex.continuous_conj.comp (m.continuous.comp fieldStar.continuous)

@[simp]
theorem conjDual_apply [Fintype Y] (m : StrongDual ℂ (Y → A)) (v : Y → A) :
    conjDual m v = conj (m (fieldStar v)) :=
  rfl

theorem norm_fieldStar [Fintype Y] (v : Y → A) : ‖fieldStar v‖ = ‖v‖ := by
  simp only [Pi.norm_def, fieldStar_apply, nnnorm_star]

theorem conjDual_sub [Fintype Y] (m m' : StrongDual ℂ (Y → A)) :
    conjDual (m - m') = conjDual m - conjDual m' := by
  ext v
  simp

theorem norm_conjDual_le [Fintype Y] (m : StrongDual ℂ (Y → A)) : ‖conjDual m‖ ≤ ‖m‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
    rw [conjDual_apply, Complex.norm_conj, ← norm_fieldStar v]
    exact m.le_opNorm _

theorem continuous_conjDual [Fintype Y] : Continuous (conjDual (A := A) (Y := Y)) :=
  continuous_iff_continuousAt.2 fun m₀ ↦ by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 tendsto_id)
    rw [← conjDual_sub]
    exact norm_conjDual_le _

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

variable (o) in
/-- The adjoint on the axial fields, a real continuous linear map. -/
noncomputable def axialStar : axialFields A L N o →L[ℝ] axialFields A L N o where
  toFun Z := ⟨fieldStar (Z : LatticeLink (ι → ZMod (L * N)) ι → A), star_mem_axialFields o Z.2⟩
  map_add' _ _ := Subtype.ext (map_add fieldStar _ _)
  map_smul' r _ := Subtype.ext (map_smul fieldStar r _)
  cont := continuous_induced_rng.2 (fieldStar.continuous.comp continuous_subtype_val)

omit [Fintype ι] [NeZero L] [NeZero N] in
@[simp]
theorem coe_axialStar (Z : axialFields A L N o) :
    ((axialStar o Z : axialFields A L N o) : LatticeLink (ι → ZMod (L * N)) ι → A) =
      fieldStar (Z : LatticeLink (ι → ZMod (L * N)) ι → A) :=
  rfl

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem axialStar_axialStar (Z : axialFields A L N o) : axialStar o (axialStar o Z) = Z :=
  Subtype.ext (fieldStar_fieldStar _)

omit [Fintype ι] [NeZero L] [NeZero N] in
@[simp]
theorem axialStar_zero : axialStar o (0 : axialFields A L N o) = 0 :=
  map_zero _

@[simp]
theorem conjDual_zero [Fintype Y] : conjDual (0 : StrongDual ℂ (Y → A)) = 0 := by
  ext v
  simp

/-- The holomorphic Wilson action on the axial fields is real on the adjoint. -/
theorem axialWilson_axialStar (τ : A →L[ℂ] ℂ) (hτstar : ∀ a, τ (star a) = conj (τ a))
    (Z : axialFields A L N o) :
    axialWilson A L N o τ (axialStar o Z) = conj (axialWilson A L N o τ Z) :=
  wilsonActionC_star _ τ hτstar _

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- The constraint of the adjoint axial field near the flat field, for a constraint `G` that
commutes with the adjoint near `0` (`eventually_coarseLogC_star`,
`eventually_barycentricCoarseLogC_star`). -/
theorem eventually_axialConstraint_axialStar
    {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → LatticeLink (ι → ZMod N) ι → A}
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c)) :
    ∀ᶠ Z in 𝓝 (0 : axialFields A L N o),
      axialConstraint A L N o G (axialStar o Z) = fieldStar (axialConstraint A L N o G Z) := by
  have h := (axialFields A L N o).subtypeL.continuous.tendsto 0
  rw [map_zero] at h
  filter_upwards [h.eventually hGs] with Z hZ
  exact hZ

section Hermitian

variable (τ : A →L[ℂ] ℂ)

/-- **The background field of real data is Hermitian.** Let `ψ = (Z, λ)`, continuous at `0` with
`ψ 0 = (0, 0)`, parametrise the constrained critical points near `(0, 0, 0)` (the clauses of
`exists_backgroundField_of_linear`) of a constraint `G` analytic at `0` that commutes with the
adjoint near `0`, for a trace with `τ (a⋆) = conj (τ a)`. Then for Hermitian coarse data `b` near
`0` (`V = exp (i b)` unitary) the background field `Z b` is Hermitian (`exp (i Z b)` is unitary)
and the multiplier is real (`conjDual (λ b) = λ b`): the adjoint maps the constrained critical
points with data `b` to those with data `b⋆`, and near the flat field the constrained critical
point is unique. -/
theorem eventually_axialStar_backgroundField (hτstar : ∀ a, τ (star a) = conj (τ a))
    {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → LatticeLink (ι → ZMod N) ι → A}
    (hGa : AnalyticAt ℂ G 0)
    (hGs : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      G (fun l ↦ star (Z l)) = fun c ↦ star (G Z c))
    {ψ : (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}
    (h0 : ψ 0 = (0, 0)) (hc : ContinuousAt ψ 0)
    (heq : ∀ᶠ b in 𝓝 0, axialConstraint A L N o G (ψ b).1 = b ∧
      fderiv ℂ (axialWilson A L N o τ) (ψ b).1 =
        (ψ b).2 ∘L fderiv ℂ (axialConstraint A L N o G) (ψ b).1)
    (huniq : ∀ᶠ p in 𝓝 ((0, (0, 0)) : (LatticeLink (ι → ZMod N) ι → A) ×
        (axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A))),
      (axialConstraint A L N o G p.2.1 = p.1 ∧ fderiv ℂ (axialWilson A L N o τ) p.2.1 =
        p.2.2 ∘L fderiv ℂ (axialConstraint A L N o G) p.2.1) ↔ ψ p.1 = p.2) :
    ∀ᶠ b in 𝓝 0, fieldStar b = b →
      axialStar o (ψ b).1 = (ψ b).1 ∧ conjDual (ψ b).2 = (ψ b).2 := by
  set S : (LatticeLink (ι → ZMod N) ι → A) → (LatticeLink (ι → ZMod N) ι → A) ×
      (axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)) :=
    fun b ↦ (b, (axialStar o (ψ b).1, conjDual (ψ b).2)) with hS
  have hSt : Tendsto S (𝓝 0) (𝓝 (0, (0, 0))) := by
    have h₁ : Tendsto (fun b ↦ (ψ b).1) (𝓝 0) (𝓝 0) := by
      have := (continuous_fst.continuousAt (x := ψ 0)).comp hc
      simpa [ContinuousAt, Function.comp_def, h0] using this
    have h₂ : Tendsto (fun b ↦ (ψ b).2) (𝓝 0) (𝓝 0) := by
      have := (continuous_snd.continuousAt (x := ψ 0)).comp hc
      simpa [ContinuousAt, Function.comp_def, h0] using this
    have h₃ := ((axialStar o).continuous.tendsto 0).comp h₁
    have h₄ := (continuous_conjDual.tendsto 0).comp h₂
    rw [axialStar_zero] at h₃
    rw [conjDual_zero] at h₄
    exact tendsto_id.prodMk_nhds (h₃.prodMk_nhds h₄)
  have hZ0 : Tendsto (fun b ↦ (ψ b).1) (𝓝 0) (𝓝 0) := by
    have := (continuous_fst.continuousAt (x := ψ 0)).comp hc
    simpa [ContinuousAt, Function.comp_def, h0] using this
  have hg : ∀ᶠ Z in 𝓝 (0 : axialFields A L N o), ∀ᶠ W in 𝓝 Z,
      axialConstraint A L N o G (axialStar o W) = fieldStar (axialConstraint A L N o G W) :=
    (eventually_axialConstraint_axialStar hGs).eventually_nhds
  have hga : ∀ᶠ Z in 𝓝 (0 : axialFields A L N o),
      AnalyticAt ℂ (axialConstraint A L N o G) Z :=
    (analyticAt_axialConstraint_zero o hGa).eventually_analyticAt
  have hga' : ∀ᶠ Z in 𝓝 (0 : axialFields A L N o),
      AnalyticAt ℂ (axialConstraint A L N o G) (axialStar o Z) := by
    have h := (axialStar (A := A) (L := L) (N := N) o).continuous.tendsto 0
    rw [axialStar_zero] at h
    exact h.eventually hga
  filter_upwards [hSt.eventually huniq, heq, hZ0.eventually (hg.and (hga.and hga'))]
    with b hu hb hgb
  intro hbs
  obtain ⟨hgZ, hgA, hgA'⟩ := hgb
  set Z := (ψ b).1 with hZ
  set m := (ψ b).2 with hm
  have hgZ' := hgZ.self_of_nhds
  have hsol : ψ b = (axialStar o Z, conjDual m) := by
    refine hu.1 ⟨?_, ?_⟩
    · change axialConstraint A L N o G (axialStar o Z) = b
      rw [hgZ', hb.1, hbs]
    · change fderiv ℂ (axialWilson A L N o τ) (axialStar o Z) =
        conjDual m ∘L fderiv ℂ (axialConstraint A L N o G) (axialStar o Z)
      ext1 Y'
      obtain ⟨Y, rfl⟩ : ∃ Y, axialStar o Y = Y' := ⟨axialStar o Y', axialStar_axialStar Y'⟩
      have hf : fderiv ℂ (axialWilson A L N o τ) (axialStar o Z) (axialStar o Y) =
          conj (fderiv ℂ (axialWilson A L N o τ) Z Y) := by
        have h := fderiv_apply_map_of_eventually_eq_real (axialStar o)
          (Complex.conjCLE : ℂ →L[ℝ] ℂ)
          (analyticAt_axialWilson (L := L) (N := N) o τ Z).differentiableAt
          (analyticAt_axialWilson (L := L) (N := N) o τ _).differentiableAt
          (Eventually.of_forall fun W ↦ by
            simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
            exact axialWilson_axialStar τ hτstar W) Y
        simpa using h
      have hgd : fderiv ℂ (axialConstraint A L N o G) (axialStar o Z) (axialStar o Y) =
          fieldStar (fderiv ℂ (axialConstraint A L N o G) Z Y) :=
        fderiv_apply_map_of_eventually_eq_real (axialStar o) fieldStar hgA.differentiableAt
          hgA'.differentiableAt (hgZ.mono fun W hW ↦ by exact hW) Y
      rw [ContinuousLinearMap.comp_apply, hf, hgd, conjDual_apply, fieldStar_fieldStar,
        hb.2]
      rfl
  rw [Prod.ext_iff] at hsol
  exact ⟨hsol.1.symm, hsol.2.symm⟩

end Hermitian

end RealData

/-! ### Covariance under constant gauge transformations -/

section Covariance

variable {Y : Type*}

/-- Conjugation of a field by a unit `g` (a constant gauge transformation of `G^c`):
`Z ↦ g Z g⁻¹`, a complex continuous linear map. -/
noncomputable def fieldConj (g : Aˣ) : (Y → A) →L[ℂ] (Y → A) where
  toFun Z := fun l ↦ (g : A) * Z l * ↑g⁻¹
  map_add' _ _ := by funext l; simp [mul_add, add_mul]
  map_smul' _ _ := by funext l; simp
  cont := continuous_pi fun l ↦ (continuous_const.mul (continuous_apply l)).mul continuous_const

@[simp]
theorem fieldConj_apply (g : Aˣ) (Z : Y → A) (l : Y) : fieldConj g Z l = g * Z l * ↑g⁻¹ :=
  rfl

theorem fieldConj_inv_fieldConj (g : Aˣ) (Z : Y → A) : fieldConj g⁻¹ (fieldConj g Z) = Z := by
  funext l
  simp [mul_assoc]

theorem fieldConj_fieldConj_inv (g : Aˣ) (Z : Y → A) : fieldConj g (fieldConj g⁻¹ Z) = Z := by
  simpa using fieldConj_inv_fieldConj g⁻¹ Z

/-- **The exponential field of a conjugated field** is the constant gauge transform:
`exp (i g Z g⁻¹) = g exp (i Z) g⁻¹`. -/
theorem expField_fieldConj [AddCommGroup X] (e : ι → X) (g : Aˣ) (Z : LatticeLink X ι → A) :
    expField (fieldConj g Z) =
      gaugeTransform LatticeLink.site (LatticeLink.target e) (fun _ ↦ g) (expField Z) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  funext l
  ext
  rw [coe_expField, gaugeTransform_apply, Units.val_mul, Units.val_mul, coe_expField,
    fieldConj_apply, ← exp_units_conj, mul_smul_comm, smul_mul_assoc]

theorem coe_pathHolonomy_expField_fieldConj [AddCommGroup X] (e : ι → X) (g : Aˣ)
    (Z : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    ((pathHolonomy e (expField (fieldConj g Z)) x w : Aˣ) : A) =
      g * ((pathHolonomy e (expField Z) x w : Aˣ) : A) * ↑g⁻¹ := by
  rw [expField_fieldConj e, pathHolonomy_gaugeTransform]
  simp

/-- **The holomorphic Wilson action is invariant under constant gauge transformations.** -/
theorem wilsonActionC_fieldConj [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι]
    (e : ι → X) (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (g : Aˣ)
    (Z : LatticeLink X ι → A) :
    wilsonActionC e τ (1 : LatticeLink X ι → unitary A) (fieldConj g Z) =
      wilsonActionC e τ (1 : LatticeLink X ι → unitary A) Z := by
  have hc (h : A) : τ (g * (h * ↑g⁻¹)) = τ h := by
    rw [hτ, mul_assoc, Units.inv_mul, mul_one]
  simp only [wilsonActionC_one, expField_fieldConj e, plaquetteHolonomy_gaugeTransform,
    mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, hc]

section Log

variable [AddCommGroup X] [Finite X] (e : ι → X)

theorem eventually_localLog_pathHolonomy_expField_fieldConj [Finite ι] (g : Aˣ) (x : X)
    (w : List (ι × Bool)) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      localLog ℂ A ((pathHolonomy e (expField (fieldConj g Z)) x w : Aˣ) : A) =
        g * localLog ℂ A ((pathHolonomy e (expField Z) x w : Aˣ) : A) * ↑g⁻¹ := by
  filter_upwards [(tendsto_pathHolonomy_expField_zero e x w).eventually
    (eventually_localLog_units_conj ℂ A g)] with Z h
  rw [coe_pathHolonomy_expField_fieldConj, h]

variable [Fintype ι] [DecidableEq ι]

theorem eventually_averageLogC_fieldConj (L : ℕ) (g : Aˣ) (y : X) (μ : ι) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      averageLogC e L (fieldConj g Z) y μ = g * averageLogC e L Z y μ * ↑g⁻¹ := by
  filter_upwards [(loopIndex (ι := ι) L).eventually_all.2 fun t _ ↦
    eventually_localLog_pathHolonomy_expField_fieldConj e g y (blockLoopWord L μ t.2.1 t.2.2)]
    with Z h
  simp only [averageLogC, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_congr rfl fun t ht ↦ by rw [h t ht]

/-- **Covariance of the analytic average** under constant gauge transformations:
`M(g U g⁻¹) = g M(U) g⁻¹` near the flat field. -/
theorem eventually_blockAverageC_fieldConj (L : ℕ) (g : Aˣ) (y : X) (μ : ι) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      blockAverageC e L (fieldConj g Z) y μ = g * blockAverageC e L Z y μ * ↑g⁻¹ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  filter_upwards [eventually_averageLogC_fieldConj e L g y μ] with Z h
  rw [blockAverageC, blockAverageC, h, exp_units_conj, coe_pathHolonomy_expField_fieldConj]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

variable {L N : ℕ}

omit [Finite X] in
/-- **Covariance of the constraint** under constant gauge transformations near the flat field:
`-i log M(g U g⁻¹) = g (-i log M(U)) g⁻¹`. -/
theorem eventually_coarseLogC_fieldConj [NeZero L] [NeZero N] (g : Aˣ) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      coarseLogC L N (fieldConj g Z) = fieldConj g (coarseLogC L N Z) := by
  have hc (c : LatticeLink (ι → ZMod N) ι) : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      coarseLogC L N (fieldConj g Z) c = fieldConj g (coarseLogC L N Z) c := by
    have hM : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        blockAverageC (Pi.single · 1) L Z (torusBlockCenter L N c.site) c.dir) (𝓝 0) (𝓝 1) := by
      simpa using (analyticAt_blockAverageC_zero (A := A) (Pi.single · 1) L
        (torusBlockCenter L N c.site) c.dir).continuousAt.tendsto
    filter_upwards [eventually_blockAverageC_fieldConj (Pi.single · 1) L g
      (torusBlockCenter L N c.site) c.dir, hM.eventually (eventually_localLog_units_conj ℂ A g)]
      with Z h₀ h₁
    simp only [coarseLogC, fieldConj_apply]
    rw [h₀, h₁]
    simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc]
  filter_upwards [Filter.eventually_all.2 hc] with Z hZ
  funext c
  exact hZ c

end Log

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem fieldConj_mem_axialFields (g : Aˣ) {Z : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hZ : Z ∈ axialFields A L N o) : fieldConj g Z ∈ axialFields A L N o :=
  fun l hl ↦ by simp [hZ l hl]

variable (o) in
/-- A constant gauge transformation on the axial fields (it preserves the axial gauge). -/
noncomputable def axialConj (g : Aˣ) : axialFields A L N o →L[ℂ] axialFields A L N o :=
  (fieldConj g ∘L (axialFields A L N o).subtypeL).codRestrict (axialFields A L N o)
    fun Z ↦ fieldConj_mem_axialFields g Z.2

omit [Fintype ι] [NeZero L] [NeZero N] in
@[simp]
theorem coe_axialConj (g : Aˣ) (Z : axialFields A L N o) :
    ((axialConj o g Z : axialFields A L N o) : LatticeLink (ι → ZMod (L * N)) ι → A) =
      fieldConj g (Z : LatticeLink (ι → ZMod (L * N)) ι → A) :=
  rfl

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem axialConj_inv_axialConj (g : Aˣ) (Z : axialFields A L N o) :
    axialConj o g⁻¹ (axialConj o g Z) = Z :=
  Subtype.ext (fieldConj_inv_fieldConj g _)

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem axialConj_axialConj_inv (g : Aˣ) (Z : axialFields A L N o) :
    axialConj o g (axialConj o g⁻¹ Z) = Z :=
  Subtype.ext (fieldConj_fieldConj_inv g _)

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- The constraint of the conjugate axial field near the flat field, for a constraint `G`
covariant near `0` (`eventually_coarseLogC_fieldConj`,
`eventually_barycentricCoarseLogC_fieldConj`). -/
theorem eventually_axialConstraint_axialConj (g : Aˣ)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → LatticeLink (ι → ZMod N) ι → A}
    (hGc : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      G (fieldConj g Z) = fieldConj g (G Z)) :
    ∀ᶠ Z in 𝓝 (0 : axialFields A L N o),
      axialConstraint A L N o G (axialConj o g Z) = fieldConj g (axialConstraint A L N o G Z) := by
  have h := (axialFields A L N o).subtypeL.continuous.tendsto 0
  rw [map_zero] at h
  filter_upwards [h.eventually hGc] with Z hZ
  exact hZ

variable (τ : A →L[ℂ] ℂ)

theorem axialWilson_axialConj (hτ : ∀ a b, τ (a * b) = τ (b * a)) (g : Aˣ)
    (Z : axialFields A L N o) :
    axialWilson A L N o τ (axialConj o g Z) = axialWilson A L N o τ Z := by
  rw [axialWilson, axialWilson, coe_axialConj]
  exact wilsonActionC_fieldConj _ τ hτ g _

/-- **Covariance of the background field under constant gauge transformations** (CMP 102,
(181), for a constant `v = g`). Let `ψ = (Z, λ)`, continuous at `0` with `ψ 0 = (0, 0)`,
parametrise the constrained critical points near `(0, 0, 0)` (the clauses of
`exists_backgroundField_of_linear`) of a constraint `G` analytic at `0` and covariant under `g`
near `0`, for a trace `τ`. Then for the unit `g` and coarse data `b` near `0`,
`Z (g b g⁻¹) = g Z(b) g⁻¹` and `λ (g b g⁻¹) = λ(b) ∘ (g⁻¹ · g)`: conjugation maps the
constrained critical points with data `b` to those with data `g b g⁻¹`, and near the flat field
the constrained critical point is unique. -/
theorem eventually_axialConj_backgroundField (hτ : ∀ a b, τ (a * b) = τ (b * a)) (g : Aˣ)
    {G : (LatticeLink (ι → ZMod (L * N)) ι → A) → LatticeLink (ι → ZMod N) ι → A}
    (hGa : AnalyticAt ℂ G 0)
    (hGc : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      G (fieldConj g Z) = fieldConj g (G Z))
    {ψ : (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}
    (h0 : ψ 0 = (0, 0)) (hc : ContinuousAt ψ 0)
    (heq : ∀ᶠ b in 𝓝 0, axialConstraint A L N o G (ψ b).1 = b ∧
      fderiv ℂ (axialWilson A L N o τ) (ψ b).1 =
        (ψ b).2 ∘L fderiv ℂ (axialConstraint A L N o G) (ψ b).1)
    (huniq : ∀ᶠ p in 𝓝 ((0, (0, 0)) : (LatticeLink (ι → ZMod N) ι → A) ×
        (axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A))),
      (axialConstraint A L N o G p.2.1 = p.1 ∧ fderiv ℂ (axialWilson A L N o τ) p.2.1 =
        p.2.2 ∘L fderiv ℂ (axialConstraint A L N o G) p.2.1) ↔ ψ p.1 = p.2) :
    ∀ᶠ b in 𝓝 0, ψ (fieldConj g b) = (axialConj o g (ψ b).1, (ψ b).2 ∘L fieldConj g⁻¹) := by
  set S : (LatticeLink (ι → ZMod N) ι → A) → (LatticeLink (ι → ZMod N) ι → A) ×
      (axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)) :=
    fun b ↦ (fieldConj g b, (axialConj o g (ψ b).1, (ψ b).2 ∘L fieldConj g⁻¹)) with hS
  have h₁ : Tendsto (fun b ↦ (ψ b).1) (𝓝 0) (𝓝 0) := by
    have := (continuous_fst.continuousAt (x := ψ 0)).comp hc
    simpa [ContinuousAt, Function.comp_def, h0] using this
  have h₂ : Tendsto (fun b ↦ (ψ b).2) (𝓝 0) (𝓝 0) := by
    have := (continuous_snd.continuousAt (x := ψ 0)).comp hc
    simpa [ContinuousAt, Function.comp_def, h0] using this
  have hSt : Tendsto S (𝓝 0) (𝓝 (0, (0, 0))) := by
    have h₀ := (fieldConj (A := A) (Y := LatticeLink (ι → ZMod N) ι) g).continuous.tendsto 0
    have h₃ := ((axialConj o g).continuous.tendsto 0).comp h₁
    have h₄ : Tendsto (fun b ↦ (ψ b).2 ∘L fieldConj (Y := LatticeLink (ι → ZMod N) ι) g⁻¹)
        (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun m : StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A) ↦
          m ∘L fieldConj g⁻¹ :=
        continuous_id.clm_comp continuous_const
      simpa [Function.comp_def] using (hc.tendsto 0).comp h₂
    simp only [map_zero] at h₀ h₃
    exact h₀.prodMk_nhds (h₃.prodMk_nhds h₄)
  have hg : ∀ᶠ Z in 𝓝 (0 : axialFields A L N o), ∀ᶠ W in 𝓝 Z,
      axialConstraint A L N o G (axialConj o g W) = fieldConj g (axialConstraint A L N o G W) :=
    (eventually_axialConstraint_axialConj g hGc).eventually_nhds
  have hga : ∀ᶠ Z in 𝓝 (0 : axialFields A L N o),
      AnalyticAt ℂ (axialConstraint A L N o G) Z :=
    (analyticAt_axialConstraint_zero o hGa).eventually_analyticAt
  have hga' : ∀ᶠ Z in 𝓝 (0 : axialFields A L N o),
      AnalyticAt ℂ (axialConstraint A L N o G) (axialConj o g Z) := by
    have h := (axialConj (A := A) (L := L) (N := N) o g).continuous.tendsto 0
    rw [map_zero] at h
    exact h.eventually hga
  filter_upwards [hSt.eventually huniq, heq, h₁.eventually (hg.and (hga.and hga'))]
    with b hu hb hgb
  obtain ⟨hgZ, hgA, hgA'⟩ := hgb
  refine hu.1 ⟨?_, ?_⟩
  · change axialConstraint A L N o G (axialConj o g (ψ b).1) = fieldConj g b
    rw [hgZ.self_of_nhds, hb.1]
  · change fderiv ℂ (axialWilson A L N o τ) (axialConj o g (ψ b).1) =
      ((ψ b).2 ∘L fieldConj g⁻¹) ∘L fderiv ℂ (axialConstraint A L N o G) (axialConj o g (ψ b).1)
    ext1 Y'
    obtain ⟨Y, rfl⟩ : ∃ Y, axialConj o g Y = Y' :=
      ⟨axialConj o g⁻¹ Y', axialConj_axialConj_inv g Y'⟩
    have hf := fderiv_apply_map_of_eventually_eq (axialConj o g) (ContinuousLinearMap.id ℂ ℂ)
      (analyticAt_axialWilson (L := L) (N := N) o τ (ψ b).1).differentiableAt
      (analyticAt_axialWilson (L := L) (N := N) o τ _).differentiableAt
      (Eventually.of_forall fun W ↦ by
        rw [ContinuousLinearMap.id_apply]
        exact axialWilson_axialConj τ hτ g W) Y
    have hgd : fderiv ℂ (axialConstraint A L N o G) (axialConj o g (ψ b).1) (axialConj o g Y) =
        fieldConj g (fderiv ℂ (axialConstraint A L N o G) (ψ b).1 Y) :=
      fderiv_apply_map_of_eventually_eq (axialConj o g)
        (fieldConj (Y := LatticeLink (ι → ZMod N) ι) g) hgA.differentiableAt
        hgA'.differentiableAt (hgZ.mono fun W hW ↦ by exact hW) Y
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hf, hgd,
      fieldConj_inv_fieldConj, hb.2]
    rfl

end Covariance

/-! ### Hermitian fields: the unitary configurations -/

section UnitaryField

variable {Y : Type*}

/-- The unitary field `exp (i Z)` of a Hermitian field `Z`. -/
noncomputable def unitaryField (Z : Y → A) (hZ : fieldStar Z = Z) : Y → unitary A :=
  fun l ↦ selfAdjoint.expUnitary ⟨Z l, congrFun hZ l⟩

@[simp]
theorem coe_unitaryField (Z : Y → A) (hZ : fieldStar Z = Z) (l : Y) :
    (unitaryField Z hZ l : A) = exp (I • Z l) :=
  rfl

theorem toUnits_comp_unitaryField (Z : LatticeLink X ι → A) (hZ : fieldStar Z = Z) :
    Unitary.toUnits ∘ unitaryField Z hZ = expField Z := by
  funext l
  ext
  simp [expField]

/-- The transports of the unitary field are those of the exponential field. -/
theorem coe_pathHolonomy_unitaryField [AddCommGroup X] (e : ι → X) (Z : LatticeLink X ι → A)
    (hZ : fieldStar Z = Z) (x : X) (w : List (ι × Bool)) :
    ((pathHolonomy e (unitaryField Z hZ) x w : unitary A) : A) =
      ((pathHolonomy e (expField Z) x w : Aˣ) : A) := by
  rw [← toUnits_comp_unitaryField Z hZ, ← map_pathHolonomy, Unitary.val_toUnits_apply]

/-- **The holomorphic Wilson action of a Hermitian field is the Wilson action of its unitary
field**: `∑_p (τ 1 - Re τ U(∂p))`, the plaquette action of the real part of `τ`
(`plaquetteAction`), for a trace with `τ (a⋆) = conj (τ a)`. -/
theorem wilsonActionC_eq_plaquetteAction [AddCommGroup X] [Fintype X] [Fintype ι]
    [LinearOrder ι] (e : ι → X) (τ : A →L[ℂ] ℂ) (hτstar : ∀ a, τ (star a) = conj (τ a))
    (Z : LatticeLink X ι → A) (hZ : fieldStar Z = Z) :
    wilsonActionC e τ (1 : LatticeLink X ι → unitary A) Z =
      (plaquetteAction e (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ
        (unitaryField Z hZ) : ℂ) := by
  have h1 : (τ 1).im = 0 := by
    have h := congrArg Complex.im (hτstar 1)
    rw [star_one, Complex.conj_im] at h
    linarith
  rw [wilsonActionC_one, plaquetteAction, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hu : ((plaquetteHolonomy e (expField Z) p : Aˣ) : A) =
      ((plaquetteHolonomy e (unitaryField Z hZ) p : unitary A) : A) := by
    rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy,
      coe_pathHolonomy_unitaryField]
  set u := plaquetteHolonomy e (unitaryField Z hZ) p
  have hui : (((plaquetteHolonomy e (expField Z) p)⁻¹ : Aˣ) : A) = star (u : A) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hu]
    exact Unitary.mul_star_self_of_mem u.2
  rw [hu, hui, hτstar]
  apply Complex.ext
  · simp [ContinuousLinearMap.coe_restrictScalars', map_sub]
  · simp [h1]

section Average

variable [AddCommGroup X] [Finite X] (e : ι → X)

theorem eventually_localLog_pathHolonomy_expField_eq_arg [Finite ι] (x : X)
    (w : List (ι × Bool)) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A), ∀ hZ : fieldStar Z = Z,
      localLog ℂ A ((pathHolonomy e (expField Z) x w : Aˣ) : A) =
        I • (Unitary.argSelfAdjoint (pathHolonomy e (unitaryField Z hZ) x w) : A) := by
  filter_upwards [(tendsto_pathHolonomy_expField_zero e x w).eventually
    (eventually_localLog_coe_unitary A)] with Z h hZ
  exact h _ (coe_pathHolonomy_unitaryField e Z hZ x w)

variable [Fintype ι] [DecidableEq ι]

/-- **On Hermitian fields the analytic average is the double-contour average (0.4)** of the
unitary field (`blockAverage`, with the principal logarithm `cfc log`) near the flat field: the
analytic continuation of (0.4) to `G^c`. -/
theorem eventually_blockAverageC_eq_blockAverage (L : ℕ) (y : X) (μ : ι) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A), ∀ hZ : fieldStar Z = Z,
      blockAverageC e L Z y μ = (blockAverage e L (unitaryField Z hZ) y μ : A) := by
  filter_upwards [(loopIndex (ι := ι) L).eventually_all.2 fun t _ ↦
    eventually_localLog_pathHolonomy_expField_eq_arg e y (blockLoopWord L μ t.2.1 t.2.2)]
    with Z h hZ
  rw [blockAverage_eq_expUnitary_sum, Submonoid.coe_mul, selfAdjoint.expUnitary_coe,
    coe_pathHolonomy_unitaryField, blockAverageC, averageLogC]
  congr 2
  rw [AddSubmonoidClass.coe_finsetSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [h t ht hZ, selfAdjoint.val_smul, smul_comm, Complex.coe_smul]

end Average

variable [Fintype ι] [DecidableEq ι] {L N : ℕ}

/-- **The constraint on Hermitian fields is the argument of the coarse field** of the carrier's
block-averaging map (`torusBlockAverageMap`) near the flat field: `-i log M(U) = arg M(U)`. -/
theorem eventually_coarseLogC_eq_arg [NeZero L] [NeZero N] :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ hZ : fieldStar Z = Z, ∀ c,
      coarseLogC L N Z c =
        (Unitary.argSelfAdjoint (torusBlockAverageMap L N (unitaryField Z hZ) c) : A) ∧
      ‖(torusBlockAverageMap L N (unitaryField Z hZ) c : A) - 1‖ < 2 := by
  have hc (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ hZ : fieldStar Z = Z,
        coarseLogC L N Z c =
          (Unitary.argSelfAdjoint (torusBlockAverageMap L N (unitaryField Z hZ) c) : A) ∧
        ‖(torusBlockAverageMap L N (unitaryField Z hZ) c : A) - 1‖ < 2 := by
    have hM : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        blockAverageC (Pi.single · 1) L Z (torusBlockCenter L N c.site) c.dir) (𝓝 0) (𝓝 1) := by
      simpa using (analyticAt_blockAverageC_zero (A := A) (Pi.single · 1) L
        (torusBlockCenter L N c.site) c.dir).continuousAt.tendsto
    have h2 : ∀ᶠ a in 𝓝 (1 : A), ‖a - 1‖ < 2 := by
      have h : Tendsto (fun a : A ↦ ‖a - 1‖) (𝓝 1) (𝓝 0) := by
        simpa using ((continuous_id.sub (continuous_const (y := (1 : A)))).norm.tendsto (1 : A))
      exact h.eventually (gt_mem_nhds two_pos)
    filter_upwards [eventually_blockAverageC_eq_blockAverage (Pi.single · 1) L
      (torusBlockCenter L N c.site) c.dir, hM.eventually (eventually_localLog_coe_unitary A),
      hM.eventually h2] with Z h₀ h₁ h₂ hZ
    refine ⟨?_, ?_⟩
    · rw [coarseLogC, h₁ _ (h₀ hZ).symm, smul_smul, I_mul_I, neg_one_smul, neg_neg]
      rfl
    · rw [torusBlockAverageMap, ← h₀ hZ]
      exact h₂
  filter_upwards [Filter.eventually_all.2 hc] with Z hZ hZ' c
  exact hZ c hZ'

/-- **The constraint in the carrier's variables**: near the flat field, a Hermitian field `Z`
with `-i log M(exp (i Z)) = b` has block average `M(exp (i Z)) = exp (i b)` under the carrier's
block-averaging map (`torusBlockAverageMap`). -/
theorem eventually_torusBlockAverageMap_unitaryField [NeZero L] [NeZero N] :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ hZ : fieldStar Z = Z,
      ∀ b (hb : fieldStar b = b), coarseLogC L N Z = b →
        torusBlockAverageMap L N (unitaryField Z hZ) = unitaryField b hb := by
  filter_upwards [eventually_coarseLogC_eq_arg (A := A) (L := L) (N := N)] with Z h hZ b hb hZb
  funext c
  obtain ⟨h₁, h₂⟩ := h hZ c
  rw [hZb] at h₁
  rw [← expUnitary_argSelfAdjoint h₂]
  congr 1
  exact Subtype.ext h₁.symm

end UnitaryField

/-! ### The background field -/

section Background

open scoped ComplexOrder

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]
  {o : List ι} (τ : A →L[ℂ] ℂ)

/-- **The background field at the flat field** (T. Bałaban, CMP 102 (1985), Theorem 1 and
Proposition 9, near the flat field, one averaging step on the torus `(ℤ/LN)^ι`, constants not
quantified, for the double-contour constraint `coarseLogC`). For a faithful positive trace `τ`
on a finite-dimensional C⋆-algebra `A` (`A = M_n(ℂ)`, `τ = Tr`: the gauge group `U(n)`) and the
axial gauge of an ordering `o` of the directions, there is `ψ = (Z, λ)`, analytic at `0` with
`ψ 0 = (0, 0)`, such that
* for coarse data `b` near `0` (complex: `V = exp (i b)` in `G^c` near `1`) the axial field
  `Z b` satisfies the constraint `-i log M(exp (i Z b)) = b` (`M(exp (i Z b)) = exp (i b)`,
  `eventually_exp_coarseLogC`) and is a critical point of the holomorphic Wilson action on the
  constraint set, with Lagrange multiplier `λ b`;
* near `(0, 0, 0)` these are the only constrained critical points;
* `Z b = O(b)` in the sup norm of the fields (a volume-dependent constant);
* for Hermitian data (`V = exp (i b)` unitary) the background field is Hermitian, the multiplier
  is real, and the unitary field `U = exp (i Z b)` (`unitaryField`) has block average
  `M(U) = V` under the carrier's block-averaging map (0.4) (`torusBlockAverageMap`);
* covariance under constant gauge transformations `g` of `G^c`:
  `Z (g b g⁻¹) = g (Z b) g⁻¹`, `λ (g b g⁻¹) = λ b ∘ (g⁻¹ · g)`.
The linear input is the abelian block average (`linearAverageC_faceFieldC`,
`eq_zero_of_curlC_eq_zero`). -/
theorem exists_backgroundField [FiniteDimensional ℂ A] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a : A, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∃ ψ : (LatticeLink (ι → ZMod N) ι → A) →
        axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A),
      ψ 0 = (0, 0) ∧ AnalyticAt ℂ ψ 0 ∧
      (∀ᶠ b in 𝓝 0, axialConstraint A L N o (coarseLogC L N) (ψ b).1 = b ∧
        fderiv ℂ (axialWilson A L N o τ) (ψ b).1 =
          (ψ b).2 ∘L fderiv ℂ (axialConstraint A L N o (coarseLogC L N)) (ψ b).1) ∧
      (∀ᶠ p in 𝓝 ((0, (0, 0)) : (LatticeLink (ι → ZMod N) ι → A) ×
          (axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A))),
        (axialConstraint A L N o (coarseLogC L N) p.2.1 = p.1 ∧
          fderiv ℂ (axialWilson A L N o τ) p.2.1 =
            p.2.2 ∘L fderiv ℂ (axialConstraint A L N o (coarseLogC L N)) p.2.1) ↔
          ψ p.1 = p.2) ∧
      (fun b ↦ (ψ b).1) =O[𝓝 0] (fun b ↦ b) ∧
      (∀ᶠ b in 𝓝 0, ∀ hb : fieldStar b = b,
        ∃ hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) = (ψ b).1,
          conjDual (ψ b).2 = (ψ b).2 ∧
            torusBlockAverageMap L N (unitaryField _ hZ) = unitaryField b hb) ∧
      ∀ g : Aˣ, ∀ᶠ b in 𝓝 0,
        ψ (fieldConj g b) = (axialConj o g (ψ b).1, (ψ b).2 ∘L fieldConj g⁻¹) := by
  obtain ⟨ψ, h0, ha, heq, huniq⟩ := exists_backgroundField_of_linear o τ hτ hpos hfaith
    ⟨coarseLogC_zero, analyticAt_coarseLogC_zero, hasDerivAt_coarseLogC_smul_zero⟩
    (fun B ↦ ⟨faceFieldC L N B, faceFieldC_mem_axialFields o B, linearAverageC_faceFieldC B⟩)
    (fun _ hh hc hQ ↦ eq_zero_of_curlC_eq_zero ho ho' hh hc hQ)
  refine ⟨ψ, h0, ha, heq, huniq, ?_, ?_, fun g ↦ eventually_axialConj_backgroundField τ hτ g
    analyticAt_coarseLogC_zero (eventually_coarseLogC_fieldConj g) h0 ha.continuousAt heq huniq⟩
  · have h := ha.differentiableAt.hasFDerivAt.isBigO_sub
    simp only [h0, Prod.mk_zero_zero, sub_zero] at h
    exact Asymptotics.isBigO_fst_prod'.trans h
  · have hZ0 : Tendsto (fun b ↦ ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 0)
        (𝓝 0) := by
      have hcont : Continuous fun p : axialFields A L N o ×
          StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A) ↦
            ((p.1 : axialFields A L N o) : LatticeLink (ι → ZMod (L * N)) ι → A) :=
        continuous_subtype_val.comp continuous_fst
      simpa [h0, Function.comp_def] using (hcont.tendsto (ψ 0)).comp ha.continuousAt.tendsto
    filter_upwards [eventually_axialStar_backgroundField τ
        (map_star_of_forall_mul_star_nonneg τ hpos) analyticAt_coarseLogC_zero
        eventually_coarseLogC_star h0 ha.continuousAt heq huniq, heq,
      hZ0.eventually eventually_torusBlockAverageMap_unitaryField] with b hherm hb hM hbs
    obtain ⟨h₁, h₂⟩ := hherm hbs
    have hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) = (ψ b).1 :=
      congrArg Subtype.val h₁
    exact ⟨hZ, h₂, hM hZ b hbs hb.1⟩

end Background

/-! ### `U(n)`: the matrix algebra with the trace -/

section Matrix

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n]

variable (n) in
/-- The trace of `n × n` matrices, as a continuous linear functional. -/
noncomputable def traceCLM : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℂ ℂ)

omit [CStarAlgebra A] in
theorem traceCLM_apply (a : Matrix n n ℂ) : traceCLM n a = a.trace :=
  rfl

omit [CStarAlgebra A] in
theorem traceCLM_mul_comm (a b : Matrix n n ℂ) : traceCLM n (a * b) = traceCLM n (b * a) :=
  Matrix.trace_mul_comm a b

omit [CStarAlgebra A] in
theorem traceCLM_mul_star_nonneg (a : Matrix n n ℂ) : 0 ≤ traceCLM n (a * star a) := by
  rw [traceCLM_apply, Matrix.star_eq_conjTranspose]
  exact (Matrix.posSemidef_self_mul_conjTranspose a).trace_nonneg

omit [CStarAlgebra A] in
theorem eq_zero_of_traceCLM_mul_star (a : Matrix n n ℂ) (h : traceCLM n (a * star a) = 0) :
    a = 0 := by
  rw [traceCLM_apply, Matrix.star_eq_conjTranspose] at h
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 h

variable [DecidableEq n] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

/-- **The background field of the `U(n)` Wilson action at the flat field**: `exists_backgroundField`
for `A = M_n(ℂ)` and `τ = Tr`. -/
theorem exists_backgroundField_matrix (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ ψ : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) →
        axialFields (Matrix n n ℂ) L N o ×
          StrongDual ℂ (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ),
      ψ 0 = (0, 0) ∧ AnalyticAt ℂ ψ 0 ∧
      (∀ᶠ b in 𝓝 0, axialConstraint (Matrix n n ℂ) L N o (coarseLogC L N) (ψ b).1 = b ∧
        fderiv ℂ (axialWilson (Matrix n n ℂ) L N o (traceCLM n)) (ψ b).1 =
          (ψ b).2 ∘L
            fderiv ℂ (axialConstraint (Matrix n n ℂ) L N o (coarseLogC L N)) (ψ b).1) ∧
      (∀ᶠ p in 𝓝 ((0, (0, 0)) : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) ×
          (axialFields (Matrix n n ℂ) L N o ×
            StrongDual ℂ (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ))),
        (axialConstraint (Matrix n n ℂ) L N o (coarseLogC L N) p.2.1 = p.1 ∧
          fderiv ℂ (axialWilson (Matrix n n ℂ) L N o (traceCLM n)) p.2.1 =
            p.2.2 ∘L
              fderiv ℂ (axialConstraint (Matrix n n ℂ) L N o (coarseLogC L N)) p.2.1) ↔
          ψ p.1 = p.2) ∧
      (fun b ↦ (ψ b).1) =O[𝓝 0] (fun b ↦ b) ∧
      (∀ᶠ b in 𝓝 0, ∀ hb : fieldStar b = b,
        ∃ hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) = (ψ b).1,
          conjDual (ψ b).2 = (ψ b).2 ∧
            torusBlockAverageMap L N (unitaryField _ hZ) = unitaryField b hb) ∧
      ∀ g : (Matrix n n ℂ)ˣ, ∀ᶠ b in 𝓝 0,
        ψ (fieldConj g b) = (axialConj o g (ψ b).1, (ψ b).2 ∘L fieldConj g⁻¹) :=
  exists_backgroundField (traceCLM n) ho ho' traceCLM_mul_comm traceCLM_mul_star_nonneg
    eq_zero_of_traceCLM_mul_star

end Matrix

end LatticeGauge
