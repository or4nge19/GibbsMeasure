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

/-!
# The background field: the constrained critical point of the Wilson action

T. Bałaban, *Variational problem and background fields in renormalization group method for
lattice gauge theories*, CMP 102 (1985) (not on disk; its statements are quoted in [CA],
Thm. 4.233 and Def. 4.264), Theorem 1 and Proposition 9: for coarse data `V` near the flat field
the Wilson action has a unique regular critical orbit on `{U | M(U) = V}`, in the axial gauge an
analytic function of `V` extended to small `G^c`-valued `V`. This file proves the statement in a
neighbourhood of the flat field, for one averaging step on the torus `(ℤ/LN)^ι`, with the gauge
group the unitary group of a finite-dimensional C⋆-algebra `A` with a faithful positive trace `τ`
(`A = M_n(ℂ)`, `τ = Tr`: `U(n)`), and with the linear input at the flat field as hypotheses.

**Objects.** Complexified fields `exp (i Z)` (`expField`), `Z : link → A`; their transports along a
line `t ↦ exp (i t h)` are products of exponentials (`coe_pathHolonomy_expField_smul`, with the
step generators `stepGen`, `pathGens`). The holomorphic Wilson action
`∑_p (τ 1 - (τ U(∂p) + τ U(∂p)⁻¹) / 2)` (`wilsonActionC`), the analytic double-contour average
(0.4) `exp (∑ₜ wₜ log U(loopₜ)) U(straight)` with the analytic local logarithm
(`blockAverageC`, `averageLogC`, `NormedSpace.localLog`), and the constraint
`-i log M(exp (i Z))` on the coarse links of the torus (`coarseLogC`). The axial gauge: the fields
vanishing on the links of the axial trees of the blocks (`axialFields`, `axialLinks`), on which
the objective and the constraint are `axialWilson` and `axialConstraint`.

**The flat field.** All are analytic at `Z = 0` (`analyticAt_wilsonActionC`,
`analyticAt_coarseLogC_zero`). The flat field is a critical point of the action
(`fderiv_wilsonActionC_zero`); the Hessian there is `(Z, W) ↦ ∑_p τ (curl Z (p) curl W (p))`
(`fderiv_fderiv_wilsonActionC_zero_apply`, `fderiv_fderiv_axialWilson_zero_apply_apply`, with
`curlC`), and the derivative of the constraint is the abelian block average
`Q h = ∑ₜ wₜ h(loopₜ) + h(straight)` (`hasDerivAt_coarseLogC_smul_zero`,
`fderiv_axialConstraint_zero_apply`, `linearAverageC`). For a faithful positive trace the
Hessian is nondegenerate on `ker Q` as soon as the closed axial fields in `ker Q` vanish
(`axial_nondegenerate`: test against `Z⋆`, `curlC_star`, `linearAverageC_star`).

**Theorem** (`exists_backgroundField`). If `Q` is onto from the axial fields and the closed axial
fields in `ker Q` vanish, the constrained critical point continues analytically from the flat
field: for coarse data `b` near `0` there is a unique constrained critical point `Z b` of the
holomorphic Wilson action on `{-i log M(exp (i Z)) = b}` near `0`, with multiplier, analytic in
`b` (`AnalyticAt.exists_constrainedCritical`).

**Differences from the quoted statement** ([CA] Thm. 4.233, Def. 4.264). (1) One averaging step
on the torus, not the `k`-fold average `M^k` on the nested domains `Ω_j` of CMP 99a. (2) The
neighbourhoods are those of the implicit function theorem on the finite lattice: they depend on
the volume, and no constant of (7)–(10) (`a₁`, `B₃`, `M(ε₁)`) is produced. (3) Uniqueness is
local in the axial chart, not among all regular configurations. (4) Real data, the minimum
property and the covariance (181) are not treated here. (5) The gauge group is `U(n)`
(`SU(n)` needs the traceless constraint values). (6) The linear input at the flat field is a
hypothesis: the surjectivity of `Q` on the axial fields (the face fields) and the triviality of
the closed axial fields in `ker Q`; these are the abelian statements of
`Model/LatticeGauge/Abelian/BlockAverage.lean` (Wave 2B), to be consumed when they land.
-/

@[expose] public section

open Complex Filter Topology NormedSpace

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
theorem coe_pathHolonomy_expField_smul (h : LatticeLink X ι → A) (t : ℂ) (x : X)
    (w : List (ι × Bool)) :
    ((pathHolonomy e (expField (t • h)) x w : Aˣ) : A) =
      expListProd (pathGens e h x w) t := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathHolonomy_cons, Units.val_mul, ih, pathGens_cons, expListProd_cons]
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

/-- **The transports of `exp (i Z)` are analytic in `Z`.** -/
theorem analyticAt_pathHolonomy_expField (x : X) (w : List (ι × Bool))
    (Z₀ : LatticeLink X ι → A) :
    AnalyticAt ℂ (fun Z ↦ ((pathHolonomy e (expField Z) x w : Aˣ) : A))
      Z₀ := by
  have hlin (l : LatticeLink X ι) : AnalyticAt ℂ (fun Z : LatticeLink X ι → A ↦
      I • Z l) Z₀ :=
    (I • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink X ι ↦ A)
      l).analyticAt Z₀
  induction w generalizing x with
  | nil => simpa using analyticAt_const
  | cons s w ih =>
    simp only [pathHolonomy_cons, Units.val_mul]
    refine AnalyticAt.mul ?_ (ih _)
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTransport, Bool.false_eq_true, ↓reduceIte, coe_expField_inv]
      exact AnalyticAt.comp (f := fun Z : LatticeLink X ι → A ↦ -(I • Z _))
        (exp_analytic (𝕂 := ℂ) _) (hlin _).neg
    · simp only [stepTransport, ↓reduceIte, coe_expField]
      exact AnalyticAt.comp (f := fun Z : LatticeLink X ι → A ↦ I • Z _)
        (exp_analytic (𝕂 := ℂ) _) (hlin _)

variable [LinearOrder ι]

/-- **The holomorphic Wilson action** of the complexified configuration `exp (i Z)` for a trace
`τ` (`τ = Tr` on `A = M_n(ℂ)`): `∑_p (τ 1 - (τ U(∂p) + τ U(∂p)⁻¹) / 2)`, which is
`∑_p (τ 1 - Re τ U(∂p))` for unitary `U` and a trace with `τ (a⋆) = conj (τ a)` (T. Bałaban,
CMP 109 (1987), (0.2), with the trace not normalised). -/
noncomputable def wilsonActionC (τ : A →L[ℂ] ℂ) (Z : LatticeLink X ι → A) : ℂ :=
  ∑ p : LatticePlaquette X ι, (τ 1 - (τ ((plaquetteHolonomy e (expField Z) p : Aˣ) : A) +
    τ (((plaquetteHolonomy e (expField Z) p)⁻¹ : Aˣ) : A)) / 2)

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

/-- **The holomorphic Wilson action is analytic.** -/
theorem analyticAt_wilsonActionC (τ : A →L[ℂ] ℂ) (Z₀ : LatticeLink X ι → A) :
    AnalyticAt ℂ (wilsonActionC e τ) Z₀ := by
  unfold wilsonActionC
  refine Finset.analyticAt_fun_sum _ fun p _ ↦
    analyticAt_const.sub ((AnalyticAt.add ?_ ?_).div_const)
  · simp only [plaquetteHolonomy_eq_pathHolonomy]
    exact (τ.analyticAt _).comp (analyticAt_pathHolonomy_expField e _ _ Z₀)
  · simp only [plaquetteHolonomy_inv_eq_pathHolonomy]
    exact (τ.analyticAt _).comp (analyticAt_pathHolonomy_expField e _ _ Z₀)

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
near `0` it is the argument of the coarse link of the unitary field `exp (i Z)`. -/
noncomputable def coarseLogC (Z : LatticeLink (ι → ZMod (L * N)) ι → A) :
    LatticeLink (ι → ZMod N) ι → A :=
  fun c ↦ -(I • localLog ℂ (A)
    (blockAverageC (Pi.single · 1) L Z (torusBlockCenter L N c.site) c.dir))

@[simp]
theorem coarseLogC_zero : coarseLogC (A := A) (ι := ι) L N 0 = 0 := by
  funext c
  simp only [coarseLogC, blockAverageC_zero, (localLog_spec ℂ A).2.1, smul_zero,
    neg_zero, Pi.zero_apply]

theorem analyticAt_coarseLogC_zero [NeZero L] [NeZero N] :
    AnalyticAt ℂ (coarseLogC (A := A) (ι := ι) L N) 0 :=
  analyticAt_pi_iff.2 fun _ ↦
    (analyticAt_localLog_blockAverageC_zero _ L _ _).fun_const_smul.fun_neg

end Constraint

/-! ### The linearisation at the flat field -/

section Linear

variable [AddCommGroup X] (e : ι → X)

theorem pathHolonomy_expField_smul_eq (h : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) :
    (fun t : ℂ ↦ ((pathHolonomy e (expField (t • h)) x w : Aˣ) : A)) =
      expListProd (pathGens e h x w) :=
  funext fun t ↦ coe_pathHolonomy_expField_smul e h t x w

/-- The transport of `exp (i t h)` along a path has derivative `∑ₖ gₖ` at `t = 0`. -/
theorem hasDerivAt_pathHolonomy_expField_smul_zero (h : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) :
    HasDerivAt (fun t : ℂ ↦ ((pathHolonomy e (expField (t • h)) x w : Aˣ) : A))
      (pathGens e h x w).sum 0 := by
  rw [pathHolonomy_expField_smul_eq]
  simpa using hasDerivAt_expListProd (𝕂 := ℂ) (pathGens e h x w) 0

/-- `log` of the transport of `exp (i t h)` along a path has derivative `∑ₖ gₖ` at `t = 0`. -/
theorem hasDerivAt_localLog_pathHolonomy_expField_smul_zero (h : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) :
    HasDerivAt (fun t : ℂ ↦ localLog ℂ A ((pathHolonomy e (expField (t • h)) x w : Aˣ) : A))
      (pathGens e h x w).sum 0 := by
  have h₀ : ((pathHolonomy e (expField ((0 : ℂ) • h)) x w : Aˣ) : A) = 1 := by simp
  exact (localLog_spec ℂ A).2.2.1.comp_hasDerivAt_of_eq (0 : ℂ)
    (hasDerivAt_pathHolonomy_expField_smul_zero e h x w) h₀.symm

variable [Fintype ι] [DecidableEq ι]

/-- The derivative at `t = 0` of the analytic generator of `exp (i t h)`:
`∑ₜ wₜ ∑ gₖ(loopₜ)`. -/
theorem hasDerivAt_averageLogC_smul_zero (L : ℕ) (h : LatticeLink X ι → A) (y : X) (μ : ι) :
    HasDerivAt (fun t : ℂ ↦ averageLogC e L (t • h) y μ)
      (∑ t ∈ loopIndex L, (loopWeight L t : ℂ) •
        (pathGens e h y (blockLoopWord L μ t.2.1 t.2.2)).sum) 0 := by
  unfold averageLogC
  exact HasDerivAt.fun_sum fun t _ ↦
    (hasDerivAt_localLog_pathHolonomy_expField_smul_zero e h y _).fun_const_smul _

/-- The derivative at `t = 0` of the analytic double-contour average of `exp (i t h)`. -/
theorem hasDerivAt_blockAverageC_smul_zero (L : ℕ) (h : LatticeLink X ι → A) (y : X) (μ : ι) :
    HasDerivAt (fun t : ℂ ↦ blockAverageC e L (t • h) y μ)
      ((∑ t ∈ loopIndex L, (loopWeight L t : ℂ) •
        (pathGens e h y (blockLoopWord L μ t.2.1 t.2.2)).sum) +
          (pathGens e h y (List.replicate L (μ, true))).sum) 0 := by
  have h₁ : HasDerivAt (fun t : ℂ ↦ exp (averageLogC e L (t • h) y μ))
      (∑ t ∈ loopIndex L, (loopWeight L t : ℂ) •
        (pathGens e h y (blockLoopWord L μ t.2.1 t.2.2)).sum) 0 := by
    have := (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := A)).comp_hasDerivAt_of_eq (0 : ℂ)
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
    HasDerivAt (fun t : ℂ ↦ coarseLogC L N (t • h)) (linearAverageC L N h) 0 := by
  refine hasDerivAt_pi.2 fun c ↦ ?_
  have h₁ := (localLog_spec ℂ A).2.2.1.comp_hasDerivAt_of_eq (0 : ℂ)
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
  -(I • (pathGens e h p.site (plaquetteWord p)).sum)

omit [Fintype X] [Fintype ι] in
theorem sum_pathGens_invRev_plaquetteWord (h : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))).sum =
      -(pathGens e h p.site (plaquetteWord p)).sum := by
  have := sum_pathGens_invRev e h p.site (plaquetteWord p)
  rwa [plaquetteWord, pathEnd_square] at this

theorem wilsonActionC_smul (h : LatticeLink X ι → A) (t : ℂ) :
    wilsonActionC e τ (t • h) = ∑ p : LatticePlaquette X ι,
      (τ 1 - (τ (expListProd (pathGens e h p.site (plaquetteWord p)) t) +
        τ (expListProd (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))) t)) / 2) := by
  simp only [wilsonActionC, plaquetteHolonomy_inv_eq_pathHolonomy]
  simp only [plaquetteHolonomy_eq_pathHolonomy, coe_pathHolonomy_expField_smul]

/-- The derivative of the Wilson action along the line `t h`. -/
noncomputable def wilsonLineDeriv (h : LatticeLink X ι → A) (t : ℂ) : ℂ :=
  ∑ p : LatticePlaquette X ι,
    -((τ (expListProdDeriv (pathGens e h p.site (plaquetteWord p)) t) +
      τ (expListProdDeriv (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))) t)) / 2)

theorem hasDerivAt_wilsonActionC_smul (h : LatticeLink X ι → A) (t : ℂ) :
    HasDerivAt (fun t : ℂ ↦ wilsonActionC e τ (t • h)) (wilsonLineDeriv e τ h t) t := by
  simp only [wilsonActionC_smul, wilsonLineDeriv]
  refine HasDerivAt.fun_sum fun p _ ↦ ?_
  have h₁ := τ.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_expListProd (𝕂 := ℂ) (pathGens e h p.site (plaquetteWord p)) t)
  have h₂ := τ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_expListProd (𝕂 := ℂ)
    (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))) t)
  have := ((h₁.add h₂).div_const 2).const_sub (τ 1)
  simpa [neg_div] using this

theorem hasDerivAt_wilsonLineDeriv_zero (h : LatticeLink X ι → A) :
    HasDerivAt (wilsonLineDeriv e τ h) (∑ p : LatticePlaquette X ι,
      -((τ (expListProdSecond (pathGens e h p.site (plaquetteWord p))) +
        τ (expListProdSecond (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))))) / 2))
      0 := by
  unfold wilsonLineDeriv
  refine HasDerivAt.fun_sum fun p _ ↦ ?_
  have h₁ := τ.hasFDerivAt.comp_hasDerivAt (0 : ℂ)
    (hasDerivAt_expListProdDeriv_zero (𝕂 := ℂ) (pathGens e h p.site (plaquetteWord p)))
  have h₂ := τ.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (hasDerivAt_expListProdDeriv_zero (𝕂 := ℂ)
    (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))))
  exact ((h₁.add h₂).div_const 2).neg

/-- **The flat field is a critical point of the holomorphic Wilson action.** -/
theorem fderiv_wilsonActionC_zero : fderiv ℂ (wilsonActionC e τ) 0 = 0 := by
  ext1 h
  rw [zero_apply]
  refine fderiv_apply_eq_of_hasDerivAt_line (analyticAt_wilsonActionC e τ 0).differentiableAt ?_
  have h₁ := hasDerivAt_wilsonActionC_smul e τ h 0
  simp only [zero_add]
  refine h₁.congr_deriv ?_
  simp [wilsonLineDeriv, sum_pathGens_invRev_plaquetteWord]

omit [Fintype X] [Fintype ι] in
/-- The second-order coefficient of the Wilson action along a line, under a trace. -/
theorem wilsonSecond_eq (hτ : ∀ a b, τ (a * b) = τ (b * a)) (h : LatticeLink X ι → A)
    (p : LatticePlaquette X ι) :
    -((τ (expListProdSecond (pathGens e h p.site (plaquetteWord p))) +
        τ (expListProdSecond (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p))))) / 2) =
      τ (curlC e h p * curlC e h p) := by
  have hτ' : ∀ a b, τ.toLinearMap.toAddMonoidHom (a * b) =
      τ.toLinearMap.toAddMonoidHom (b * a) := hτ
  have h₁ := map_expListProdSecond _ hτ' (pathGens e h p.site (plaquetteWord p))
  have h₂ := map_expListProdSecond _ hτ' (pathGens e h p.site (FreeGroup.invRev (plaquetteWord p)))
  simp only [LinearMap.toAddMonoidHom_coe, ContinuousLinearMap.coe_coe] at h₁ h₂
  rw [h₁, h₂, sum_pathGens_invRev_plaquetteWord, neg_mul_neg, curlC]
  simp only [neg_mul_neg, smul_mul_smul_comm, I_mul_I, map_smul, smul_eq_mul]
  ring

/-- **The Hessian of the holomorphic Wilson action at the flat field** is the sum of the squares
of the curls: `f″(0) h h = ∑_p τ (curl h (p)²)`, for a trace `τ`. -/
theorem fderiv_fderiv_wilsonActionC_zero_apply (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (h : LatticeLink X ι → A) :
    fderiv ℂ (fderiv ℂ (wilsonActionC e τ)) 0 h h =
      ∑ p : LatticePlaquette X ι, τ (curlC e h p * curlC e h p) := by
  rw [fderiv_fderiv_apply_eq_of_hasDerivAt_line (analyticAt_wilsonActionC e τ 0)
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
  simp [curlC, sum_pathGens_star, star_smul, conj_I]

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
  simp only [curlC, sum_pathGens_add, smul_add, neg_add]

theorem curlC_sub (h h' : LatticeLink X ι → A) (p : LatticePlaquette X ι) :
    curlC e (h - h') p = curlC e h p - curlC e h' p := by
  rw [sub_eq_add_neg, curlC_add, sub_eq_add_neg]
  simp only [curlC, sum_pathGens_neg, smul_neg, neg_neg]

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
  wilsonActionC (Pi.single · 1) τ (Z : LatticeLink (ι → ZMod (L * N)) ι → A)

variable (A L N) in
/-- The constraint on the axial fields. -/
noncomputable def axialConstraint (Z : axialFields A L N o) : LatticeLink (ι → ZMod N) ι → A :=
  coarseLogC L N (Z : LatticeLink (ι → ZMod (L * N)) ι → A)

theorem analyticAt_axialWilson (Z₀ : axialFields A L N o) :
    AnalyticAt ℂ (axialWilson A L N o τ) Z₀ :=
  (analyticAt_wilsonActionC _ τ _).comp ((axialFields A L N o).subtypeL.analyticAt Z₀)

omit [LinearOrder ι] in
theorem analyticAt_axialConstraint_zero : AnalyticAt ℂ (axialConstraint A L N o) 0 := by
  have h := analyticAt_coarseLogC_zero (A := A) (ι := ι) (L := L) (N := N)
  exact AnalyticAt.comp (f := fun Z : axialFields A L N o ↦
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A)) (by simpa using h)
    ((axialFields A L N o).subtypeL.analyticAt 0)

omit [LinearOrder ι] [NeZero L] [NeZero N] in
@[simp]
theorem axialConstraint_zero : axialConstraint A L N o 0 = 0 :=
  coarseLogC_zero

theorem fderiv_axialWilson_zero : fderiv ℂ (axialWilson A L N o τ) 0 = 0 := by
  ext1 Z
  rw [zero_apply]
  refine fderiv_apply_eq_of_hasDerivAt_line
    (analyticAt_axialWilson (L := L) (N := N) o τ 0).differentiableAt ?_
  have h₁ := hasDerivAt_wilsonActionC_smul (Pi.single · 1) τ
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A) 0
  simp only [zero_add]
  refine h₁.congr_deriv ?_
  simp [wilsonLineDeriv, sum_pathGens_invRev_plaquetteWord]

omit [LinearOrder ι] in
theorem fderiv_axialConstraint_zero_apply (Z : axialFields A L N o) :
    fderiv ℂ (axialConstraint A L N o) 0 Z =
      linearAverageC L N (Z : LatticeLink (ι → ZMod (L * N)) ι → A) := by
  refine fderiv_apply_eq_of_hasDerivAt_line (analyticAt_axialConstraint_zero o).differentiableAt ?_
  simpa [axialConstraint] using hasDerivAt_coarseLogC_smul_zero (A := A) (L := L) (N := N)
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A)

/-- The Hessian of the axial Wilson action at `0` on the diagonal. -/
theorem fderiv_fderiv_axialWilson_zero_apply (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (Z : axialFields A L N o) :
    fderiv ℂ (fderiv ℂ (axialWilson A L N o τ)) 0 Z Z =
      ∑ p : LatticePlaquette (ι → ZMod (L * N)) ι, τ (curlC (Pi.single · 1)
        (Z : LatticeLink (ι → ZMod (L * N)) ι → A) p * curlC (Pi.single · 1)
          (Z : LatticeLink (ι → ZMod (L * N)) ι → A) p) := by
  rw [fderiv_fderiv_apply_eq_of_hasDerivAt_line (analyticAt_axialWilson (L := L) (N := N) o τ 0)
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

variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]
  (o : List ι) (τ : A →L[ℂ] ℂ)

/-- **Nondegeneracy of the constrained Hessian at the flat field.** For a faithful positive
trace `τ`, if the closed axial fields with vanishing linearised block average vanish, then the
Hessian of the Wilson action is nondegenerate on the kernel of the linearised constraint: for
`Z` in the kernel with `f″(0) Z W = 0` for every `W` in the kernel, `W = Z⋆` gives
`∑_p τ (curl Z (p) curl Z (p)⋆) = 0`, hence `curl Z = 0`, hence `Z = 0`. -/
theorem axial_nondegenerate (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    (hker : ∀ h ∈ axialFields A L N o, (∀ p, curlC (Pi.single · 1) h p = 0) →
      linearAverageC L N h = 0 → h = 0)
    (Z : axialFields A L N o) (hZ : fderiv ℂ (axialConstraint A L N o) 0 Z = 0)
    (hZW : ∀ W, fderiv ℂ (axialConstraint A L N o) 0 W = 0 →
      fderiv ℂ (fderiv ℂ (axialWilson A L N o τ)) 0 Z W = 0) : Z = 0 := by
  rw [fderiv_axialConstraint_zero_apply] at hZ
  set W : axialFields A L N o := ⟨fun l ↦ star ((Z : LatticeLink (ι → ZMod (L * N)) ι → A) l),
    star_mem_axialFields o Z.2⟩ with hW
  have hWQ : fderiv ℂ (axialConstraint A L N o) 0 W = 0 := by
    rw [fderiv_axialConstraint_zero_apply]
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

/-- **The background field at the flat field** (T. Bałaban, CMP 102 (1985), Theorem 1 and
Proposition 9, in exponential coordinates near the flat field, on the torus `(ℤ/LN)^ι` with one
averaging step; the constants are not quantified). Let `τ` be a faithful positive trace on a
finite-dimensional C⋆-algebra `A` (`A = M_n(ℂ)`, `τ = Tr`: the gauge group `U(n)`), and assume
the linear input at the flat field: the linearised block average `Q` is onto from the axial
fields, and the closed axial fields with `Q h = 0` vanish. Then there is `ψ = (Z, λ)`, analytic
at `0` with `ψ 0 = (0, 0)`, such that for coarse data `b` near `0` (complex: `V = exp (i b)` in
`G^c` near `1`) the axial field `Z b` satisfies the constraint `-i log M(exp (i Z b)) = b` and is
a critical point of the holomorphic Wilson action on the constraint set, with Lagrange multiplier
`λ b`; near `(0, 0, 0)` these are the only constrained critical points. -/
theorem exists_backgroundField [FiniteDimensional ℂ A] (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (a * star a)) (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    (hsurj : ∀ B : LatticeLink (ι → ZMod N) ι → A, ∃ h ∈ axialFields A L N o,
      linearAverageC L N h = B)
    (hker : ∀ h ∈ axialFields A L N o, (∀ p, curlC (Pi.single · 1) h p = 0) →
      linearAverageC L N h = 0 → h = 0) :
    ∃ ψ : (LatticeLink (ι → ZMod N) ι → A) →
        axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A),
      ψ 0 = (0, 0) ∧ AnalyticAt ℂ ψ 0 ∧
      (∀ᶠ b in 𝓝 0, axialConstraint A L N o (ψ b).1 = b ∧
        fderiv ℂ (axialWilson A L N o τ) (ψ b).1 =
          (ψ b).2 ∘L fderiv ℂ (axialConstraint A L N o) (ψ b).1) ∧
      ∀ᶠ p in 𝓝 ((0, (0, 0)) : (LatticeLink (ι → ZMod N) ι → A) ×
          (axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A))),
        (axialConstraint A L N o p.2.1 = p.1 ∧ fderiv ℂ (axialWilson A L N o τ) p.2.1 =
          p.2.2 ∘L fderiv ℂ (axialConstraint A L N o) p.2.1) ↔ ψ p.1 = p.2 := by
  have hsurj' : Function.Surjective (fderiv ℂ (axialConstraint A L N o) 0) := fun B ↦ by
    obtain ⟨h, hh, hQ⟩ := hsurj B
    exact ⟨⟨h, hh⟩, by rw [fderiv_axialConstraint_zero_apply]; exact hQ⟩
  have h := AnalyticAt.exists_constrainedCritical (analyticAt_axialWilson (L := L) (N := N) o τ 0)
    (analyticAt_axialConstraint_zero o) (fderiv_axialWilson_zero o τ) hsurj'
    (axial_nondegenerate o τ hτ hpos hfaith hker)
  rw [axialConstraint_zero] at h
  exact h

end Main

end LatticeGauge
