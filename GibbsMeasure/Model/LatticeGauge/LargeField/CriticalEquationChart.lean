/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationFlat
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauMinimizerChartRegime

/-!
# CMP 102 Proposition 5 at the chart of the twisted fields

T. Bałaban, CMP 102 (1985), 277, (47), (74), (82): on the chart `x ↦ exp (i (x - H D x)) W` the
Wilson action is the real part of the functional `𝔉` of (74) where `x - H D x` is Hermitian and
in the Landau gauge; with (45) and (48) the chart maps the real fibre of the rows (75)–(76)
into the space (19)–(21), and Proposition 5 (112) follows there from the premises of (111).

* `Multiscale.re_add_half_sub_eq_plaquetteAction_twistField_of_landau`: for `P = Δ_π`, a
  Hermitian Landau field `Z` has `Re (𝒜(Z) + (P Z Z - 𝒜″(0) Z Z) / 2) = A(exp (i Z) W)`;
* `Multiscale.plaquetteAction_twistField_realPart_eq_re_of_landau`: the same at
  `Z = T (B - H D B)` for the functional `𝔉` of the lift;
* `Multiscale.exists_ne_zero_isSelfAdjoint_landau_flat`: a nonzero Hermitian Landau field at the
  flat background;
* `Multiscale.exists_linearizingMap_landau_covariantGrad_of_mem_domainRegularSet`:
  (45) and (48) at the lift on the class (14);
* `Multiscale.exists_add_dualGradient_eq_zero_of_critical_twistField_covariantGrad`:
  Proposition 5 (112) on the space (19)–(21), reduced to the operator premises of (111) and
  the reality of the chart.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The functional (74) on a Hermitian Landau field** (CMP 102, (74), (76)): for `P = Δ_π` and
Hermitian `Z` with coordinates `R D⋆ z = 0`, `Re (𝒜(Z) + (P Z Z - 𝒜″(0) Z Z) / 2)` is the Wilson
action of `exp (i Z) W` at the real part of the trace. -/
theorem re_add_half_sub_eq_plaquetteAction_twistField_of_landau (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (P : (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] ℂ)
    (hP : ∀ Z Z', P Z Z' = (fun r : ((ι → ZMod n) × ι) × κ ↦
        b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
      (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2))
    (Z : LatticeLink (ι → ZMod n) ι → A) (hZ : ∀ l, IsSelfAdjoint (Z l))
    (hL : multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) = 0) :
    (weightedWilsonActionC (Pi.single · 1) (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (fun _ ↦ 1) W Z + (1 / 2 : ℂ) * (P Z Z - fderiv ℂ (fderiv ℂ (weightedWilsonActionC
          (Pi.single · 1) (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W))
            0 Z Z)).re =
      plaquetteAction (Pi.single · 1) τᵣ univ (twistField W fun l ↦ realPart (Z l)) := by
  have hcz : (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) =
      fun r ↦ ((b.repr (realPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ) :=
    funext fun r ↦ by
      rw [Module.Basis.ofSelfAdjoint_repr_apply, (hZ _).imaginaryPart]
      simp
  rw [hcz] at hL
  have him : multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) = 0 := by
    have h0 : (fun r : ((ι → ZMod n) × ι) × κ ↦
        ((b.repr (imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) = 0 :=
      funext fun r ↦ by simp [(hZ _).imaginaryPart]
    rw [h0, mulVec_zero, mulVec_zero]
  have hPZ : P Z Z = fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W)) 0 Z Z :=
    apply_self_eq_fderiv_fderiv_wilsonActionC_of_landau b τ htr hb L k Ω W Q' a P hP Z hL him
  have hcoe : (fun l ↦ ((realPart (Z l) : selfAdjoint A) : A)) = Z :=
    funext fun l ↦ (hZ l).coe_realPart
  have hW := wilsonActionC_smul_coe_eq_plaquetteAction_twistField
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
    (map_star_of_forall_mul_star_nonneg (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) W (fun l ↦ realPart (Z l)) 1
  rw [one_smul, one_smul, hcoe] at hW
  have hW' : weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W Z =
      (plaquetteAction (Pi.single · 1) τᵣ univ (twistField W fun l ↦ realPart (Z l)) : ℂ) := hW
  rw [hPZ, sub_self, mul_zero, add_zero, hW', Complex.ofReal_re]

/-- **The action premise of Proposition 5 at the chart of the twisted fields** (CMP 102, (47),
(74), (82)): for `P = Δ_π` and the functional `𝔉` of the lift, if `Z = T (B - H D B)` is
Hermitian with Landau coordinates, the Wilson action of `exp (i Z) W` is `Re 𝔉 B`. -/
theorem plaquetteAction_twistField_realPart_eq_re_of_landau {Xs Y : Type*}
    [NormedAddCommGroup Xs] [NormedSpace ℂ Xs] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (P : (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] ℂ)
    (hP : ∀ Z Z', P Z Z' = (fun r : ((ι → ZMod n) × ι) × κ ↦
        b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
      (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2))
    (T : Xs →L[ℂ] (LatticeLink (ι → ZMod n) ι → A)) (H : Y →L[ℂ] Xs) (Dl Φ : Xs → Y) (B : Xs)
    (hZ : ∀ l, IsSelfAdjoint (T (B - H (Dl B)) l))
    (hL : multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦
          b.ofSelfAdjoint.repr (T (B - H (Dl B)) ⟨r.1.1, r.1.2⟩) r.2) = 0) :
    let Act := weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
    let V : Xs → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
      (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
      (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
      Act 0 - fderiv ℂ Act 0 (T B) -
      (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
    plaquetteAction (Pi.single · 1) τᵣ univ (twistField W fun l ↦ realPart (T (B - H (Dl B)) l)) =
      (Act 0 + fderiv ℂ Act 0 (T B) + (1 / 2 : ℂ) * (P (T B) (T B) -
        fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) + V B).re := by
  intro Act V
  simp only [Act, V]
  rw [← re_add_half_sub_eq_plaquetteAction_twistField_of_landau b τ htr hb L k Ω W Q' a P hP _
    hZ hL]
  congr 1
  ring

/-- **Witness of `plaquetteAction_twistField_realPart_eq_re_of_landau`**: at depth one, the
constant domains `Ω_j = (ℤ/n)⁴`, `W = 1` and every large torus, `P = Δ_π` exists and some nonzero
Hermitian field has Landau coordinates. Exercises: (i) PREMISE SATISFIABILITY of `hP`, `hZ`, `hL`
together at `Z ≠ 0` (in the chart, `T = id` and `H = 0`); a curved background is not shown. -/
theorem exists_ne_zero_isSelfAdjoint_landau_flat [Nonempty κ] (hι : Fintype.card ι = 4)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (N : ℕ) [NeZero N]
    (hN1 : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (hN2 : 2 * (8 * Fintype.card ι + 6 + 1) ≤ N) :
    ∃ (P : (LatticeLink (ι → ZMod (towerSize L N 1)) ι → A) →L[ℂ]
        (LatticeLink (ι → ZMod (towerSize L N 1)) ι → A) →L[ℂ] ℂ)
      (Z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A),
      (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (gaugeComplementHessian L 1 (fun _ ↦ univ) b τ htr hb 1
            (cellKernelMatrix L 1 (fun _ ↦ univ) (fun c z ↦ gaugeAverageKernel L N 1
              contourFamily 1 (fun _ ↦ univ) 1 c z 𝒜)) a *ᵥ
          fun r : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) ∧
      Z ≠ 0 ∧ (∀ l, IsSelfAdjoint (Z l)) ∧
      multiscaleLandauProjection univ L 1 (fun _ ↦ univ)
        (fun l ↦ 𝒜 ((1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) l))
        (cellKernelMatrix L 1 (fun _ ↦ univ) (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1
          (fun _ ↦ univ) 1 c z 𝒜)) a *ᵥ
      (((torusDiffMatrix (fun l ↦
          𝒜 ((1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) l))).submatrix id
            Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) = 0 := by
  refine (exists_ne_zero_dotProduct_gaugeComplementHessian_flat b τ htr hb hι hL ha).elim
    fun ϱ₀ HP ↦ ?_
  refine (HP N 1 rfl hN1 hN2 ϱ₀ (fun _ ↦ univ) le_rfl rfl 1 rfl _ rfl _ rfl _ rfl).elim
    fun v hv ↦ ?_
  obtain ⟨Zs, hZs⟩ : ∃ Zs : LatticeLink (ι → ZMod (towerSize L N 1)) ι → selfAdjoint A,
      ∀ l c, b.repr (Zs l) c = v ((l.site, l.dir), c) :=
    ⟨fun l ↦ b.repr.symm (Finsupp.equivFunOnFinite.symm fun c ↦ v ((l.site, l.dir), c)),
      fun l c ↦ by simp⟩
  obtain ⟨P, -, hPs, -⟩ := exists_clm_symm_eq_gaugeComplementHessian_dotProduct_of_landau
    (ι := ι) (n := towerSize L N 1) L 1 (fun _ ↦ univ) b τ htr hb 1
    (cellKernelMatrix L 1 (fun _ ↦ univ)
      (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 (fun _ ↦ univ) 1 c z 𝒜)) a
  refine ⟨P, fun l ↦ (Zs l : A), apply_eq_dotProduct_gaugeComplementHessian_of_map_starRingEnd
      (ι := ι) (n := towerSize L N 1) L 1 (fun _ ↦ univ) b τ htr hb 1
      (map_starRingEnd_cellKernelMatrix_gaugeAverageKernel (ι := ι) (L := L) (N := N) (K := 1)
        b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb contourFamily 1 (fun _ ↦ univ) 1) a P hPs,
    fun h ↦ hv.1 (funext fun r ↦ ?_), fun l ↦ (Zs l).property, ?_⟩
  · have h1 := hZs ⟨r.1.1, r.1.2⟩ r.2
    have h3 : Zs ⟨r.1.1, r.1.2⟩ = 0 := Subtype.ext (congrFun h ⟨r.1.1, r.1.2⟩)
    rw [h3] at h1
    simpa using h1.symm
  · have h2 : (fun r : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦
        b.ofSelfAdjoint.repr ((Zs ⟨r.1.1, r.1.2⟩ : selfAdjoint A) : A) r.2) =
        fun r ↦ (v r : ℂ) :=
      funext fun r ↦ by
        rw [Module.Basis.ofSelfAdjoint_repr_apply, selfAdjoint.realPart_coe,
          selfAdjoint.imaginaryPart_coe, hZs]
        simp
    beta_reduce
    rw [h2, hv.2.2.1, mulVec_zero]

/-- **The fibre premise at a chart that linearises the constraints** (CMP 102, (47)–(48), (76)):
let `Ψ x = T (x - H (D x))` with `Q (Ψ x) = Φ′ x` on a ball and `M (Ψ x) = M (T x)`, `D`
continuous at `x₀`, and let the fibres of `G` lie in those of `Φ′` and of `M ∘ T`. Near `x₀`, `Ψ`
maps the fibre of `G` through `x₀` into an open set containing `Ψ x₀` and into the fibre of
`(Q, M)` through `Ψ x₀`. -/
theorem eventually_mem_and_eq_of_linearizing_chart {X Y E Yc V Zc : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (T : X →L[ℂ] E) (H : Y →L[ℂ] X) {D : X → Y}
    {Q : E → Yc} {M : E → V} {Φ' : X → Yc} {G : X → Zc} {x₀ : X} {r : ℝ}
    (hx₀ : x₀ ∈ Metric.ball 0 r) (hD : ContinuousAt D x₀)
    (hQ : ∀ x ∈ Metric.ball 0 r, Q (T (x - H (D x))) = Φ' x)
    (hM : ∀ x, M (T (x - H (D x))) = M (T x))
    (hG : ∀ x, G x = G x₀ → Φ' x = Φ' x₀ ∧ M (T x) = M (T x₀)) {R : Set E} (hR : IsOpen R)
    (hR₀ : T (x₀ - H (D x₀)) ∈ R) :
    ∀ᶠ x in 𝓝 x₀, G x = G x₀ → T (x - H (D x)) ∈ R ∧
      (Q (T (x - H (D x))), M (T (x - H (D x)))) =
        (Q (T (x₀ - H (D x₀))), M (T (x₀ - H (D x₀)))) := by
  have hΨ : ContinuousAt (fun x ↦ T (x - H (D x))) x₀ :=
    T.continuous.continuousAt.comp (continuousAt_id.sub (H.continuous.continuousAt.comp hD))
  filter_upwards [hΨ.preimage_mem_nhds (hR.mem_nhds hR₀), Metric.isOpen_ball.mem_nhds hx₀]
    with x hxR hxr hGx
  refine ⟨hxR, ?_⟩
  rw [hQ x hxr, hQ x₀ hx₀, (hG x hGx).1, hM x, hM x₀, (hG x hGx).2]

open scoped Matrix.Norms.L2Operator in
/-- **Proposition 3 at the lift of `H_π` on the class (14)** (T. Bałaban, CMP 102 (1985), 277,
(45), (47)–(48)): in the regime of
`exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette`, at every background of the
class (14) at a constant `α ≤ α_*`, the linearising map `D` is holomorphic on the ball of radius
`r`, `Φ(A′ - H D(A′)) = Φ′(0) A′` there ((48)), and `R D⋆ (A′ - H D(A′)) = R D⋆ A′` ((45)). -/
theorem exists_linearizingMap_landau_covariantGrad_of_mem_domainRegularSet
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ r αs ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
          ScaledSup.equiv S
        let H := retainedLift S b (retainedBonds L N K Ω) H₀
        AnalyticOnNhd ℂ Dl (Metric.ball 0 r) ∧
        (∀ x ∈ Metric.ball (0 : ScaledSup S) r,
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (T (x - H (Dl x))) =
            fderiv ℂ Φ 0 x) ∧
        ∀ x : ScaledSup S, (Rℓ * Dᴴ) *ᵥ (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (T (x - H (Dl x)) ⟨r.1.1, r.1.2⟩) r.2) =
          (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2 := by
  have hL1 : 1 ≤ L := by omega
  refine (exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun _μ h ↦ h.elim fun _B₀ h ↦ h.elim fun _B₁ h ↦
      h.elim fun _η₀ h ↦ h.elim fun _η₁ h ↦ h.elim fun _C₂ h ↦ h.elim fun _C h ↦ h.elim fun rc h ↦
        h.elim fun εc h ↦ h.elim fun εJc h ↦ h.elim fun ϱc h ↦ h.elim fun νc HC ↦ ?_
  obtain ⟨-, -, -, -, -, -, -, hrc, hεc, hεJc, HC⟩ := HC
  have hCπ0 : 0 < ‖proj‖ + 1 := by positivity
  have hd1 : 0 < (‖proj‖ + 1) * (1 + Fintype.card ι) := by positivity
  refine ⟨rc, min εc (min 1 (εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι)))), ϱc, νc, hrc,
    lt_min hεc (lt_min one_pos (div_pos hεJc hd1)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  have hαc : α ≤ εc := hαα.trans (min_le_left _ _)
  have hεJ0 : 0 ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) := by positivity
  have hJc : (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) ≤ εJc := by
    have hαone : α ≤ 1 := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hαJ : α ≤ εJc / ((‖proj‖ + 1) * (1 + Fintype.card ι)) :=
      hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h0 : (Fintype.card ι : ℝ) * α ≤ Fintype.card ι := by
      simpa using mul_le_mul_of_nonneg_left hαone hd
    have h1 : α * (1 + Fintype.card ι * α) ≤ α * (1 + Fintype.card ι) :=
      mul_le_mul_of_nonneg_left (by linarith) hα
    have h2 : α * ((‖proj‖ + 1) * (1 + Fintype.card ι)) ≤ εJc := (le_div_iff₀ hd1).1 hαJ
    calc (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))
        ≤ (‖proj‖ + 1) * (α * (1 + Fintype.card ι)) := mul_le_mul_of_nonneg_left h1 hCπ0.le
      _ = α * ((‖proj‖ + 1) * (1 + Fintype.card ι)) := by ring
      _ ≤ εJc := h2
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) hL1 hα (fun _ _ ↦ le_rfl) hW
  have hWc := LargeField.domainRegularSet_plaquetteDivergence_subset_current
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) hα proj (C := ‖proj‖ + 1)
    (by linarith) hCπ0 hW
  have hJ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
        (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) / layerScale L K Ω l.site ^ 3 :=
    norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
      (εl := fun _ ↦ (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)))
      (c := (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α))) hL1 hεJ0 (fun _ _ ↦ le_rfl) hWc
  have hsp := HC N K Mc hN ϱ Ω hΩ hϱ W α hα hαc hWp _ hεJ0 hJc hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ H₀ hH₀ S hS
  intro Φ Dl T H
  refine ⟨hsp.2.2.2.2.1, fun x hx ↦ (hsp.2.2.2.2.2.1 x hx).1, fun x ↦ ?_⟩
  have hv : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (T (x - H (Dl x)) ⟨r.1.1, r.1.2⟩) r.2) =
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) -
      fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
        (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ (Dl x)) ⟨r.1.1, r.1.2⟩)
          r.2 :=
    funext fun r ↦ by
      simp only [T, H, map_sub, Pi.sub_apply, Finsupp.coe_sub, ContinuousLinearEquiv.coe_coe,
        ScaledSup.equiv_apply]
  rw [hv, Matrix.mulVec_sub, hH₀, mulVec_repr_toFun_retainedLift_eq_zero_of_mul_eq_zero S b _
    (Rℓ * Dᴴ) _ _ _ hsp.2.1 (Dl x), sub_zero]

open scoped Matrix.Norms.L2Operator in
/-- **Reduction of CMP 102 Proposition 5 (112) on the space (19)–(21) to the operator premises
and the reality of the chart** (T. Bałaban, CMP 102 (1985), 277, (19)–(21), (47)–(48),
(74)–(76), (99)–(112)): in the regime of
`exists_add_dualGradient_eq_zero_of_critical_chart_covariantGrad`, let the Wilson action of
`exp (i Z) W` be critical at `Z = A′ - H D(A′)` among the Hermitian `Z` of an open class (19)
with `Q(W, Z) = B` (20) and `R D⋆ Z = 0` (21). If the fibre of `G` through `A′` lies in those of
`Φ′(0)` and `R D⋆` (as for the rows (75)–(76)) and the chart maps its real points near `A′` to
Hermitian fields, then, with `𝔊`, the nondegeneracy, `σ` and the reality of `𝔉′(A′)` as there,
`A′ = A₁ + H₁ B` with `A₁` a solution of (111) in (104), and the critical field is
`A₁ + H₁ B - H D(A₁ + H₁ B)` ((112)). -/
theorem exists_add_dualGradient_eq_zero_of_critical_twistField_covariantGrad
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ r αs ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let Act := weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          let H := retainedLift S b (retainedBonds L N K Ω) H₀
          let V : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
            (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
            (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
              (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
            Act 0 - fderiv ℂ Act 0 (T B) -
            (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
            ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
              (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
              (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (T x) (T δ) +
            P (T δ) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
              fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
          let 𝔉 : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T B) +
            (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) +
            V B
          ∀ {Zc : Type*} [NormedAddCommGroup Zc] [NormedSpace ℂ Zc] (G : ScaledSup S →L[ℂ] Zc)
            (ε₃ : ℝ), ε₃ ≤ r → ∀ A' : ScaledSup S, ‖A'‖ < ε₃ →
          ∀ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) →
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) →
            (∀ x, G x = 0 → (∀ δ, G δ = 0 → β δ x = 0) → x = 0) →
          ∀ σ : ScaledSup S →ₗ⋆[ℂ] ScaledSup S, (∀ x, σ (σ x) = x) → σ A' = A' →
            (∀ x, G x = 0 → G (σ x) = 0) →
            (∀ δ, G δ = 0 → fderiv ℂ 𝔉 A' (σ δ) = starRingEnd ℂ (fderiv ℂ 𝔉 A' δ)) →
            (∀ x, G x = G A' → fderiv ℂ Φ 0 x = fderiv ℂ Φ 0 A' ∧
              (Rℓ * Dᴴ) *ᵥ (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T x ⟨r.1.1, r.1.2⟩) r.2) =
              (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (T A' ⟨r.1.1, r.1.2⟩) r.2) →
            (∀ᶠ x in 𝓝 A', σ x = x → G x = G A' → ∀ l, IsSelfAdjoint (T (x - H (Dl x)) l)) →
          ∀ (R : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
            (Bd : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A), IsOpen R →
            IsCriticalConfiguration id
              (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
                plaquetteAction (Pi.single · 1) τᵣ univ (twistField W fun l ↦ realPart (Z l)))
              (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
                (structureNewCoordC contourFamily W (retainedBonds L N K Ω) Z,
                  (Rℓ * Dᴴ) *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                    b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2))
              ({Z | ∀ l, IsSelfAdjoint (Z l)} ∩ R) (Bd, 0) (T (A' - H (Dl A'))) →
            ∃ A₁ HB : ScaledSup S, A₁ + HB = A' ∧ G HB = G A' ∧ (∀ δ, G δ = 0 → β δ HB = 0) ∧
              G A₁ = 0 ∧ (‖HB‖ < ε₃ → ‖A₁‖ < 2 * ε₃) ∧
              A₁ + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                  ((fderiv ℂ Act 0).comp T)) +
                𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) (fderiv ℂ V (A₁ + HB))) = 0 ∧
              T (A' - H (Dl A')) = T (A₁ + HB - H (Dl (A₁ + HB))) := by
  refine (exists_add_dualGradient_eq_zero_of_critical_chart_covariantGrad (ι := ι) b τ htr hb
    hL ha proj hproj).elim fun r₁ h ↦ h.elim fun αs₁ h ↦ h.elim fun ϱs₁ h ↦
      h.elim fun νs₁ h ↦ ?_
  refine (exists_linearizingMap_landau_covariantGrad_of_mem_domainRegularSet
    (ι := ι) b τ htr hb hL ha proj hproj).elim fun r₂ h' ↦ h'.elim fun αs₂ h' ↦
      h'.elim fun ϱs₂ h' ↦ h'.elim fun νs₂ h' ↦ ?_
  refine ⟨min r₁ r₂, min αs₁ αs₂, max ϱs₁ ϱs₂, max νs₁ νs₂, lt_min h.1 h'.1,
    lt_min h.2.1 h'.2.1, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V Y₃ β 𝔉 Zc _ _ G ε₃ hε₃ A' hA' 𝔊 h𝔊K h𝔊 hβ σ hσ hσA hGσ hreal hG
    hZ R Bd hR hU
  have hc := h'.2.2 N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ)
    W α hα (hαα.trans (min_le_right _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
  have hA'r : A' ∈ Metric.ball (0 : ScaledSup S) r₂ :=
    mem_ball_zero_iff.2 (hA'.trans_le (hε₃.trans (min_le_right _ _)))
  have hDA : AnalyticAt ℂ Dl A' := hc.1 A' hA'r
  have hev := eventually_mem_and_eq_of_linearizing_chart T H (D := Dl)
    (Q := structureNewCoordC contourFamily W (retainedBonds L N K Ω))
    (M := fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦ (Rℓ * Dᴴ) *ᵥ
      fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2)
    hA'r hDA.continuousAt hc.2.1 hc.2.2 hG hR hU.1.2
  refine h.2.2 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα
    (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G ε₃
    (hε₃.trans (min_le_left _ _)) A' hA' 𝔊 h𝔊K h𝔊 hβ σ hσ hσA hGσ hreal id _ _ _ _
    (fun x ↦ T (x - H (Dl x))) hU ?_ ?_ ?_
  · filter_upwards [hev, hZ] with x h1 h2 hσx hGx
    exact ⟨Set.mem_inter (h2 hσx hGx) (h1 hGx).1, (h1 hGx).2.trans hU.2.1⟩
  · intro δ _ _
    have hΨd : DifferentiableAt ℂ (fun x ↦ T (x - H (Dl x))) A' :=
      T.differentiableAt.comp A' (differentiableAt_id.sub
        (H.differentiableAt.comp A' hDA.differentiableAt))
    have hγ : HasDerivAt (fun t : ℝ ↦ A' + (t : ℂ) • δ) δ 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.smul_const δ).const_add A'
      simpa using h1
    exact ((hΨd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hγ
      (by simp)).differentiableAt
  · filter_upwards [hev, hZ] with x h1 h2 hσx hGx
    have hLx : (Rℓ * Dᴴ) *ᵥ (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (T (x - H (Dl x)) ⟨r.1.1, r.1.2⟩) r.2) = 0 :=
      (congrArg Prod.snd (h1 hGx).2).trans (congrArg Prod.snd hU.2.1)
    have hL' : multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a *ᵥ
        (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ
          fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (T (x - H (Dl x)) ⟨r.1.1, r.1.2⟩) r.2) = 0 := by
      rw [← hRℓ, ← hD, Matrix.mulVec_mulVec]
      exact hLx
    exact plaquetteAction_twistField_realPart_eq_re_of_landau b τ htr hb L K Ω W Q' a P hP T H
      Dl Φ x (h2 hσx hGx) hL'

/-- info:
'LatticeGauge.Multiscale.eventually_mem_and_eq_of_linearizing_chart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eventually_mem_and_eq_of_linearizing_chart

/-- info:
'LatticeGauge.Multiscale.exists_linearizingMap_landau_covariantGrad_of_mem_domainRegularSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_linearizingMap_landau_covariantGrad_of_mem_domainRegularSet

/-- info:
'LatticeGauge.Multiscale.exists_add_dualGradient_eq_zero_of_critical_twistField_covariantGrad'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_add_dualGradient_eq_zero_of_critical_twistField_covariantGrad

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.re_add_half_sub_eq_plaquetteAction_twistField_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.re_add_half_sub_eq_plaquetteAction_twistField_of_landau

/-- info:
'LatticeGauge.Multiscale.plaquetteAction_twistField_realPart_eq_re_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.plaquetteAction_twistField_realPart_eq_re_of_landau

/-- info:
'LatticeGauge.Multiscale.exists_ne_zero_isSelfAdjoint_landau_flat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_ne_zero_isSelfAdjoint_landau_flat
