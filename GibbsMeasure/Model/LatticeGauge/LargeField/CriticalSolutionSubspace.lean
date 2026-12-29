/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOperatorLiftSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.GradientField
public import GibbsMeasure.Model.LatticeGauge.LargeField.RemainderGradientSubspace

/-!
# The small solution of the critical equation on a colour subspace

T. Bałaban, CMP 102 (1985), 277, (111)–(121), Proposition 6, pp. 294–296, at a real subspace `𝔤`
of the self-adjoint elements which is invariant under the conjugations, for every `L ≥ 2`: the
equation (111) has exactly one small solution, analytic in the offset (103), and on the fibre of an
offset orthogonal to the constrained fields it gives the only critical configuration of the
functional near the offset.

Invariant means invariant under the conjugations by all unitaries of `A`. In the complex `N × N`
matrices the traceless self-adjoint matrices, all self-adjoint matrices and the real scalars are
invariant; the Lie algebra of a general closed subgroup of `U(N)`, such as `SO(2)`, is not.

* `exists_analyticOnNhd_solution_of_inverse_on_constrained`: from an inverse on the tangent fields;
* `exists_analyticOnNhd_criticalEquation_solution_subrepresentation`: a background of size `ε₁`;
* `exists_analyticOnNhd_criticalEquation_solution_of_le_mul_subrepresentation`: Proposition 6, a
  background of size `C₁ B₃ ε₁`.

The minimum of the action on the slice (`exists_minimum_landauSlice_subrepresentation`) is proved by
convexity; it uses the operators of this file, not Proposition 6.
-/

@[expose] public section

open Finset Matrix Metric
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

section Abstract

variable {A κ Λ η₁ η₂ Y : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A] [Fintype κ] [DecidableEq κ] [Fintype Λ] [DecidableEq Λ]
  [Fintype η₁] [Fintype η₂] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {𝔤 : Submodule ℝ A}
  (b : Module.Basis κ ℝ 𝔤) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
  (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ i j, (τ ((b i : A) * b j)).re = if i = j then 1 else 0)
  (S : ScaledSupData ℂ Λ η₁ A) (T : ScaledSupData ℂ Λ η₂ A)

local notation "gradB" => ScaledSup.dualGradient S T (fun i ↦ (b i : A))

include h𝔤 htr hb in
/-- **The small solution of the critical equation from an inverse on a class of tangent fields**:
let `con` be the fields of the kernel of a bounded operator, with values in the complex span of `𝔤`,
and `𝔊` an operator with values in `con` which inverts on `con` the form `β` of the quadratic part
`½ (P x x - J' (Q x x))` for the trace pairing. For an analytic `V` with quadratically bounded
gradient and `‖𝔊 ∇J‖ ≤ j` the equation `z + 𝔊 ∇J + 𝔊 ∇V(z + H) = 0` has one solution `ξ(H)` with
`‖z‖ < ε₄` for `‖H‖ < r`, analytic in `H`. It is `0` at `H = 0` only if `J` vanishes on `con`. For
`H` orthogonal to `con` and every constraint with the kernel `con`, `ξ(H) + H` is on the fibre of
`H` the only critical configuration within `ε₄` of `H`. -/
theorem exists_analyticOnNhd_solution_of_inverse_on_constrained
    (P : ScaledSup S →L[ℂ] ScaledSup S →L[ℂ] ℂ) (J' : Y →L[ℂ] ℂ)
    (Q : ScaledSup S →L[ℂ] ScaledSup S →L[ℂ] Y) {con : ScaledSup S → Prop}
    (hcon : ∀ x, con x → ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A))
    {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℂ Z₀] (G₀ : ScaledSup S →L[ℂ] Z₀)
    (hG₀ : ∀ x, G₀ x = 0 ↔ con x) (𝔊 : ScaledSup T →L[ℂ] ScaledSup S) (h𝔊c : ∀ w, con (𝔊 w))
    (h𝔊 : ∀ δ, con δ → ∀ w,
      (1 / 2 : ℂ) * (P (𝔊 w) δ + P δ (𝔊 w) - J' (Q (𝔊 w) δ + Q δ (𝔊 w))) =
        ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun w l))
    (c : ℂ) (J : ScaledSup S →L[ℂ] ℂ) {V : ScaledSup S → ℂ} {a C B k j r ε₄ : ℝ} (ha : 0 < a)
    (hV : AnalyticOnNhd ℂ V (ball 0 a))
    (hgrad : ∀ x ∈ ball (0 : ScaledSup S) a, ‖gradB (fderiv ℂ V x)‖ ≤ C * ‖x‖ ^ 2)
    (hC : 0 ≤ C) (hB : ‖𝔊‖ ≤ B) (hk : 0 ≤ k) (hj : 0 < j) (hJ : ‖𝔊 (gradB J)‖ ≤ j)
    (hr : 0 < r) (hrj : r ≤ k * j) (h2 : 2 * j ≤ ε₄)
    (hε₄ : ε₄ ≤ min (a / (4 * (1 + k)))
      (1 / (8 * B * C * ((1 + k) ^ 2 + (1 + k) + k ^ 2) + 1))) :
    ∃ ξ : ScaledSup S → ScaledSup S, AnalyticOnNhd ℂ ξ (ball 0 r) ∧
      (ξ 0 = 0 → ∀ x, con x → J x = 0) ∧
      ∀ H ∈ ball (0 : ScaledSup S) r, con (ξ H) ∧ ‖ξ H‖ < ε₄ ∧ ‖ξ H‖ < 3 * j ∧
        ξ H + 𝔊 (gradB J) + 𝔊 (gradB (fderiv ℂ V (ξ H + H))) = 0 ∧
        (∀ z : ScaledSup S, ‖z‖ < ε₄ →
          z + 𝔊 (gradB J) + 𝔊 (gradB (fderiv ℂ V (z + H))) = 0 → z = ξ H) ∧
        ∀ {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] (G : ScaledSup S →L[ℂ] Z),
          (∀ x, G x = 0 ↔ con x) →
          (∀ δ, con δ → (1 / 2 : ℂ) * (P H δ + P δ H - J' (Q H δ + Q δ H)) = 0) → ∀ ε₃ ≤ a,
          ∀ x : ScaledSup S, ‖x‖ < ε₃ → G x = G H →
            ((IsCriticalConfiguration id (fun z ↦
              (c + J z + (1 / 2 : ℂ) * (P z z - J' (Q z z)) + V z).re)
              G (ball 0 ε₃) (G x) x ∧ ‖x - H‖ < ε₄) ↔ x = ξ H + H) := by
  obtain ⟨ξ, hξan, hξ⟩ := exists_analyticOnNhd_isCriticalConfiguration_re_iff_eq_add_of_mem_span
    b h𝔤 τ htr hb S T P J' Q G₀ (fun x hx ↦ hcon x ((hG₀ x).1 hx)) 𝔊 (fun w ↦ (hG₀ _).2 (h𝔊c w))
    (fun δ hδ w ↦ h𝔊 δ ((hG₀ δ).1 hδ) w) c J hV hgrad hC hB hk hj hJ hr hrj (ε₃ := a) le_rfl h2 hε₄
  refine ⟨ξ, hξan, fun hξ0 x hx ↦ ?_, fun H hH ↦ ?_⟩
  · -- at the zero solution `𝔊 ∇J = 0`
    have h4 := (hξ 0 (mem_ball_self hr)).2.2.2.1
    have hg0 : gradB (fderiv ℂ V 0) = 0 :=
      norm_le_zero_iff.1 ((hgrad 0 (mem_ball_self ha)).trans_eq (by
        rw [norm_zero, zero_pow two_ne_zero, mul_zero]))
    rw [hξ0, add_zero, hg0, map_zero, add_zero, zero_add] at h4
    have h5 := sum_trace_mul_toFun_dualGradient_of_mem_span b h𝔤 τ htr hb S T J x (hcon x hx)
    refine h5.symm.trans ((h𝔊 x hx (gradB J)).symm.trans ?_)
    have h6 := h𝔊 x hx 0
    rw [map_zero] at h6
    rw [h4, h6]
    exact Finset.sum_eq_zero fun l _ ↦ (congrArg τ (mul_zero _)).trans (map_zero τ)
  obtain ⟨h1, h2', h3, h4, h5, -⟩ := hξ H hH
  refine ⟨(hG₀ _).1 h1, h2', h3, h4, h5, fun {Z} _ _ G hG hβH ε₃ hε₃ x hx hGx ↦ ?_⟩
  have hcr := (existsUnique_and_isCriticalConfiguration_iff_of_mem_span b h𝔤 τ htr hb S T
    P J' Q G (fun x hx ↦ hcon x ((hG x).1 hx)) 𝔊 (fun w ↦ (hG _).2 (h𝔊c w))
    (fun δ hδ w ↦ h𝔊 δ ((hG δ).1 hδ) w) c J
    (hV x (mem_ball_zero_iff.2 (hx.trans_le hε₃))).differentiableAt
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx))).2 H hGx.symm
      (fun δ hδ ↦ hβH δ ((hG δ).1 hδ))
  constructor
  · rintro ⟨hc1, hc2⟩
    exact sub_eq_iff_eq_add.1 (h5 (x - H) hc2 (by rw [sub_add_cancel]; exact hcr.1 hc1))
  · rintro rfl
    refine ⟨hcr.2 ?_, by rw [add_sub_cancel_right]; exact h2'⟩
    rw [add_sub_cancel_right]
    exact h4

end Abstract

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

/-- **The small solution of the critical equation at a background of size `ε₁`**: the statement of
`exists_analyticOnNhd_criticalEquation_solution_of_le_mul_subrepresentation` with `α ≤ ε₁` instead
of `α ≤ C₁ B₃ ε₁`, for constants with `C_J ≤ C₁ B₃`. -/
theorem exists_analyticOnNhd_criticalEquation_solution_subrepresentation [Nontrivial A] [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B₁ CJ C₄ a₃ η₁ αs ϱs : ℝ, ∃ νs : ℕ, 0 < B₁ ∧ 0 ≤ CJ ∧ 0 ≤ C₄ ∧ 0 < a₃ ∧ 0 < η₁ ∧ 0 < αs ∧
    ∀ C₁ B₃ : ℝ, 0 < C₁ → 0 < B₃ → CJ ≤ C₁ * B₃ → ∃ a₄ : ℝ, 0 < a₄ ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Sπ := 1 - D * multiscaleLandauGauge univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Δπ := Sπᴴ * H * Sπ
    let Tπ := Δπ + D * R * Dᴴ + Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    let M₀ := (constrainedMinimizer Tπ⁻¹ Q).submatrix id
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let Y : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
      ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
        (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site) 3
        (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
    let c := fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    let cr := fun (X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
      (q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ↦ τ ((b q.2 : A) * X q.1.1 q.1.2)
    let con := fun x : ScaledSup S ↦ Q *ᵥ c (ScaledSup.toFun x) = 0 ∧
      (R * Dᴴ) *ᵥ c (ScaledSup.toFun x) = 0 ∧
        ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A)
    ∃ Hl : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ X p, c (ScaledSup.toFun (Hl X)) p = (M₀ *ᵥ cr X) p) ∧
      (∀ X, (∀ j i, X j i ∈ Submodule.span ℂ (𝔤 : Set A)) → ∀ l,
        ScaledSup.toFun (Hl X) l = ∑ i, (M₀ *ᵥ cr X) ((l.site, l.dir), i) • (b i : A)) ∧
      ‖Hl‖ ≤ η₁ ∧ (∀ (X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (i : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (Hl X) l)) i.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (Hl X) l)) i.1 : A) = X j i) ∧
    let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
    let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) Hl
    (∀ A' ∈ ball (0 : ScaledSup S) a₃, Φ (A' - Hl (Dl A')) = fderiv ℂ Φ 0 A' ∧
      ((∀ l, ScaledSup.toFun A' l ∈ Submodule.span ℂ (𝔤 : Set A)) →
        (∀ j i, Dl A' j i ∈ Submodule.span ℂ (𝔤 : Set A)) ∧
        ∀ l, ScaledSup.toFun (A' - Hl (Dl A')) l ∈ Submodule.span ℂ (𝔤 : Set A))) ∧
    let Act := weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
    let U : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) := ScaledSup.equiv S
    ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
      (∀ Z Z', P Z Z' = c Z ⬝ᵥ (Δπ *ᵥ c Z')) →
    let V : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (U (B - Hl (Dl B))) +
      (1 / 2 : ℂ) * P (U (B - Hl (Dl B))) (U (B - Hl (Dl B))) +
      (Act (U (B - Hl (Dl B))) - Act 0 - fderiv ℂ Act 0 (U (B - Hl (Dl B))) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (U (B - Hl (Dl B))) (U (B - Hl (Dl B)))) -
      Act 0 - fderiv ℂ Act 0 (U B) -
      (1 / 2 : ℂ) * (P (U B) (U B) - fderiv ℂ Act 0 (U (Hl (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
    let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (U x) (U δ) +
      P (U δ) (U x) - fderiv ℂ Act 0 (U (Hl (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
        fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
    let J := ScaledSup.dualGradient S Y (fun i ↦ (b i : A)) ((fderiv ℂ Act 0).comp U)
    AnalyticOnNhd ℂ V (ball 0 a₃) ∧
    (∀ A' : ScaledSup S, ‖A'‖ < a₃ → ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      ‖fderiv ℂ V A' (ScaledSup.ofFun S (Pi.single l u))‖ ≤
        C₄ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) ∧
    ∃ 𝔊 : ScaledSup Y →L[ℂ] ScaledSup S, ‖𝔊‖ ≤ B₁ ∧ (∀ w, con (𝔊 w)) ∧
      (∀ δ, con δ → ∀ w, β δ (𝔊 w) = ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun w l)) ∧
      ‖J‖ ≤ CJ * α ∧
      (∃ H₁ : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S, ‖H₁‖ ≤ B₁ ∧
        (∀ X, con (H₁ X - Hl X)) ∧ ∀ δ, con δ → ∀ X, β δ (H₁ X) = 0) ∧
      ∀ ε₁ ε₄ : ℝ, 0 < ε₁ → α ≤ ε₁ → 2 * B₁ * C₁ * B₃ * ε₁ ≤ ε₄ → ε₄ ≤ a₄ →
      ∃ ξ : ScaledSup S → ScaledSup S,
        AnalyticOnNhd ℂ ξ (ball 0 (2 * Fintype.card ι * L * B₁ * C₁ * ε₁)) ∧
        (ξ 0 = 0 → ∀ x, con x → fderiv ℂ Act 0 (U x) = 0) ∧
        ∀ 𝔄 ∈ ball (0 : ScaledSup S) (2 * Fintype.card ι * L * B₁ * C₁ * ε₁),
          con (ξ 𝔄) ∧ ‖ξ 𝔄‖ < ε₄ ∧ ‖ξ 𝔄‖ < 3 * B₁ * C₁ * B₃ * ε₁ ∧
          ξ 𝔄 + 𝔊 J + 𝔊 (ScaledSup.dualGradient S Y (fun i ↦ (b i : A))
            (fderiv ℂ V (ξ 𝔄 + 𝔄))) = 0 ∧
          (∀ A₁ : ScaledSup S, ‖A₁‖ < ε₄ → A₁ + 𝔊 J + 𝔊 (ScaledSup.dualGradient S Y
            (fun i ↦ (b i : A)) (fderiv ℂ V (A₁ + 𝔄))) = 0 → A₁ = ξ 𝔄) ∧
          ∀ {Zc : Type*} [NormedAddCommGroup Zc] [NormedSpace ℂ Zc] (G : ScaledSup S →L[ℂ] Zc),
            (∀ x, G x = 0 ↔ con x) → (∀ δ, con δ → β δ 𝔄 = 0) → ∀ ε₃ ≤ a₃,
            ∀ x : ScaledSup S, ‖x‖ < ε₃ → G x = G 𝔄 →
              ((IsCriticalConfiguration id (fun B ↦ (Act 0 + fderiv ℂ Act 0 (U B) +
                  (1 / 2 : ℂ) * (P (U B) (U B) -
                    fderiv ℂ Act 0 (U (Hl (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) + V B).re)
                  G (ball 0 ε₃) (G x) x ∧ ‖x - 𝔄‖ < ε₄) ↔ x = ξ 𝔄 + 𝔄) := by
  obtain ⟨a₃, C₄, η₁, δ₀, α₁, ϱ₁, ν₁, ha₃, hC₄, hη₁, hδ₀, hα₁, H1⟩ :=
    exists_completedLift_remainder_spec_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨C₀, α₂, ϱ₂, ν₂, hC₀, hα₂, H2⟩ :=
    exists_criticalOperator_norm_le_of_lift_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0
      hL ha hδ₀ hη₁.le
  obtain ⟨CJ, hCJ, HJ⟩ :=
    exists_norm_dualGradient_fderiv_weightedWilsonActionC_le (ι := ι) τ htr b
  have hB₁ : 0 < C₀ + 1 + 2 * η₁ := by linarith
  refine ⟨C₀ + 1 + 2 * η₁, CJ, C₄, a₃, η₁, min α₁ (min α₂ 1), max ϱ₁ ϱ₂, max ν₁ ν₂, hB₁, hCJ, hC₄,
    ha₃, hη₁, lt_min hα₁ (lt_min hα₂ one_pos), fun C₁ B₃ hC₁ hB₃ hCJ₁ ↦ ?_⟩
  obtain ⟨B₁, hB₁d⟩ : ∃ B₁ : ℝ, B₁ = C₀ + 1 + 2 * η₁ := ⟨_, rfl⟩
  rw [← hB₁d] at hB₁ ⊢
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 * Fintype.card ι * L / B₃ := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  obtain ⟨Cg, hCg⟩ : ∃ Cg : ℝ, Cg = C₄ * ∑ i, ‖(b i : A)‖ ^ 2 := ⟨_, rfl⟩
  have hCg0 : 0 ≤ Cg := by rw [hCg]; positivity
  refine ⟨min (a₃ / (4 * (1 + k))) (1 / (8 * B₁ * Cg * ((1 + k) ^ 2 + (1 + k) + k ^ 2) + 1)),
    lt_min (by positivity) (by positivity), fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  obtain ⟨Hl, hHc, hHf, hHn, hHs, hHa, hHk, -, hchart, hV⟩ :=
    H1 N K Mc hN.1 ϱ Ω hΩ hϱ.1 W α hα hαs.1 hW Q hQ
  have hop := H2 N K Mc hN.2 ϱ Ω hΩ hϱ.2 W α hα hαs.2.1 hW Q hQ Hl hHs hHk
  intro Q' H D R Sπ Δπ Tπ M₀ S Y c cr con
  have hJb := HJ L N K Ω W α hα hαs.2.2 hW S
  refine ⟨Hl, hHc, hHf, hHn, hHa, ?_⟩
  intro Φ Dl
  refine ⟨fun A' hA' ↦ ⟨(hchart A' hA').1, (hchart A' hA').2.2⟩, ?_⟩
  intro Act U P hP V β J
  obtain ⟨-, 𝔊, hcon, hinv, h𝔊n, N₁, hN₁, hN₁c, hN₁β⟩ := hop
  obtain ⟨hPs, horth, hVan, hVb⟩ := hV P hP
  -- the two forms of `β`
  have hβ : ∀ δ x, β δ x = c (ScaledSup.toFun δ) ⬝ᵥ (Δπ *ᵥ c (ScaledSup.toFun x)) -
      (1 / 2 : ℂ) * fderiv ℂ Act 0 (ScaledSup.toFun (Hl (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
        fderiv ℂ (fderiv ℂ Φ) 0 δ x))) := fun δ x ↦ by
    have h2 : P (U δ) (U x) = c (ScaledSup.toFun δ) ⬝ᵥ (Δπ *ᵥ c (ScaledSup.toFun x)) := hP _ _
    simp only [β]
    rw [hPs (U x) (U δ), h2]
    have h3 : ∀ p j : ℂ, (1 / 2 : ℂ) * (p + p - j) = p - (1 / 2 : ℂ) * j := fun p j ↦ by ring
    exact h3 _ _
  have hinv' : ∀ δ, con δ → ∀ w, β δ (𝔊 w) =
      ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun w l) := fun δ hδ w ↦
    (hβ δ _).trans (hinv δ hδ w)
  refine ⟨hVan, hVb, 𝔊, h𝔊n.trans (by linarith), hcon, hinv', hJb,
    ⟨Hl + N₁.comp Hl, ?_, fun X ↦ ?_, fun δ hδ X ↦ ?_⟩, fun ε₁ ε₄ hε₁ hαε hε₄ hε₄' ↦ ?_⟩
  · refine (norm_add_le _ _).trans ((add_le_add hHn ((N₁.opNorm_comp_le Hl).trans
      (mul_le_mul hN₁ hHn (norm_nonneg _) zero_le_one))).trans ?_)
    linarith
  · rw [_root_.add_apply, add_sub_cancel_left]
    exact hN₁c (Hl X)
  · exact (hβ δ _).trans ((hN₁β δ hδ (Hl X)).trans ((hP _ _).symm.trans (horth _ hδ.1 X)))
  obtain ⟨G₀, hG₀⟩ := exists_clm_apply_eq_zero_iff_of_trace b τ htr hb h𝔤 Q (R * Dᴴ) S
  have hgrad : ∀ x ∈ ball (0 : ScaledSup S) a₃,
      ‖ScaledSup.dualGradient S Y (fun i ↦ (b i : A)) (fderiv ℂ V x)‖ ≤ Cg * ‖x‖ ^ 2 := by
    rw [hCg]
    exact norm_dualGradient_fderiv_le S
      (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site) (fun i ↦ (b i : A)) hC₄ hVb
  have hj : 0 < B₁ * C₁ * B₃ * ε₁ := by positivity
  have hd1 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hJ𝔊 : ‖𝔊 J‖ ≤ B₁ * C₁ * B₃ * ε₁ := by
    have h1 : ‖J‖ ≤ C₁ * B₃ * ε₁ := hJb.trans (mul_le_mul hCJ₁ hαε hα (by positivity))
    calc ‖𝔊 J‖ ≤ ‖𝔊‖ * ‖J‖ := 𝔊.le_opNorm J
      _ ≤ B₁ * (C₁ * B₃ * ε₁) :=
          mul_le_mul (h𝔊n.trans (by linarith)) h1 (norm_nonneg _) hB₁.le
      _ = B₁ * C₁ * B₃ * ε₁ := by ring
  obtain ⟨ξ, hξan, hξ0, hξ⟩ := exists_analyticOnNhd_solution_of_inverse_on_constrained
    b h𝔤 τ htr hb S Y (P.bilinearComp U U) ((fderiv ℂ Act 0).comp (U.comp Hl))
    (fderiv ℂ (fderiv ℂ Φ) 0) (con := con) (fun x hx ↦ hx.2.2) G₀ hG₀ 𝔊 hcon hinv' (Act 0)
    ((fderiv ℂ Act 0).comp U) ha₃ hVan hgrad hCg0 (h𝔊n.trans (by linarith)) hk0 hj hJ𝔊
    (r := 2 * Fintype.card ι * L * B₁ * C₁ * ε₁) (by positivity)
    (le_of_eq (by rw [hk]; field_simp)) (le_trans (le_of_eq (by ring)) hε₄) hε₄'
  have h3 : 3 * (B₁ * C₁ * B₃ * ε₁) = 3 * B₁ * C₁ * B₃ * ε₁ := by ring
  rw [h3] at hξ
  exact ⟨ξ, hξan, hξ0, hξ⟩

open scoped Matrix.Norms.L2Operator in
/-- **Proposition 6 of CMP 102 on a colour subspace, every `L ≥ 2`** (T. Bałaban, CMP 102 (1985),
277, (28), p. 282, (111)–(121), pp. 294–296), with the letters of the print: there are `B₀ > 0`,
`C_J, C₄ ≥ 0`, `a₃, η₁, α_* > 0`, `ϱ_*`, `ν_*` and, for `β₃ > 0`, `a₄ > 0`, bound before every
`B₃ ≥ β₃`, the volume, the depth, the domain sequence and the background, with the following
property at every background of the class of (14), p. 280, `α ≤ α_*`. At `β₃ = 1` one `a₄` serves
all `B₃ ≥ 1`. Let `H`, `D`, `V` be the lift, the map (49) and
the functional (80) of `exists_completedLift_remainder_spec_subrepresentation`, so (48) and (98)
hold, and `β` the form of `Δ₁`. There is an operator `𝔊` with constrained values which inverts `β`
on the constrained fields, `‖𝔊‖ ≤ B₀`; the source has `|J|_{(-3)} ≤ C_J α`; and there is the
operator `H₁` of (101)–(103), p. 293: `‖H₁‖ ≤ B₀`, `H₁ X` has the data of `H X` and is orthogonal to
the constrained fields for `β`. So `𝔄 = H₁ B` with `|B| < 2 d L C₁ ε₁` is an offset in what follows.
For `C₁, ε₁ > 0` with `α ≤ C₁ B₃ ε₁` and `2 B₀ C₁ B₃ ε₁ ≤ ε₄ ≤ a₄` and every offset `𝔄` with
`‖𝔄‖ < 2 d L B₀ C₁ ε₁` the equation (111), `A₁ + 𝔊 J + 𝔊 ∇V(A₁ + 𝔄) = 0`, has exactly one solution
`A₁(𝔄)` with `‖A₁‖ < ε₄`. It is a constrained field, `‖A₁(𝔄)‖ < 3 B₀ C₁ B₃ ε₁`, it is analytic in
`𝔄`, and `A₁(0) ≠ 0` unless `𝒜′(0)` vanishes on the constrained fields. If `𝔄` is orthogonal to the
constrained fields for `β`, then in the ball of radius `ε₃ ≤ a₃`, on the fibre of `𝔄`, the
configuration `A₁(𝔄) + 𝔄` is the only critical configuration of the real part of the functional
within `ε₄` of `𝔄`.

AGAINST THE PRINT: the functional is (81), the action with `Δ_π` in place of `Δ` after the change of
variables (47); it is the Wilson action at the fields in the Landau gauge with values in the complex
span of `𝔤`. The fields are complex and nothing is said of the reality of `A₁`. `J` and `∇V` are
gradients for the trace pairing along a basis of `𝔤`, so `J` is the trace projection of the print's
`Im D⋆ ∂W`. `a₃` and `C₄` depend on `𝔤`, its basis, the trace and `a` besides `d` and `L`, and `a₄`
on the lower bound `β₃` of `B₃`. `𝔄` need not have values in `𝔤`; off the span of `𝔤` the lifts are
the completed ones. That the data `B` of a field of the class satisfy `|B| < 2 d L C₁ ε₁` is not
part of the statement. The other readings are those of
`exists_norm_ofFun_pullbackGauge_constrainedGreen_le_subrepresentation`. -/
theorem exists_analyticOnNhd_criticalEquation_solution_of_le_mul_subrepresentation [Nontrivial A]
    [Nonempty ι] [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B₀ CJ C₄ a₃ η₁ αs ϱs : ℝ, ∃ νs : ℕ, 0 < B₀ ∧ 0 ≤ CJ ∧ 0 ≤ C₄ ∧ 0 < a₃ ∧ 0 < η₁ ∧ 0 < αs ∧
    ∀ β₃ : ℝ, 0 < β₃ → ∃ a₄ : ℝ, 0 < a₄ ∧ ∀ B₃ : ℝ, β₃ ≤ B₃ →
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Sπ := 1 - D * multiscaleLandauGauge univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Δπ := Sπᴴ * H * Sπ
    let Tπ := Δπ + D * R * Dᴴ + Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    let M₀ := (constrainedMinimizer Tπ⁻¹ Q).submatrix id
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let Y : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
      ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
        (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site) 3
        (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
    let c := fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (p : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦ τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    let cr := fun (X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
      (q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ↦ τ ((b q.2 : A) * X q.1.1 q.1.2)
    let con := fun x : ScaledSup S ↦ Q *ᵥ c (ScaledSup.toFun x) = 0 ∧
      (R * Dᴴ) *ᵥ c (ScaledSup.toFun x) = 0 ∧
        ∀ l, ScaledSup.toFun x l ∈ Submodule.span ℂ (𝔤 : Set A)
    ∃ Hl : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ X p, c (ScaledSup.toFun (Hl X)) p = (M₀ *ᵥ cr X) p) ∧
      (∀ X, (∀ j i, X j i ∈ Submodule.span ℂ (𝔤 : Set A)) → ∀ l,
        ScaledSup.toFun (Hl X) l = ∑ i, (M₀ *ᵥ cr X) ((l.site, l.dir), i) • (b i : A)) ∧
      ‖Hl‖ ≤ η₁ ∧ (∀ (X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (i : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (Hl X) l)) i.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (Hl X) l)) i.1 : A) = X j i) ∧
    let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
    let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) Hl
    (∀ A' ∈ ball (0 : ScaledSup S) a₃, Φ (A' - Hl (Dl A')) = fderiv ℂ Φ 0 A' ∧
      ((∀ l, ScaledSup.toFun A' l ∈ Submodule.span ℂ (𝔤 : Set A)) →
        (∀ j i, Dl A' j i ∈ Submodule.span ℂ (𝔤 : Set A)) ∧
        ∀ l, ScaledSup.toFun (A' - Hl (Dl A')) l ∈ Submodule.span ℂ (𝔤 : Set A))) ∧
    let Act := weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
    let U : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) := ScaledSup.equiv S
    ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
      (∀ Z Z', P Z Z' = c Z ⬝ᵥ (Δπ *ᵥ c Z')) →
    let V : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (U (B - Hl (Dl B))) +
      (1 / 2 : ℂ) * P (U (B - Hl (Dl B))) (U (B - Hl (Dl B))) +
      (Act (U (B - Hl (Dl B))) - Act 0 - fderiv ℂ Act 0 (U (B - Hl (Dl B))) -
        (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (U (B - Hl (Dl B))) (U (B - Hl (Dl B)))) -
      Act 0 - fderiv ℂ Act 0 (U B) -
      (1 / 2 : ℂ) * (P (U B) (U B) - fderiv ℂ Act 0 (U (Hl (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
    let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (U x) (U δ) +
      P (U δ) (U x) - fderiv ℂ Act 0 (U (Hl (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
        fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
    let J := ScaledSup.dualGradient S Y (fun i ↦ (b i : A)) ((fderiv ℂ Act 0).comp U)
    AnalyticOnNhd ℂ V (ball 0 a₃) ∧
    (∀ A' : ScaledSup S, ‖A'‖ < a₃ → ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      ‖fderiv ℂ V A' (ScaledSup.ofFun S (Pi.single l u))‖ ≤
        C₄ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) ∧
    ∃ 𝔊 : ScaledSup Y →L[ℂ] ScaledSup S, ‖𝔊‖ ≤ B₀ ∧ (∀ w, con (𝔊 w)) ∧
      (∀ δ, con δ → ∀ w, β δ (𝔊 w) = ∑ l, τ (ScaledSup.toFun δ l * ScaledSup.toFun w l)) ∧
      ‖J‖ ≤ CJ * α ∧
      (∃ H₁ : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S, ‖H₁‖ ≤ B₀ ∧
        (∀ X, con (H₁ X - Hl X)) ∧ ∀ δ, con δ → ∀ X, β δ (H₁ X) = 0) ∧
      ∀ C₁ ε₁ ε₄ : ℝ, 0 < C₁ → 0 < ε₁ → α ≤ C₁ * B₃ * ε₁ → 2 * B₀ * C₁ * B₃ * ε₁ ≤ ε₄ → ε₄ ≤ a₄ →
      ∃ ξ : ScaledSup S → ScaledSup S,
        AnalyticOnNhd ℂ ξ (ball 0 (2 * Fintype.card ι * L * B₀ * C₁ * ε₁)) ∧
        (ξ 0 = 0 → ∀ x, con x → fderiv ℂ Act 0 (U x) = 0) ∧
        ∀ 𝔄 ∈ ball (0 : ScaledSup S) (2 * Fintype.card ι * L * B₀ * C₁ * ε₁),
          con (ξ 𝔄) ∧ ‖ξ 𝔄‖ < ε₄ ∧ ‖ξ 𝔄‖ < 3 * B₀ * C₁ * B₃ * ε₁ ∧
          ξ 𝔄 + 𝔊 J + 𝔊 (ScaledSup.dualGradient S Y (fun i ↦ (b i : A))
            (fderiv ℂ V (ξ 𝔄 + 𝔄))) = 0 ∧
          (∀ A₁ : ScaledSup S, ‖A₁‖ < ε₄ → A₁ + 𝔊 J + 𝔊 (ScaledSup.dualGradient S Y
            (fun i ↦ (b i : A)) (fderiv ℂ V (A₁ + 𝔄))) = 0 → A₁ = ξ 𝔄) ∧
          ∀ {Zc : Type*} [NormedAddCommGroup Zc] [NormedSpace ℂ Zc] (G : ScaledSup S →L[ℂ] Zc),
            (∀ x, G x = 0 ↔ con x) → (∀ δ, con δ → β δ 𝔄 = 0) → ∀ ε₃ ≤ a₃,
            ∀ x : ScaledSup S, ‖x‖ < ε₃ → G x = G 𝔄 →
              ((IsCriticalConfiguration id (fun B ↦ (Act 0 + fderiv ℂ Act 0 (U B) +
                  (1 / 2 : ℂ) * (P (U B) (U B) -
                    fderiv ℂ Act 0 (U (Hl (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) + V B).re)
                  G (ball 0 ε₃) (G x) x ∧ ‖x - 𝔄‖ < ε₄) ↔ x = ξ 𝔄 + 𝔄) := by
  obtain ⟨B₁, CJ, C₄, a₃, η₁, αs, ϱs, νs, hB₁, hCJ, hC₄, ha₃, hη₁, hαs0, H⟩ :=
    exists_analyticOnNhd_criticalEquation_solution_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL
      ha
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = max CJ 1 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := hm ▸ le_max_right _ _
  have hmJ : CJ ≤ m := hm ▸ le_max_left _ _
  have hm0 : 0 < m := one_pos.trans_le hm1
  have hBm : B₁ ≤ B₁ * m := le_mul_of_one_le_right hB₁.le hm1
  refine ⟨B₁ * m, CJ, C₄, a₃, η₁, αs, ϱs, νs, mul_pos hB₁ hm0, hCJ, hC₄, ha₃, hη₁, hαs0,
    fun β₃ hβ₃ ↦ ?_⟩
  obtain ⟨a₄, ha₄, H⟩ := H (m / β₃) β₃ (div_pos hm0 hβ₃) hβ₃
    (by rwa [div_mul_cancel₀ _ hβ₃.ne'])
  refine ⟨a₄, ha₄, fun B₃ hB₃ N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW Q hQ ↦ ?_⟩
  obtain ⟨Hl, h1, h2, h3, h4, H⟩ := H N K Mc hN ϱ Ω hΩ hϱ W α hα hαs hW Q hQ
  intro Q' H' D R Sπ Δπ Tπ M₀ S Y c cr con
  refine ⟨Hl, h1, h2, h3, h4, ?_⟩
  intro Φ Dl
  refine ⟨H.1, ?_⟩
  intro Act U P hP V β J
  obtain ⟨hV, hVb, 𝔊, h𝔊, hc, hi, hJ, ⟨H₁, hH₁, hH1, hH2⟩, H⟩ := H.2 P hP
  refine ⟨hV, hVb, 𝔊, h𝔊.trans hBm, hc, hi, hJ, ⟨H₁, hH₁.trans hBm, hH1, hH2⟩,
    fun C₁ ε₁ ε₄ hC₁ hε₁ hα1 h2 h4 ↦ ?_⟩
  have hB0 : 0 < B₃ := hβ₃.trans_le hB₃
  have e0 : m / β₃ * β₃ = m := div_mul_cancel₀ _ hβ₃.ne'
  have e1 : 2 * Fintype.card ι * L * (B₁ * m) * C₁ * ε₁ ≤
      2 * Fintype.card ι * L * B₁ * (m / β₃) * (C₁ * B₃ * ε₁) := by
    calc _ = 2 * Fintype.card ι * L * B₁ * (m / β₃ * β₃) * C₁ * ε₁ := by rw [e0]; ring
      _ ≤ 2 * Fintype.card ι * L * B₁ * (m / β₃ * B₃) * C₁ * ε₁ := by gcongr
      _ = _ := by ring
  have e2 : 3 * B₁ * (m / β₃) * β₃ * (C₁ * B₃ * ε₁) = 3 * (B₁ * m) * C₁ * B₃ * ε₁ := by
    calc _ = 3 * B₁ * (m / β₃ * β₃) * C₁ * B₃ * ε₁ := by ring
      _ = _ := by rw [e0]; ring
  have e3 : 2 * B₁ * (m / β₃) * β₃ * (C₁ * B₃ * ε₁) = 2 * (B₁ * m) * C₁ * B₃ * ε₁ := by
    calc _ = 2 * B₁ * (m / β₃ * β₃) * C₁ * B₃ * ε₁ := by ring
      _ = _ := by rw [e0]; ring
  have h := H (C₁ * B₃ * ε₁) ε₄ (by positivity) hα1 (e3.trans_le h2) h4
  rw [e2] at h
  obtain ⟨ξ, hξa, hξ0, hξ⟩ := h
  exact ⟨ξ, hξa.mono (ball_subset_ball e1), hξ0, fun 𝔄 h𝔄 ↦ hξ 𝔄 (ball_subset_ball e1 h𝔄)⟩

/-- The fields with values in all self-adjoint elements are the instance
`𝔤 = selfAdjoint.submodule ℝ A`, here for every `L ≥ 2`. -/
example [Nontrivial A] [Nonempty ι] [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A))
    (hb : ∀ i j, τᵣ ((b i : A) * b j) = if i = j then 1 else 0) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :=
  exists_analyticOnNhd_criticalEquation_solution_of_le_mul_subrepresentation (ι := ι)
    (𝔤 := selfAdjoint.submodule ℝ A) b τ htr hb le_rfl
    (selfAdjoint.trace_mul_self_pos_of_basis b hb) hL ha

end LatticeGauge.Multiscale
