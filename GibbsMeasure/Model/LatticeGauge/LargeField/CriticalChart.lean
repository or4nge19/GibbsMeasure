/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.ConstraintCriticality

/-!
# A critical configuration is critical on the linear fibre of a chart

T. Bałaban, CMP 102 (1985) 277 (CMP 102b; local `reference_docs/balaban1985-3`), §F, F.md:53,
F.md:87–97. Proposition 8 assumes that `U` is a critical configuration of the action (5) in the
space (6) (F.md:1, :173; carrier `IsCriticalConfiguration`: stationary along every curve in
the class and in the fibre of the data). After the gauge transformation of CMP 99a Theorem 2, which
preserves (5) and (6), and the linearizing change `A = A′ - H D(A′)` of (157), whose defining
property (48) maps the *linear* fibre `{L^j η Q_j A′ = B}` into the fibre of the data, the action
in the coordinates `A′` is the functional `𝔉(A′)` of (157).

* `LatticeGauge.IsCriticalConfiguration.apply_eq_zero_of_chart`: if `U = Ψ x₀` is critical and the
  chart `Ψ` maps the affine fibre `{T x = T x₀}` near `x₀` into the class and the data fibre, with
  `j ∘ Ψ` differentiable along lines, then the derivative of `S ∘ Ψ` at `x₀` vanishes on `ker T`:
  **criticality on the whole linear fibre**, directly.

Consequence for CMP 102b §F: the hypothesis "criticality on the `Q`-fibre" of
`LatticeGauge.Multiscale.exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source` (the
corrected (165)–(167)) follows from the criticality of `U` in (6) through the chart, with no
gauge-orbit argument: the print's passage through the Landau slice (157) and its extension to
(123) by "repeating the arguments of Sect. E" (F.md:93) is not needed there (an alternative proof).
The orbit argument (123)–(127) stays on the existence side (Proposition 7: the solution of (111)
is only critical on the slice); its abstract form is
`HasFDerivAt.apply_eq_zero_of_slice_of_orbit_of_norm_lt_one`. At the carrier's configurations, for
averages near `1` and `Ω₀` the torus, the coordinates `A′` of a critical configuration and its
equation on the linear fibre are `LargeField.exists_flatChart_of_isCriticalConfiguration`
(`…LargeField.CriticalRegularityChart`).
Witness: `exists_isCriticalConfiguration_chart_witness`.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

/-- **A critical configuration is critical on the linear fibre of a chart** (CMP 102b F.md:53,
:87–97: the image of the critical configuration under the coordinates `A′` of (157) is critical
for `𝔉` on the fibre `{L^j η Q_j A′ = B}`): let `U = Ψ x₀` be a critical configuration of `S` in
the class `R` with the data `V` (coordinates `j`), let the chart `Ψ` map the points of the affine
fibre `{T x = T x₀}` near `x₀` into `R` and the fibre `M = V`, with `t ↦ j (Ψ (x₀ + t • δ))`
differentiable at `0` for `δ ∈ ker T`. If `S ∘ Ψ` has the derivative `φ` at `x₀`, then `φ`
vanishes on `ker T`. -/
theorem IsCriticalConfiguration.apply_eq_zero_of_chart {C D E X Y : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {j : C → E} {S : C → ℝ} {M : C → D} {R : Set C}
    {V : D} {U : C} (hU : IsCriticalConfiguration j S M R V U) {Ψ : X → C} {x₀ : X}
    (hΨ : Ψ x₀ = U) (T : X →L[ℝ] Y)
    (hfib : ∀ᶠ x in 𝓝 x₀, T x = T x₀ → Ψ x ∈ R ∧ M (Ψ x) = V)
    (hj : ∀ δ, T δ = 0 → DifferentiableAt ℝ (fun t : ℝ ↦ j (Ψ (x₀ + t • δ))) 0)
    {φ : X →L[ℝ] ℝ} (hS : HasFDerivAt (fun x ↦ S (Ψ x)) φ x₀) :
    ∀ δ, T δ = 0 → φ δ = 0 := by
  intro δ hδ
  refine hS.apply_eq_zero_of_hasDerivAt_add_smul ?_
  have hc : Tendsto (fun t : ℝ ↦ x₀ + t • δ) (𝓝 0) (𝓝 x₀) := by
    have hcont : Continuous (fun t : ℝ ↦ x₀ + t • δ) := by fun_prop
    simpa using hcont.tendsto 0
  refine hU.2.2 (fun t ↦ Ψ (x₀ + t • δ)) (by simp [hΨ]) ?_ (hj δ hδ)
  filter_upwards [hc.eventually hfib] with t ht
  exact ht (by rw [map_add, map_smul, hδ, smul_zero, add_zero])

/-- **Witness of the hypotheses of `IsCriticalConfiguration.apply_eq_zero_of_chart`** on `ℝ²`:
the action `S c = (c₁ - c₂)² + (c₁ + c₂)`, the data `M c = c₁ + c₂ = 1`, the minimal (hence
critical) configuration `U = (1/2, 1/2) ≠ 0`, the chart `Ψ = id` with the constraint
`T = M`; the derivative `φ = dc₁ + dc₂` of `S` at `U` is not `0` but vanishes on `ker T`. -/
theorem exists_isCriticalConfiguration_chart_witness :
    ∃ (S M : ℝ × ℝ → ℝ) (U : ℝ × ℝ) (T φ : ℝ × ℝ →L[ℝ] ℝ),
      IsCriticalConfiguration (id : ℝ × ℝ → ℝ × ℝ) S M Set.univ 1 U ∧
      (id : ℝ × ℝ → ℝ × ℝ) U = U ∧
      (∀ᶠ x in 𝓝 U, T x = T U → id x ∈ (Set.univ : Set (ℝ × ℝ)) ∧ M (id x) = 1) ∧
      (∀ δ, T δ = 0 → DifferentiableAt ℝ (fun t : ℝ ↦ id (id (U + t • δ))) 0) ∧
      HasFDerivAt (fun x ↦ S (id x)) φ U ∧
      (∀ x, S x = (x.1 - x.2) * (x.1 - x.2) + M x) ∧ φ ≠ 0 ∧ U ≠ 0 := by
  set T : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ
    with hT
  have hTx : ∀ x : ℝ × ℝ, T x = x.1 + x.2 := fun _ ↦ rfl
  set U : ℝ × ℝ := (1 / 2, 1 / 2) with hU
  set S : ℝ × ℝ → ℝ := fun c ↦ (c.1 - c.2) * (c.1 - c.2) + (c.1 + c.2) with hS
  have hSd : HasFDerivAt S T U := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := U)).sub (hasFDerivAt_snd (𝕜 := ℝ) (p := U))
    have h := (h1.mul h1).add ((hasFDerivAt_fst (𝕜 := ℝ) (p := U)).add
      (hasFDerivAt_snd (𝕜 := ℝ) (p := U)))
    have hfun : S = (Prod.fst - Prod.snd) * (Prod.fst - Prod.snd) + (Prod.fst + Prod.snd) := rfl
    rw [hfun]
    refine h.congr_fderiv ?_
    have h0 : (Prod.fst - Prod.snd : ℝ × ℝ → ℝ) U = 0 := by
      simp only [Pi.sub_apply, hU, sub_self]
    rw [h0, zero_smul, add_zero, zero_add]
  have hmin : IsMinimalConfiguration S (fun c : ℝ × ℝ ↦ c.1 + c.2) Set.univ 1 U := by
    refine ⟨Set.mem_univ _, by norm_num [hU], fun U' _ hU' ↦ ?_⟩
    have h1 : U'.1 + U'.2 = 1 := hU'
    have h2 := mul_self_nonneg (U'.1 - U'.2)
    simp only [hS, hU, sub_self, mul_zero, zero_add]
    linarith
  refine ⟨S, fun c ↦ c.1 + c.2, U, T, T,
    hmin.isCriticalConfiguration (S' := S) (fun _ ↦ rfl) hSd.differentiableAt, rfl,
    Eventually.of_forall fun x hx ↦ ⟨Set.mem_univ _, ?_⟩, fun δ _ ↦ by fun_prop, hSd,
    fun _ ↦ rfl, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hTx, hTx, hU] at hx
    simp only [id]
    linarith
  · have h1 := congrArg (fun F : ℝ × ℝ →L[ℝ] ℝ ↦ F (1, 0)) h
    simp [hTx] at h1
  · have h1 := congrArg Prod.fst h
    simp [hU] at h1

end LatticeGauge
