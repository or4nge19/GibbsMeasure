/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalChartCurved
public import GibbsMeasure.Model.LatticeGauge.LargeField.ConstrainedSolutionCurved
public import GibbsMeasure.Mathlib.LinearAlgebra.BilinearMap.ConstrainedInverse
public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.ConjugationKernel

/-!
# The equation (111) at the critical configurations of CMP 102

T. Bałaban, CMP 102 (1985), 277, (99)–(112), pp. 293–294: with `H₁ B` the configuration with the
data of `A′` orthogonal to the tangent space for `⟨·, Δ₁ ·⟩`, and `𝔊` the operator of (111) (values
in the tangent space, inverting `Δ₁` there), the critical configurations `A′ = A₁ + H₁ B` of the
ball (77) are those for which `A₁` solves (111) `A₁ + 𝔊 J + 𝔊 ∇V(A₁ + H₁ B) = 0`.

* `existsUnique_and_forall_add_half_sub_add_eq_zero_iff_add_add_eq_zero`: abstract, for the
  polarisation of a quadratic form nondegenerate on a kernel;
* `IsCriticalConfiguration.apply_eq_zero_of_chart_of_real`: a critical configuration read in a
  chart from the real points of a complex space, with a real functional, gives (99) on the
  complex tangent space;
* `Multiscale.sum_trace_mul_toFun_dualGradient`: the trace pairing with the dual gradient;
* `Multiscale.exists_forall_eq_zero_and_forall_apply_eq_sum_trace_mul`: the operator of (111)
  exists when the second variation is nondegenerate on the tangent space;
* `Multiscale.exists_isCriticalConfiguration_re_iff_dualGradient_covariantGrad`:
  Proposition 5 at the lift of `H_π`, in the norm (43) and in the form of Proposition 6;
* `Multiscale.exists_analyticOnNhd_isCriticalConfiguration_re_iff_eq_add_covariantGrad`: with
  Proposition 6, the critical configurations near `H₁ B` are exactly `A₁(H₁ B) + H₁ B`;
* `Multiscale.exists_add_dualGradient_eq_zero_of_critical_chart_covariantGrad`:
  Proposition 5 (112) at the lift for a critical configuration read in a chart.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped ComplexOrder

namespace LatticeGauge

/-- **The equations (101)–(102) as the equation (111)**, abstract: let
`⟪δ, x⟫ = ½ (P x δ + P δ x - J′(Q x δ + Q δ x))` be nondegenerate on `ker G`, and `𝔊` have values
in `ker G` with `⟪δ, 𝔊 f⟫ = f δ` there. Then exactly one `HB` has `G HB = G A′` and `⟪·, HB⟫ = 0`
on `ker G`; for `A′ = A₁ + HB` with such `HB`, `G A₁ = 0`, and `ℓ δ + ⟪δ, A′⟫ + v δ = 0` on
`ker G` iff `A₁ + 𝔊 ℓ + 𝔊 v = 0`. -/
theorem existsUnique_and_forall_add_half_sub_add_eq_zero_iff_add_add_eq_zero {E Y Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (P : E →L[ℂ] E →L[ℂ] ℂ) (J' : Y →L[ℂ] ℂ)
    (Q : E →L[ℂ] E →L[ℂ] Y) (G : E →L[ℂ] Z) (𝔊 : (E →L[ℂ] ℂ) →L[ℂ] E)
    (h𝔊K : ∀ f, G (𝔊 f) = 0)
    (h𝔊 : ∀ δ, G δ = 0 → ∀ f,
      (1 / 2 : ℂ) * (P (𝔊 f) δ + P δ (𝔊 f) - J' (Q (𝔊 f) δ + Q δ (𝔊 f))) = f δ)
    (hβ : ∀ x, G x = 0 →
      (∀ δ, G δ = 0 → (1 / 2 : ℂ) * (P x δ + P δ x - J' (Q x δ + Q δ x)) = 0) → x = 0)
    (A' : E) :
    (∃! HB : E, G HB = G A' ∧
      ∀ δ, G δ = 0 → (1 / 2 : ℂ) * (P HB δ + P δ HB - J' (Q HB δ + Q δ HB)) = 0) ∧
    ∀ (ℓ v : E →L[ℂ] ℂ) (A₁ HB : E), A₁ + HB = A' → G HB = G A' →
      (∀ δ, G δ = 0 → (1 / 2 : ℂ) * (P HB δ + P δ HB - J' (Q HB δ + Q δ HB)) = 0) →
      G A₁ = 0 ∧ ((∀ δ, G δ = 0 →
        ℓ δ + (1 / 2 : ℂ) * (P A' δ + P δ A' - J' (Q A' δ + Q δ A')) + v δ = 0) ↔
          A₁ + 𝔊 ℓ + 𝔊 v = 0) := by
  obtain ⟨Bc, hBc⟩ : ∃ Bc : E →L[ℂ] E →L[ℂ] ℂ,
      ∀ x δ, Bc x δ = (1 / 2 : ℂ) * (P x δ + P δ x - J' (Q x δ + Q δ x)) :=
    ⟨(1 / 2 : ℂ) • (P + P.flip - ((ContinuousLinearMap.compL ℂ E Y ℂ J').comp Q +
      ((ContinuousLinearMap.compL ℂ E Y ℂ J').comp Q).flip)), fun x δ ↦ by
        simp only [_root_.smul_apply, _root_.sub_apply, _root_.add_apply,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.compL_apply, map_add, smul_eq_mul]⟩
  have hρ : ∀ δ x, (ContinuousLinearMap.apply ℂ ℂ : E →L[ℂ] (E →L[ℂ] ℂ) →L[ℂ] ℂ).toLinearMap₁₂
      δ ((Bc : E →ₗ[ℂ] E →L[ℂ] ℂ) x) = Bc.flip.toLinearMap₁₂ δ x := fun _ _ ↦ rfl
  have h𝔊K' : ∀ f, (𝔊 : (E →L[ℂ] ℂ) →ₗ[ℂ] E) f ∈ LinearMap.ker G.toLinearMap := h𝔊K
  have h𝔊' : ∀ δ ∈ LinearMap.ker G.toLinearMap, ∀ f,
      Bc.flip.toLinearMap₁₂ δ ((𝔊 : (E →L[ℂ] ℂ) →ₗ[ℂ] E) f) =
        (ContinuousLinearMap.apply ℂ ℂ : E →L[ℂ] (E →L[ℂ] ℂ) →L[ℂ] ℂ).toLinearMap₁₂ δ f :=
    fun δ hδ f ↦ (hBc (𝔊 f) δ).trans (h𝔊 δ hδ f)
  have hβ' : ∀ x ∈ LinearMap.ker G.toLinearMap,
      (∀ δ ∈ LinearMap.ker G.toLinearMap, Bc.flip.toLinearMap₁₂ δ x = 0) → x = 0 :=
    fun x hx h ↦ hβ x hx fun δ hδ ↦ (hBc x δ).symm.trans (h δ hδ)
  refine ⟨?_, fun ℓ v A₁ HB hA hHB hHΔ ↦ ?_⟩
  · have hu := Submodule.existsUnique_sub_mem_and_forall_apply_eq_zero hρ h𝔊K' h𝔊' hβ' A'
    refine (existsUnique_congr fun y ↦ ?_).1 hu
    refine ⟨fun h ↦ ⟨?_, fun δ hδ ↦ (hBc y δ).symm.trans (h.2 δ hδ)⟩,
      fun h ↦ ⟨?_, fun δ hδ ↦ (hBc y δ).trans (h.2 δ hδ)⟩⟩
    · have h1 : G (A' - y) = 0 := h.1
      rw [map_sub, sub_eq_zero] at h1
      exact h1.symm
    · change G (A' - y) = 0
      rw [map_sub, h.1, sub_self]
  · have hK : G A₁ = 0 := by
      rw [← add_sub_cancel_right A₁ HB, hA, map_sub, hHB, sub_self]
    have e : ∀ δ, G δ = 0 →
        Bc A₁ δ = (1 / 2 : ℂ) * (P A' δ + P δ A' - J' (Q A' δ + Q δ A')) := fun δ hδ ↦ by
      rw [← hBc, ← hA, map_add, _root_.add_apply, hBc HB δ, hHΔ δ hδ, add_zero]
    refine ⟨hK, Iff.trans ?_
      (Submodule.mem_and_forall_add_add_eq_zero_iff_add_add_eq_zero h𝔊K' h𝔊' hβ' A₁ ℓ v)⟩
    refine ⟨fun h ↦ ⟨hK, fun δ hδ ↦ ?_⟩, fun h δ hδ ↦ ?_⟩
    · change ℓ δ + Bc A₁ δ + v δ = 0
      rw [e δ hδ]
      exact h δ hδ
    · have h1 : ℓ δ + Bc A₁ δ + v δ = 0 := h.2 δ hδ
      rw [e δ hδ] at h1
      exact h1

/-- **Witness of `existsUnique_and_forall_add_half_sub_add_eq_zero_iff_add_add_eq_zero`**, all its
premises together on `ℂ × ℂ`: `P x y = x₁ y₁`, `Q x y = x₂ y₂`, `J′ = id`, `G = snd`,
`𝔊 f = f(1, 0) • (1, 0)`, `A′ = (1, 1) = A₁ + HB` with `A₁ = (1, 0)`, `HB = (0, 1)`, `ℓ = -fst`
and `v = 0`; (99) holds on `ker G`, hence (111). Exercises: (iii) NON-DEGENERACY: `Q ≠ 0`, the
source `ℓ ≠ 0`, `A₁ ≠ 0` and `HB ≠ 0` (so `A′ ∉ ker G`). -/
theorem exists_forall_add_half_sub_add_eq_zero_witness :
    ∃ (P Q : ℂ × ℂ →L[ℂ] ℂ × ℂ →L[ℂ] ℂ) (J' : ℂ →L[ℂ] ℂ) (G ℓ : ℂ × ℂ →L[ℂ] ℂ)
      (𝔊 : (ℂ × ℂ →L[ℂ] ℂ) →L[ℂ] ℂ × ℂ) (A' A₁ HB : ℂ × ℂ),
      (∀ f, G (𝔊 f) = 0) ∧
      (∀ δ, G δ = 0 → ∀ f,
        (1 / 2 : ℂ) * (P (𝔊 f) δ + P δ (𝔊 f) - J' (Q (𝔊 f) δ + Q δ (𝔊 f))) = f δ) ∧
      (∀ x, G x = 0 →
        (∀ δ, G δ = 0 → (1 / 2 : ℂ) * (P x δ + P δ x - J' (Q x δ + Q δ x)) = 0) → x = 0) ∧
      A₁ + HB = A' ∧ G HB = G A' ∧
      (∀ δ, G δ = 0 → (1 / 2 : ℂ) * (P HB δ + P δ HB - J' (Q HB δ + Q δ HB)) = 0) ∧
      (∀ δ, G δ = 0 → ℓ δ + (1 / 2 : ℂ) * (P A' δ + P δ A' - J' (Q A' δ + Q δ A')) +
        (0 : ℂ × ℂ →L[ℂ] ℂ) δ = 0) ∧
      Q ≠ 0 ∧ ℓ ≠ 0 ∧ A₁ ≠ 0 ∧ HB ≠ 0 := by
  refine ⟨(ContinuousLinearMap.mul ℂ ℂ).bilinearComp (ContinuousLinearMap.fst ℂ ℂ ℂ)
      (ContinuousLinearMap.fst ℂ ℂ ℂ),
    (ContinuousLinearMap.mul ℂ ℂ).bilinearComp (ContinuousLinearMap.snd ℂ ℂ ℂ)
      (ContinuousLinearMap.snd ℂ ℂ ℂ), ContinuousLinearMap.id ℂ ℂ,
    ContinuousLinearMap.snd ℂ ℂ ℂ, -ContinuousLinearMap.fst ℂ ℂ ℂ,
    (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : ℂ))).smulRight ((1 : ℂ), (0 : ℂ)),
    (1, 1), (1, 0), (0, 1), fun f ↦ ?_, ?_, ?_, Prod.ext (add_zero _) (zero_add _), rfl, ?_, ?_,
    fun h ↦ ?_, fun h ↦ ?_, by simp, by simp⟩
  · simp
  · rintro ⟨d, e⟩ (he : e = 0) f
    subst he
    have hf : f (d, 0) = d * f (1, 0) := by
      rw [show ((d, 0) : ℂ × ℂ) = d • ((1 : ℂ), (0 : ℂ)) by simp, map_smul, smul_eq_mul]
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.id_apply, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, add_zero,
      sub_zero, hf]
    ring
  · rintro ⟨d, e⟩ (he : e = 0) h
    subst he
    have h1 := h (1, 0) rfl
    simp only [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.id_apply, mul_one, one_mul, mul_zero, add_zero, sub_zero] at h1
    have hd : d = 0 := by linear_combination h1
    subst hd
    rfl
  · rintro ⟨d, e⟩ (he : e = 0)
    subst he
    simp
  · rintro ⟨d, e⟩ (he : e = 0)
    subst he
    simp only [_root_.neg_apply, _root_.zero_apply, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.id_apply]
    ring
  · have h1 := congrArg (fun F : ℂ × ℂ →L[ℂ] ℂ × ℂ →L[ℂ] ℂ ↦ F (0, 1) (0, 1)) h
    simp at h1
  · have h1 := congrArg (fun F : ℂ × ℂ →L[ℂ] ℂ ↦ F (1, 0)) h
    simp at h1

/-- **A critical configuration read in a chart from the real points of a complex space** (the step
from CMP 102 (82)–(83) through the change of variables (47), abstract): let `Ψ x₀` be critical, let
`Ψ` map the real points of the fibre `{G x = G x₀}` near the real point `x₀` into the class and the
fibre of the data, with `j ∘ Ψ` differentiable along the real lines of `ker G` and `S ∘ Ψ = Re 𝔉`
there. If `ker G` is `σ`-stable and `𝔉′(x₀)` is real on it, `𝔉′(x₀) (σ δ) = conj (𝔉′(x₀) δ)`, then
`𝔉′(x₀) = 0` on `ker G` (`Submodule.forall_re_eq_zero_of_eq_iff_forall_eq_zero`). -/
theorem IsCriticalConfiguration.apply_eq_zero_of_chart_of_real {C D E X Z : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [NormedAddCommGroup X] [NormedSpace ℂ X]
    [AddCommGroup Z] [Module ℂ Z] {j : C → E} {S : C → ℝ} {M : C → D} {R : Set C} {V : D}
    {Ψ : X → C} {x₀ : X} (hU : IsCriticalConfiguration j S M R V (Ψ x₀)) {σ : X →ₗ⋆[ℂ] X}
    (hσ : ∀ x, σ (σ x) = x) (hx₀ : σ x₀ = x₀) {G : X →ₗ[ℂ] Z} (hG : ∀ x, G x = 0 → G (σ x) = 0)
    (hfib : ∀ᶠ x in 𝓝 x₀, σ x = x → G x = G x₀ → Ψ x ∈ R ∧ M (Ψ x) = V)
    (hj : ∀ δ, σ δ = δ → G δ = 0 →
      DifferentiableAt ℝ (fun t : ℝ ↦ j (Ψ (x₀ + (t : ℂ) • δ))) 0)
    {𝔉 : X → ℂ} {𝔉' : X →L[ℂ] ℂ} (h𝔉 : HasFDerivAt 𝔉 𝔉' x₀)
    (hS : ∀ᶠ x in 𝓝 x₀, σ x = x → G x = G x₀ → S (Ψ x) = (𝔉 x).re)
    (hreal : ∀ δ, G δ = 0 → 𝔉' (σ δ) = starRingEnd ℂ (𝔉' δ)) :
    ∀ δ, G δ = 0 → 𝔉' δ = 0 := by
  have hre : ∀ δ ∈ LinearMap.ker G, σ δ = δ → ((𝔉' : X →ₗ[ℂ] ℂ) δ).re = 0 := by
    intro δ hδ hσδ
    rw [LinearMap.mem_ker] at hδ
    have hc : Tendsto (fun t : ℝ ↦ x₀ + (t : ℂ) • δ) (𝓝 0) (𝓝 x₀) := by
      have hcont : Continuous (fun t : ℝ ↦ x₀ + (t : ℂ) • δ) :=
        continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
      simpa using hcont.tendsto 0
    have hreal_t : ∀ t : ℝ, σ (x₀ + (t : ℂ) • δ) = x₀ + (t : ℂ) • δ := fun t ↦ by
      rw [map_add, LinearMap.map_smulₛₗ, hx₀, hσδ, Complex.conj_ofReal]
    have hG_t : ∀ t : ℝ, G (x₀ + (t : ℂ) • δ) = G x₀ := fun t ↦ by
      rw [map_add, map_smul, hδ, smul_zero, add_zero]
    have h0 := hU.2.2 (fun t ↦ Ψ (x₀ + (t : ℂ) • δ)) (by simp)
      (by filter_upwards [hc.eventually hfib] with t ht using ht (hreal_t t) (hG_t t))
      (hj δ hσδ hδ)
    have hγ : HasDerivAt (fun t : ℝ ↦ x₀ + (t : ℂ) • δ) δ 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.smul_const δ).const_add x₀
      simpa using h1
    have h2 := (h𝔉.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
    have h1 : HasDerivAt (fun t : ℝ ↦ (𝔉 (x₀ + (t : ℂ) • δ)).re) (𝔉' δ).re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    have h3 : HasDerivAt (fun t : ℝ ↦ (𝔉 (x₀ + (t : ℂ) • δ)).re) 0 0 := by
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [hc.eventually hS] with t ht using (ht (hreal_t t) (hG_t t)).symm
    exact h1.unique h3
  intro δ hδ
  exact (Submodule.forall_re_eq_zero_of_eq_iff_forall_eq_zero hσ (K := LinearMap.ker G)
    (fun x hx ↦ LinearMap.mem_ker.2 (hG x (LinearMap.mem_ker.1 hx)))
    (ℓ := (𝔉' : X →ₗ[ℂ] ℂ)) fun x hx ↦ hreal x (LinearMap.mem_ker.1 hx)).1 hre δ
    (LinearMap.mem_ker.2 hδ)

/-- **Witness of `IsCriticalConfiguration.apply_eq_zero_of_chart_of_real`**, all its premises
together on `ℂ × ℂ`: `σ` the conjugation, `G = snd`, `𝔉 z = z₁ z₁ + z₂` with `𝔉′(0) = snd`, the
chart `id` and the problem `Re 𝔉` on the real points of the fibre `{z₂ = 0}`, critical at `0` as a
minimum. Exercises: (iii) NON-DEGENERACY: `𝔉′(0) ≠ 0`, `ker G ≠ ⊥`, `σ ≠ id`. -/
theorem apply_eq_zero_of_chart_of_real_witness :
    ∃ (σ : ℂ × ℂ →ₗ⋆[ℂ] ℂ × ℂ) (G : ℂ × ℂ →ₗ[ℂ] ℂ) (𝔉 : ℂ × ℂ → ℂ) (𝔉' : ℂ × ℂ →L[ℂ] ℂ),
      (∀ x, σ (σ x) = x) ∧ σ 0 = 0 ∧ (∀ x, G x = 0 → G (σ x) = 0) ∧
      IsCriticalConfiguration (id : ℂ × ℂ → ℂ × ℂ) (fun z ↦ (𝔉 z).re) (fun z ↦ G z)
        {z | σ z = z} 0 (id 0) ∧
      (∀ᶠ x in 𝓝 (0 : ℂ × ℂ), σ x = x → G x = G 0 → id x ∈ {z | σ z = z} ∧ G (id x) = 0) ∧
      (∀ δ, σ δ = δ → G δ = 0 →
        DifferentiableAt ℝ (fun t : ℝ ↦ id (id ((0 : ℂ × ℂ) + (t : ℂ) • δ))) 0) ∧
      HasFDerivAt 𝔉 𝔉' 0 ∧
      (∀ᶠ x in 𝓝 (0 : ℂ × ℂ), σ x = x → G x = G 0 → (𝔉 (id x)).re = (𝔉 x).re) ∧
      (∀ δ, G δ = 0 → 𝔉' (σ δ) = starRingEnd ℂ (𝔉' δ)) ∧ 𝔉' ≠ 0 ∧ LinearMap.ker G ≠ ⊥ ∧
      σ (Complex.I, 0) ≠ (Complex.I, 0) := by
  have h𝔉 : HasFDerivAt (fun z : ℂ × ℂ ↦ z.1 * z.1 + z.2) (ContinuousLinearMap.snd ℂ ℂ ℂ) 0 := by
    have h1 := ((hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ))).mul
      (hasFDerivAt_fst (𝕜 := ℂ) (p := (0 : ℂ × ℂ)))).add
        (hasFDerivAt_snd (𝕜 := ℂ) (p := (0 : ℂ × ℂ)))
    refine h1.congr_fderiv (ContinuousLinearMap.ext fun z ↦ ?_)
    simp
  have hdiff : DifferentiableAt ℝ (fun z : ℂ × ℂ ↦ (z.1 * z.1 + z.2).re) 0 :=
    Complex.reCLM.differentiableAt.comp _ (h𝔉.differentiableAt.restrictScalars ℝ)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℂ × ℂ →ₗ⋆[ℂ] ℂ × ℂ,
      ∀ z, σ z = (starRingEnd ℂ z.1, starRingEnd ℂ z.2) :=
    ⟨{ toFun := fun z ↦ (starRingEnd ℂ z.1, starRingEnd ℂ z.2)
       map_add' := fun x y ↦ by simp
       map_smul' := fun c x ↦ by simp }, fun _ ↦ rfl⟩
  refine ⟨σ, LinearMap.snd ℂ ℂ ℂ, fun z ↦ z.1 * z.1 + z.2, ContinuousLinearMap.snd ℂ ℂ ℂ,
    fun x ↦ by simp [hσ], map_zero σ, fun x hx ↦ ?_, ?_,
    Eventually.of_forall fun x hx hG ↦ ⟨hx, hG.trans (map_zero _)⟩, fun δ _ _ ↦ ?_, h𝔉,
    Eventually.of_forall fun _ _ _ ↦ rfl, fun δ _ ↦ by simp [hσ], fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · simp only [LinearMap.snd_apply] at hx
    simp [hσ, hx]
  · refine IsMinimalConfiguration.isCriticalConfiguration (S' := fun z : ℂ × ℂ ↦
      (z.1 * z.1 + z.2).re) (fun _ ↦ rfl) hdiff ⟨map_zero σ, map_zero _, fun U' hU' hM ↦ ?_⟩
    have h0 : σ U' = U' := hU'
    rw [hσ] at h0
    have him : U'.1.im = 0 := by
      have h1 := congrArg (fun z : ℂ × ℂ ↦ z.1.im) h0
      simp only [Complex.conj_im] at h1
      linarith
    have h2 : U'.2 = 0 := hM
    simp [h2, Complex.mul_re, him, mul_self_nonneg]
  · exact (((hasDerivAt_id (0 : ℝ)).ofReal_comp.smul_const δ).const_add
      (0 : ℂ × ℂ)).differentiableAt.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  · have h1 := congrArg (fun F : ℂ × ℂ →L[ℂ] ℂ ↦ F (0, 1)) h
    simp at h1
  · have h1 : ((1 : ℂ), (0 : ℂ)) ∈ LinearMap.ker (LinearMap.snd ℂ ℂ ℂ) := by simp
    rw [h, Submodule.mem_bot] at h1
    simp at h1
  · rw [hσ]
    norm_num [Prod.ext_iff, Complex.ext_iff]

end LatticeGauge

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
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

include htr hb in
/-- **The trace pairing with the dual gradient is the functional**: `∑_l τ (x_l ∇f(l)) = f x`
(`⟨δA′, δV/δA′⟩ = V′(A′) δA′` in (99)). -/
theorem sum_trace_mul_toFun_dualGradient [FiniteDimensional ℂ A] {Λ κ' κ'' : Type*}
    [Fintype Λ] [DecidableEq Λ] [Fintype κ'] [Fintype κ''] (S : ScaledSupData ℂ Λ κ' A)
    (T : ScaledSupData ℂ Λ κ'' A) (f : ScaledSup S →L[ℂ] ℂ) (x : ScaledSup S) :
    ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (ScaledSup.toFun x l *
      ScaledSup.toFun (ScaledSup.dualGradient S T (fun c ↦ (b c : A)) f) l) = f x :=
  sum_trace_mul_toFun_dualGradient_of_mem_span (𝔤 := selfAdjoint.submodule ℝ A) b le_rfl τ htr hb
    S T f x (fun l ↦ Submodule.eq_top_iff'.mp span_selfAdjoint (ScaledSup.toFun x l))

/-- **The operator of (111) exists when the second variation is nondegenerate on the tangent
space**: for a continuous bilinear `Bc` nondegenerate on `ker G`, some `𝔊` from `T` to `S` with
values in `ker G` has `Bc (𝔊 w) δ = ∑_l τ (δ_l w_l)` for every `δ ∈ ker G`. -/
theorem exists_forall_eq_zero_and_forall_apply_eq_sum_trace_mul [FiniteDimensional ℂ A]
    {Λ κ' κ'' Z : Type*} [Fintype Λ] [Fintype κ'] [Fintype κ'']
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] (S : ScaledSupData ℂ Λ κ' A)
    (T : ScaledSupData ℂ Λ κ'' A) (G : ScaledSup S →L[ℂ] Z)
    (Bc : ScaledSup S →L[ℂ] ScaledSup S →L[ℂ] ℂ)
    (hβ : ∀ x, G x = 0 → (∀ δ, G δ = 0 → Bc x δ = 0) → x = 0) :
    ∃ 𝔊 : ScaledSup T →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) ∧
      ∀ δ, G δ = 0 → ∀ w, Bc (𝔊 w) δ = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
        A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l) := by
  obtain ⟨𝔊, h𝔊K, h𝔊⟩ := Submodule.exists_forall_mem_and_forall_apply_apply_eq
    (U := LinearMap.ker G.toLinearMap) (b := Bc.flip.toLinearMap₁₂)
    (fun x hx h ↦ hβ x hx fun δ hδ ↦ h δ hδ)
    (LinearMap.mk₂ ℂ (fun (δ : ScaledSup S) (w : ScaledSup T) ↦ ∑ l,
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun w l))
      (fun δ δ' w ↦ by
        simp only [ScaledSup.toFun_add, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib])
      (fun c δ w ↦ by
        simp only [ScaledSup.toFun_smul, Pi.smul_apply, smul_mul_assoc, map_smul,
          Finset.smul_sum])
      (fun δ w w' ↦ by
        simp only [ScaledSup.toFun_add, Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib])
      (fun c δ w ↦ by
        simp only [ScaledSup.toFun_smul, Pi.smul_apply, mul_smul_comm, map_smul,
          Finset.smul_sum]))
  exact ⟨LinearMap.toContinuousLinearMap 𝔊, h𝔊K, fun δ hδ w ↦ h𝔊 δ hδ w⟩

open scoped Matrix.Norms.L2Operator in
/-- **Reduction of CMP 102 Proposition 5 at the lift of `H_π`, in the norm (43), to the
nondegeneracy of `⟨·, Δ₁ ·⟩` on the tangent space** (T. Bałaban, CMP 102 (1985), 277,
(99)–(112), pp. 293–294): in the regime of `exists_isCriticalConfiguration_re_iff_covariantGrad`,
for every constraint `G`, ball (77) of radius `ε₃ ≤ r`, `A′` in it and operator `𝔊` from
`|·|_(-3)` to `S` with values in `ker G` and `⟨δ, Δ₁ 𝔊 w⟩ = ⟨δ, w⟩` on `ker G` (the operator of
(111)), if `⟨·, Δ₁ ·⟩` is nondegenerate on `ker G`: `H₁ B` exists and is unique, and for
`A′ = A₁ + H₁ B` we have (102), (104), and `A′` is critical for `Re 𝔉` on its fibre iff `A₁`
solves (111) `A₁ + 𝔊 J + 𝔊 ∇V(A₁ + H₁ B) = 0`, `∇` the dual gradient and `J` the gradient of
the linear term of (81). -/
theorem exists_isCriticalConfiguration_re_iff_dualGradient_covariantGrad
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
          ∀ {Zc : Type*} [NormedAddCommGroup Zc] [NormedSpace ℂ Zc] (G : ScaledSup S →L[ℂ] Zc)
            (ε₃ : ℝ), ε₃ ≤ r → ∀ A' : ScaledSup S, ‖A'‖ < ε₃ →
          ∀ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, (∀ w, G (𝔊 w) = 0) →
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) →
            (∀ x, G x = 0 → (∀ δ, G δ = 0 → β δ x = 0) → x = 0) →
            (∃! HB : ScaledSup S, G HB = G A' ∧ ∀ δ, G δ = 0 → β δ HB = 0) ∧
            ∀ A₁ HB : ScaledSup S, A₁ + HB = A' → G HB = G A' → (∀ δ, G δ = 0 → β δ HB = 0) →
              G A₁ = 0 ∧ (‖HB‖ < ε₃ → ‖A₁‖ < 2 * ε₃) ∧
              (IsCriticalConfiguration id (fun B ↦ (Act 0 + fderiv ℂ Act 0 (T B) +
                  (1 / 2 : ℂ) * (P (T B) (T B) -
                    fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) + V B).re)
                  G (Metric.ball 0 ε₃) (G A') A' ↔
                A₁ + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                    ((fderiv ℂ Act 0).comp T)) +
                  𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) (fderiv ℂ V (A₁ + HB))) =
                    0) := by
  refine (exists_isCriticalConfiguration_re_iff_covariantGrad.{_, _, _, _, 0} (ι := ι) b τ
    htr hb hL ha proj hproj).elim fun r h ↦ h.elim fun αs h ↦ h.elim fun ϱs h ↦
      h.elim fun νs h ↦ ?_
  refine ⟨r, αs, ϱs, νs, h.1, h.2.1, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q'
    hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V Y₃ β Zc _ _ G ε₃ hε₃ A' hA' 𝔊 h𝔊K h𝔊 hβ
  have key := (h.2.2 N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀
    hH₀ S hS P hP G ε₃ hε₃ A' hA').1
  have hcore := existsUnique_and_forall_add_half_sub_add_eq_zero_iff_add_add_eq_zero
    (P.bilinearComp T T) ((fderiv ℂ Act 0).comp (T.comp H)) (fderiv ℂ (fderiv ℂ Φ) 0) G
    (𝔊.comp (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))))
    (fun f ↦ h𝔊K (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) f))
    (fun δ hδ f ↦ (h𝔊 δ hδ (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) f)).trans
      (sum_trace_mul_toFun_dualGradient b τ htr hb S Y₃ f δ)) hβ A'
  refine ⟨hcore.1, fun A₁ HB hA hHB hHΔ ↦ ?_⟩
  subst hA
  have h2 := hcore.2 ((fderiv ℂ Act 0).comp T) (fderiv ℂ V (A₁ + HB)) A₁ HB rfl hHB hHΔ
  refine ⟨h2.1, fun hr ↦ ?_, key.trans (h2.2.trans Iff.rfl)⟩
  have h3 := (norm_sub_lt_two_mul_and_norm_add_lt_three_mul hr).1 _ hA'
  rwa [add_sub_cancel_right] at h3

open scoped Matrix.Norms.L2Operator in
/-- **Reduction of the uniqueness of CMP 102 Propositions 5–6 at the lift of `H_π`, in the norm
(43)** (T. Bałaban, CMP 102 (1985), 277, (99)–(121), pp. 293–296): in the regime of both
propositions, with `a₄` chosen before the volume, for every constraint `G`, ball (77) of radius
`ε₃ ≤ r`, operator `𝔊` of (111) with `‖𝔊‖ ≤ B₀` and the second variation nondegenerate on
`ker G`, `|J|_(-3) ≤ C₁ B₃ ε₁` and `2 B₀ C₁ B₃ ε₁ ≤ ε₄ ≤ a₄`: there is `A₁(·)` analytic on the
offsets `‖𝔄‖ < 2 d L B₀ C₁ ε₁` such that for every `H₁ B` there (orthogonal to `ker G`), the
critical configurations `A′` of the ball (77) with the data of `H₁ B` and `A′ - H₁ B` in the space
(115) are exactly `A₁(H₁ B) + H₁ B`. -/
theorem exists_analyticOnNhd_isCriticalConfiguration_re_iff_eq_add_covariantGrad
    [Nonempty ι] [Nonempty κ] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) {B₀ C₁ B₃ : ℝ} (hB₀ : 0 < B₀)
    (hC₁ : 0 < C₁) (hB₃ : 0 < B₃) :
    ∃ r a₄ αs ϱs : ℝ, ∃ νs : ℕ, 0 < r ∧ 0 < a₄ ∧ 0 < αs ∧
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
          let J := ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) ((fderiv ℂ Act 0).comp T)
          ∀ {Zc : Type*} [NormedAddCommGroup Zc] [NormedSpace ℂ Zc] (G : ScaledSup S →L[ℂ] Zc)
            (ε₃ : ℝ), ε₃ ≤ r →
          ∀ 𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S, ‖𝔊‖ ≤ B₀ → (∀ w, G (𝔊 w) = 0) →
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) →
            (∀ x, G x = 0 → (∀ δ, G δ = 0 → β δ x = 0) → x = 0) →
          ∀ ε₁ ε₄ : ℝ, 0 < ε₁ → ‖J‖ ≤ C₁ * B₃ * ε₁ → 2 * B₀ * C₁ * B₃ * ε₁ ≤ ε₄ → ε₄ ≤ a₄ →
          ∃ 𝒜₁ : ScaledSup S → ScaledSup S,
            AnalyticOnNhd ℂ 𝒜₁ (Metric.ball 0 (2 * Fintype.card ι * L * B₀ * C₁ * ε₁)) ∧
            ∀ HB ∈ Metric.ball (0 : ScaledSup S) (2 * Fintype.card ι * L * B₀ * C₁ * ε₁),
              (∀ δ, G δ = 0 → β δ HB = 0) → G (𝒜₁ HB) = 0 ∧ ‖𝒜₁ HB‖ < ε₄ ∧
              ∀ A' : ScaledSup S, ‖A'‖ < ε₃ → G A' = G HB →
                ((IsCriticalConfiguration id (fun B ↦ (Act 0 + fderiv ℂ Act 0 (T B) +
                    (1 / 2 : ℂ) * (P (T B) (T B) -
                      fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B)))) + V B).re)
                    G (Metric.ball 0 ε₃) (G A') A' ∧ ‖A' - HB‖ < ε₄) ↔ A' = 𝒜₁ HB + HB) := by
  refine (exists_isCriticalConfiguration_re_iff_dualGradient_covariantGrad (ι := ι) b
    τ htr hb hL ha proj hproj).elim fun r h ↦ h.elim fun αs₁ h ↦ h.elim fun ϱs₁ h ↦
      h.elim fun νs₁ h ↦ ?_
  refine (exists_analyticOnNhd_eq_neg_dualGradient_covariantGrad (ι := ι) b τ htr hb hL ha proj
    hproj hB₀ hC₁ hB₃).elim fun a₄ h' ↦ h'.elim fun αs₂ h' ↦ h'.elim fun ϱs₂ h' ↦
      h'.elim fun νs₂ h' ↦ ?_
  refine ⟨r, a₄, min αs₁ αs₂, max ϱs₁ ϱs₂, max νs₁ νs₂, h.1, h'.1, lt_min h.2.1 h'.2.1,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V Y₃ β J Zc _ _ G ε₃ hε₃ 𝔊 h𝔊n h𝔊K h𝔊 hβ ε₁ ε₄ hε₁ hJ h24 hε₄
  have h5 := h.2.2 N K Mc (le_of_max_le_left hN) ϱ Ω hΩ (le_of_max_le_left hϱ) W α hα
    (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP G ε₃ hε₃
  have h6 := h'.2.2 N K Mc (le_of_max_le_right hN) ϱ Ω hΩ (le_of_max_le_right hϱ) W α hα
    (hαα.trans (min_le_right _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP 𝔊 h𝔊n J
    ε₁ ε₄ hε₁ hJ h24 hε₄
  refine h6.elim fun 𝒜₁ h6 ↦ ⟨𝒜₁, h6.1, fun HB hHB hHΔ ↦ ?_⟩
  have h𝒜 := h6.2 HB hHB
  have hG : G (𝒜₁ HB) = 0 := by
    have e := congrArg G h𝒜.2.2.1
    rwa [map_add, map_add, h𝔊K, h𝔊K, add_zero, add_zero, map_zero] at e
  refine ⟨hG, h𝒜.1, fun A' hA' hGA ↦ ?_⟩
  have h5' := ((h5 A' hA' 𝔊 h𝔊K h𝔊 hβ).2 (A' - HB) HB (sub_add_cancel A' HB) hGA.symm hHΔ).2.2
  refine ⟨fun hc ↦ ?_, fun hA ↦ ?_⟩
  · have e := h𝒜.2.2.2 (A' - HB) hc.2 (h5'.1 hc.1)
    rw [← e, sub_add_cancel]
  · subst hA
    have e : 𝒜₁ HB + HB - HB = 𝒜₁ HB := add_sub_cancel_right _ _
    refine ⟨h5'.2 ?_, by rw [e]; exact h𝒜.1⟩
    rw [e]
    exact h𝒜.2.2.1

open scoped Matrix.Norms.L2Operator in
/-- **Reduction of CMP 102 Proposition 5 (112) at the lift of `H_π`, in the norm (43), to the
chart premises** (T. Bałaban, CMP 102 (1985), 277, (47), (74), (82)–(83), (99)–(112),
pp. 284–294): in the regime of `exists_isCriticalConfiguration_re_iff_dualGradient_covariantGrad`,
let `Ψ A′` be a critical configuration of a problem `(j, S, M, R, V)` (the print's `U₁` in
(19)–(21)) read in a chart `Ψ` (the print's `A′ ↦ exp iη[A′ − H D(A′)]`) at a real point `A′` of
the ball (77): `Ψ` maps the real points of the fibre `{G x = G A′}` into `R` and the fibre of `V`,
`j ∘ Ψ` is differentiable along their lines and `S ∘ Ψ = Re 𝔉` there ((74)), `ker G` is stable
under the conjugation `σ` and `𝔉′(A′)` is real on it. For the operator `𝔊` of (111) and
`⟨·, Δ₁ ·⟩` nondegenerate on `ker G`: `A′ = A₁ + H₁ B` with `A₁` a solution of (111) in (104), and
the critical configuration is `Ψ (A₁ + H₁ B)` ((112)). Not proved here: the chart premises at the
chart of Proposition 3 (`exists_linearizingMap_structureNewCoordC_spec_of_layer`), with (74) from
`exists_clm_symm_eq_gaugeComplementHessian_dotProduct_of_landau` and the reality of the chart. -/
theorem exists_add_dualGradient_eq_zero_of_critical_chart_covariantGrad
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
          ∀ {C Dt E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (j : C → E)
            (Sa : C → ℝ) (Md : C → Dt) (R : Set C) (Vd : Dt) (Ψ : ScaledSup S → C),
            IsCriticalConfiguration j Sa Md R Vd (Ψ A') →
            (∀ᶠ x in 𝓝 A', σ x = x → G x = G A' → Ψ x ∈ R ∧ Md (Ψ x) = Vd) →
            (∀ δ, σ δ = δ → G δ = 0 →
              DifferentiableAt ℝ (fun t : ℝ ↦ j (Ψ (A' + (t : ℂ) • δ))) 0) →
            (∀ᶠ x in 𝓝 A', σ x = x → G x = G A' → Sa (Ψ x) = (𝔉 x).re) →
            ∃ A₁ HB : ScaledSup S, A₁ + HB = A' ∧ G HB = G A' ∧ (∀ δ, G δ = 0 → β δ HB = 0) ∧
              G A₁ = 0 ∧ (‖HB‖ < ε₃ → ‖A₁‖ < 2 * ε₃) ∧
              A₁ + 𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A))
                  ((fderiv ℂ Act 0).comp T)) +
                𝔊 (ScaledSup.dualGradient S Y₃ (fun c ↦ (b c : A)) (fderiv ℂ V (A₁ + HB))) = 0 ∧
              Ψ A' = Ψ (A₁ + HB) := by
  refine (exists_norm_fderiv_remainderFunctional_le_sq_covariantGrad (ι := ι) b τ htr hb
    hL ha proj hproj).elim fun r₁ h ↦ h.elim fun _a₃ h ↦ h.elim fun αs₁ h ↦
      h.elim fun _C₄ h ↦ h.elim fun ϱs₁ h ↦ h.elim fun νs₁ h ↦ ?_
  refine (exists_isCriticalConfiguration_re_iff_dualGradient_covariantGrad (ι := ι) b
    τ htr hb hL ha proj hproj).elim fun r₂ h' ↦ h'.elim fun αs₂ h' ↦ h'.elim fun ϱs₂ h' ↦
      h'.elim fun νs₂ h' ↦ ?_
  refine ⟨min r₁ r₂, min αs₁ αs₂, max ϱs₁ ϱs₂, max νs₁ νs₂, lt_min h.1 h'.1,
    lt_min h.2.2.1 h'.2.1, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Qb hQb Wb hWb Q' hQ' D hD Rℓ
    hRℓ H₀ hH₀ S hS ↦ ?_⟩
  intro Φ Dl P hP Act T H V Y₃ β 𝔉 Zc _ _ G ε₃ hε₃ A' hA' 𝔊 h𝔊K h𝔊 hβ σ hσ hσA hGσ hreal C Dt E
    _ _ _ j Sa Md R Vd Ψ hU hfib hj hSΨ
  have h4 := h.2.2.2.2 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ)
    W α hα (hαα.trans (min_le_left _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP
  have hVd : DifferentiableAt ℂ V A' :=
    (h4.1 A' (mem_ball_zero_iff.2 (hA'.trans_le (hε₃.trans (min_le_left _ _))))).differentiableAt
  have h70 := h'.2.2 N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ)
    W α hα (hαα.trans (min_le_right _ _)) hW Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS P hP
    G ε₃ (hε₃.trans (min_le_right _ _)) A' hA' 𝔊 h𝔊K h𝔊 hβ
  have h𝔉 : HasFDerivAt 𝔉 _ A' := hasFDerivAt_add_half_sub_add (Act 0) ((fderiv ℂ Act 0).comp T)
    (P.bilinearComp T T) ((fderiv ℂ Act 0).comp (T.comp H)) (fderiv ℂ (fderiv ℂ Φ) 0)
    hVd.hasFDerivAt
  have hcore := IsCriticalConfiguration.apply_eq_zero_of_chart_of_real hU hσ hσA
    (G := G.toLinearMap) hGσ hfib hj h𝔉 hSΨ fun δ hδ ↦ by
      simpa only [h𝔉.fderiv] using hreal δ hδ
  have hcrit := (isCriticalConfiguration_id_re_iff_forall_apply_eq_zero h𝔉 G
    (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hA'))).2 hcore
  obtain ⟨HB, ⟨hHB1, hHB2⟩, -⟩ := h70.1
  have h2 := h70.2 (A' - HB) HB (sub_add_cancel A' HB) hHB1 hHB2
  exact ⟨A' - HB, HB, sub_add_cancel A' HB, hHB1, hHB2, h2.1, h2.2.1, h2.2.2.1 hcrit,
    by rw [sub_add_cancel]⟩

end Regime

/-- info:
'LatticeGauge.Multiscale.exists_isCriticalConfiguration_re_iff_dualGradient_covariantGrad'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_isCriticalConfiguration_re_iff_dualGradient_covariantGrad

/-- info:
'LatticeGauge.Multiscale.exists_analyticOnNhd_isCriticalConfiguration_re_iff_eq_add_covariantGrad'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_analyticOnNhd_isCriticalConfiguration_re_iff_eq_add_covariantGrad

/-- info:
'LatticeGauge.Multiscale.exists_add_dualGradient_eq_zero_of_critical_chart_covariantGrad'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_add_dualGradient_eq_zero_of_critical_chart_covariantGrad

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.existsUnique_and_forall_add_half_sub_add_eq_zero_iff_add_add_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.existsUnique_and_forall_add_half_sub_add_eq_zero_iff_add_add_eq_zero

/-- info:
'LatticeGauge.exists_forall_add_half_sub_add_eq_zero_witness'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_forall_add_half_sub_add_eq_zero_witness

/-- info:
'LatticeGauge.Multiscale.sum_trace_mul_toFun_dualGradient'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_trace_mul_toFun_dualGradient

/-- info:
'LatticeGauge.Multiscale.exists_forall_eq_zero_and_forall_apply_eq_sum_trace_mul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_forall_eq_zero_and_forall_apply_eq_sum_trace_mul

/-- info:
'LatticeGauge.IsCriticalConfiguration.apply_eq_zero_of_chart_of_real'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsCriticalConfiguration.apply_eq_zero_of_chart_of_real

/-- info:
'LatticeGauge.apply_eq_zero_of_chart_of_real_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.apply_eq_zero_of_chart_of_real_witness
