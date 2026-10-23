/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.LambdaResample

/-!
# The complete renormalization step on finite measures: conservation of mass

T. Bałaban's effective densities are finite positive measures `ρ_k dV_k` produced by
`ρ_{k+1} = 𝐑 𝐓 ρ_k` (CMP 119 (1988) 243, (0.1)–(0.2), from the review E8; [CA] Def 1.5):
`𝐓` is the image measure under the block-averaging map, the creating step writes `𝐓 ρ_k` as a
finite sum of terms over histories (exact decompositions of unity,
`LargeField.sum_restrict_largeFieldEvent`), and `𝐑` replaces, term by term, the conditional law of
the variables of the components it acts on by a normalised reference law (CMP 122 (1989) 175,
(0.3), (1.100); `Specification.lambdaResample` on first-class components; on second-class
components the reference law lives on a gauge-fixing slice). Each of the three operations
conserves the total mass, which gives clause (i-c) of Theorem 0, `∫ρ_k = ∫ρ_0` ([CA] Thm 4.33
(i-c); CMP 122a (0.4), (1.102)).

* `bind_apply_univ_of_ae`: binding with a kernel that is Markov almost everywhere conserves the
  mass (the reference laws of `𝐑`, normalised wherever they are used: hypothesis (h8) of
  [CA] Thm 4.33);
* `bind_apply_univ_le`: the mass of `μ π` is at most `sup_x π(x)(univ)` times the mass of `μ` (the
  fibre majorant step of [CA] Thm 4.33 (i-b)(2));
* `apply_univ_eq_of_step`: **(i-c)**, along a sequence of levels `S k → E`, for steps
  `ρ_{k+1} = ∑_h (τ_{k,h}) π_{k,h}` with `∑_h τ_{k,h} = (ρ_k).map M_k` and kernels `π_{k,h}`
  Markov `τ_{k,h}`-almost everywhere: `ρ_k(univ) = ρ_0(univ)` for every `k`;
* `apply_univ_eq_of_lambdaResample`: the same with `𝐑` the resampling of an island `Λ_{k,h}`
  with a reference density whose normalisations are positive and finite almost everywhere.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace LatticeGauge.LargeField

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Binding with a kernel of total mass `1` almost everywhere conserves the mass. -/
theorem bind_apply_univ_of_ae {μ : Measure α} {π : α → Measure β} (hπ : AEMeasurable π μ)
    (h1 : ∀ᵐ x ∂μ, π x univ = 1) : μ.bind π univ = μ univ := by
  rw [Measure.bind_apply MeasurableSet.univ hπ, ← lintegral_one]
  exact lintegral_congr_ae (h1.mono fun x hx ↦ hx)

/-- **The fibre majorant**: if every `π x` has mass at most `m`, then `μ π` has mass at most
`m μ(univ)`. -/
theorem bind_apply_univ_le {μ : Measure α} {π : α → Measure β} (hπ : AEMeasurable π μ)
    {m : ℝ≥0∞} (hm : ∀ x, π x univ ≤ m) : μ.bind π univ ≤ m * μ univ := by
  rw [Measure.bind_apply MeasurableSet.univ hπ, ← lintegral_const]
  exact lintegral_mono hm

variable {S : ℕ → Type*} {E : Type*} [MeasurableSpace E]

/-- **Clause (i-c), conservation of mass along the renormalization steps** ([CA] Thm 4.33 (i-c);
CMP 122 (1989) 175, (0.4), (1.102)). Along levels `S k → E`, let each step map `ρ_k` by a
measurable block-averaging map `M_k` (`𝐓`), write the image as a finite sum of terms
`τ_{k,h}` (the decomposition over histories), and bind each term with a kernel `π_{k,h}` that is
Markov `τ_{k,h}`-almost everywhere (`𝐑`). Then every `ρ_k` has the mass of `ρ_0`. -/
theorem apply_univ_eq_of_step {ρ : ∀ k, Measure (S k → E)} {M : ∀ k, (S k → E) → (S (k + 1) → E)}
    (hM : ∀ k, Measurable (M k)) {H : ℕ → Type*} [∀ k, Fintype (H k)]
    {τ : ∀ k, H k → Measure (S (k + 1) → E)}
    (hτ : ∀ k, ∑ h, τ k h = (ρ k).map (M k))
    {π : ∀ k, H k → (S (k + 1) → E) → Measure (S (k + 1) → E)}
    (hπm : ∀ k h, AEMeasurable (π k h) (τ k h)) (hπ : ∀ k h, ∀ᵐ x ∂(τ k h), π k h x univ = 1)
    (hstep : ∀ k, ρ (k + 1) = ∑ h, (τ k h).bind (π k h)) (k : ℕ) :
    ρ k univ = ρ 0 univ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hstep, Measure.coe_finsetSum, Finset.sum_apply]
    simp_rw [bind_apply_univ_of_ae (hπm k _) (hπ k _)]
    rw [← Finset.sum_apply, ← Measure.coe_finsetSum, hτ, Measure.map_apply (hM k)
      MeasurableSet.univ, preimage_univ, ih]

/-- **Clause (i-c) with `𝐑` the resampling of islands**: the steps of `apply_univ_eq_of_step`
with every kernel the normalised λ-resampling `Specification.lambdaResample` of an island
`Λ_{k,h}` with a reference density `h_{k,h}` whose normalisations are positive and finite
almost everywhere (CMP 122 (1989) 175, p. 176). -/
theorem apply_univ_eq_of_lambdaResample (ν : Measure E) [SigmaFinite ν]
    {ρ : ∀ k, Measure (S k → E)} {M : ∀ k, (S k → E) → (S (k + 1) → E)}
    (hM : ∀ k, Measurable (M k)) {H : ℕ → Type*} [∀ k, Fintype (H k)]
    {τ : ∀ k, H k → Measure (S (k + 1) → E)} (hτ : ∀ k, ∑ h, τ k h = (ρ k).map (M k))
    {Λ : ∀ k, H k → Finset (S (k + 1))} {w : ∀ k, H k → (S (k + 1) → E) → ℝ≥0∞}
    (hw : ∀ k h, Measurable (w k h))
    (hZ : ∀ k h, ∀ᵐ η ∂(τ k h), Specification.sigmaFiniteLambdaZ ν (fun _ ↦ w k h) (Λ k h) η ≠ 0 ∧
      Specification.sigmaFiniteLambdaZ ν (fun _ ↦ w k h) (Λ k h) η ≠ ⊤)
    (hstep : ∀ k, ρ (k + 1) =
      ∑ h, Specification.lambdaResample ν (w k h) (hw k h) (Λ k h) (τ k h)) (k : ℕ) :
    ρ k univ = ρ 0 univ :=
  apply_univ_eq_of_step hM hτ
    (fun k h ↦ (Specification.measurable_sigmaFinitePremodifierKernel (hh := hw k h)).aemeasurable)
    (fun k h ↦ (hZ k h).mono fun _ hη ↦
      Specification.sigmaFinitePremodifierKernel_const_apply_univ (hh := hw k h) hη.1 hη.2)
    hstep k

end LatticeGauge.LargeField
