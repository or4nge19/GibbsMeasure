/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.IntegrationByPartsBanach
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Moments.Covariance

/-!
# Gaussian integration by parts for jointly Gaussian random variables

If `(Y₀, Y)` is jointly Gaussian, `Y₀ : Ω → ℝ`, `Y : Ω → E` with `E` a separable Banach space,
and `φ : E → ℝ` is differentiable with `φ` and `Dφ` of polynomial growth, then

`∫ (Y₀ - 𝔼 Y₀) φ(Y) dP = ∫ Dφ(Y) c dP`, `c = ∫ (Y₀ - 𝔼 Y₀) • Y dP`

(`ProbabilityTheory.HasGaussianLaw.integral_sub_mul_eq_integral_fderiv_integral_smul`); the
direction `c` is the cross-covariance vector, `L c = Cov(Y₀, L ∘ Y)` for every continuous linear
`L` (`ProbabilityTheory.HasGaussianLaw.apply_integral_sub_smul`). This is the Cameron–Martin
integration by parts (`cameronMartin_integral_by_parts_polyGrowth`) for the law of `(Y₀, Y)`
along the Cameron–Martin vector of the first coordinate, read back on `Ω`. No centring and no
non-degeneracy are assumed.

For finitely many real coordinates `Y = (Yᵢ)_{i ∈ ι}`, `c = (Cov(Y₀, Yᵢ))ᵢ`
(`ProbabilityTheory.HasGaussianLaw.integral_sub_mul_eq_integral_fderiv_of_polyGrowth`), with the
bounded case `ProbabilityTheory.HasGaussianLaw.integral_sub_mul_eq_integral_fderiv` and the
Gaussian-process form `ProbabilityTheory.IsGaussianProcess.integral_sub_mul_eq_integral_fderiv`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace E] [SecondCountableTopology E]

omit [CompleteSpace E] [SecondCountableTopology E] in
/-- A dual vector, as an element of the Cameron–Martin space, is a.e. the centered functional:
`cmOfDual μ L =ᵐ[μ] L - L (∫ y, y ∂μ)`. -/
lemma cmOfDual_aeEq_sub {μ : Measure E} [HasTwoMoments μ] (L : StrongDual ℝ E) :
    ((cmOfDual μ L : cameronMartin μ) : E → ℝ) =ᵐ[μ] fun x ↦ L x - L (∫ y, y ∂μ) := by
  simpa [cmOfDual_apply] using StrongDual.centeredToLp_apply (μ := μ) memLp_two_id L

/-- The cross-covariance vector `c = ∫ (Y₀ - 𝔼 Y₀) • Y` of a jointly Gaussian pair satisfies
`L c = Cov(Y₀, L ∘ Y)` for every continuous linear functional `L`. -/
lemma HasGaussianLaw.apply_integral_sub_smul {Y₀ : Ω → ℝ} {Y : Ω → E}
    (hY : HasGaussianLaw (fun ω ↦ (Y₀ ω, Y ω)) P) (L : StrongDual ℝ E) :
    L (∫ ω, (Y₀ ω - P[Y₀]) • Y ω ∂P) = cov[Y₀, fun ω ↦ L (Y ω); P] := by
  have := hY.isProbabilityMeasure
  have h₀ : MemLp Y₀ 2 P := hY.fst.memLp_two
  have h₁ : MemLp Y 2 P := hY.snd.memLp_two
  have hint : Integrable (fun ω ↦ (Y₀ ω - P[Y₀]) • Y ω) P :=
    (h₀.sub (memLp_const _)).smul h₁ |>.integrable le_rfl
  have hLY : MemLp (fun ω ↦ L (Y ω)) 2 P := L.comp_memLp' h₁
  rw [← L.integral_comp_comm hint, covariance]
  simp only [map_smul, smul_eq_mul]
  set m := P[Y₀]
  set c := P[fun ω ↦ L (Y ω)]
  have hA : Integrable (fun ω ↦ (Y₀ ω - m) * L (Y ω)) P :=
    (h₀.sub (memLp_const m)).integrable_mul hLY
  have hB : Integrable (fun ω ↦ (Y₀ ω - m) * c) P :=
    ((h₀.sub (memLp_const m)).integrable one_le_two).mul_const c
  have hc : ∫ ω, (Y₀ ω - m) * c ∂P = 0 := by
    rw [integral_mul_const, integral_sub (h₀.integrable one_le_two) (integrable_const m)]
    simp [m]
  calc ∫ ω, (Y₀ ω - m) * L (Y ω) ∂P
      = ∫ ω, (Y₀ ω - m) * L (Y ω) ∂P - ∫ ω, (Y₀ ω - m) * c ∂P := by rw [hc, sub_zero]
    _ = ∫ ω, (Y₀ ω - m) * (L (Y ω) - c) ∂P := by
        rw [← integral_sub hA hB]
        congr 1 with ω
        ring


/-- **Gaussian integration by parts for a jointly Gaussian pair.** If `(Y₀, Y)` is jointly
Gaussian (`Y₀` real, `Y` in a separable Banach space `E`) and `φ : E → ℝ` is differentiable with
`φ` and `Dφ` of polynomial growth, then
`∫ (Y₀ - 𝔼 Y₀) φ(Y) dP = ∫ Dφ(Y) c dP` with `c = ∫ (Y₀ - 𝔼 Y₀) • Y dP`. -/
theorem HasGaussianLaw.integral_sub_mul_eq_integral_fderiv_integral_smul
    {Y₀ : Ω → ℝ} {Y : Ω → E} (hY : HasGaussianLaw (fun ω ↦ (Y₀ ω, Y ω)) P)
    {φ : E → ℝ} (hφ : Differentiable ℝ φ) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hφ_growth : ∀ y, |φ y| ≤ C * (1 + ‖y‖) ^ m)
    (hφ'_growth : ∀ y, ‖fderiv ℝ φ y‖ ≤ C * (1 + ‖y‖) ^ m) :
    ∫ ω, (Y₀ ω - P[Y₀]) * φ (Y ω) ∂P =
      ∫ ω, fderiv ℝ φ (Y ω) (∫ ω', (Y₀ ω' - P[Y₀]) • Y ω' ∂P) ∂P := by
  have := hY.isProbabilityMeasure
  have hZ : AEMeasurable (fun ω ↦ (Y₀ ω, Y ω)) P := hY.aemeasurable
  set ν : Measure (ℝ × E) := P.map (fun ω ↦ (Y₀ ω, Y ω)) with hν
  have : IsGaussian ν := hY.isGaussian_map
  let L₀ : StrongDual ℝ (ℝ × E) := ContinuousLinearMap.fst ℝ ℝ E
  set x : cameronMartin ν := cmOfDual ν L₀
  set F : ℝ × E → ℝ := fun z ↦ φ z.2
  -- the mean of the first coordinate
  have hmean : L₀ (∫ z, z ∂ν) = P[Y₀] := by
    have hint : Integrable (fun z : ℝ × E ↦ z) ν := IsGaussian.integrable_id (μ := ν)
    rw [← L₀.integral_comp_comm hint, hν, integral_map hZ (by fun_prop)]
    rfl
  have hx : (fun z ↦ x z) =ᵐ[ν] fun z ↦ z.1 - P[Y₀] := by
    filter_upwards [cmOfDual_aeEq_sub (μ := ν) L₀] with z hz
    rw [hz, hmean]
    rfl
  -- the functional `F = φ ∘ snd`
  have hFd : ∀ z, fderiv ℝ F z = (fderiv ℝ φ z.2).comp (ContinuousLinearMap.snd ℝ ℝ E) :=
    fun z ↦ ((hφ z.2).hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt).fderiv
  have hF : Differentiable ℝ F := hφ.comp differentiable_snd
  have hFg : ∀ z : ℝ × E, |F z| ≤ C * (1 + ‖z‖) ^ m := fun z ↦
    (hφ_growth z.2).trans (by gcongr; exact norm_snd_le z)
  have hFg' : ∀ z : ℝ × E, ‖fderiv ℝ F z‖ ≤ C * (1 + ‖z‖) ^ m := fun z ↦ by
    rw [hFd z]
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_).trans
      ((hφ'_growth z.2).trans (by gcongr; exact norm_snd_le z))
    exact ((fderiv ℝ φ z.2).le_opNorm w.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le w) (norm_nonneg _))
  have hIBP := cameronMartin_integral_by_parts_polyGrowth (μ := ν) x F hF hC hFg hFg'
  -- the direction is the cross-covariance vector
  have hdir : (cmCoe x).2 = ∫ ω', (Y₀ ω' - P[Y₀]) • Y ω' ∂P := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun L ↦ ?_
    rw [hY.apply_integral_sub_smul L, covariance_comm]
    have h1 : L (cmCoe x).2 = (L.comp (ContinuousLinearMap.snd ℝ ℝ E)) (cmCoe x) := rfl
    rw [h1, apply_cmCoe_eq_inner, cmOfDual_inner,
      covarianceBilinDual_eq_covariance (IsGaussian.memLp_two_id (μ := ν)), hν,
      covariance_map (by fun_prop) (by fun_prop) hZ]
    rfl
  have hm1 : AEStronglyMeasurable (fun z : ℝ × E ↦ (z.1 - P[Y₀]) * F z) ν :=
    ((measurable_fst.sub_const _).mul (hφ.continuous.measurable.comp measurable_snd))
      |>.aestronglyMeasurable
  have hm2 : AEStronglyMeasurable
      (fun z : ℝ × E ↦ fderiv ℝ φ z.2 (∫ ω', (Y₀ ω' - P[Y₀]) • Y ω' ∂P)) ν :=
    ((measurable_fderiv_apply_const ℝ φ _).comp measurable_snd).aestronglyMeasurable
  calc ∫ ω, (Y₀ ω - P[Y₀]) * φ (Y ω) ∂P
      = ∫ z, (z.1 - P[Y₀]) * F z ∂ν := by
        rw [hν, integral_map hZ hm1]
    _ = ∫ z, x z * F z ∂ν := integral_congr_ae (hx.mono fun z hz ↦ by
        dsimp only at hz ⊢
        rw [hz])
    _ = ∫ z, fderiv ℝ F z (cmCoe x) ∂ν := hIBP
    _ = ∫ z, fderiv ℝ φ z.2 (cmCoe x).2 ∂ν := by
        congr 1 with z
        rw [hFd z]
        rfl
    _ = ∫ ω, fderiv ℝ φ (Y ω) (∫ ω', (Y₀ ω' - P[Y₀]) • Y ω' ∂P) ∂P := by
        rw [hdir, hν, integral_map hZ hm2]

end Banach

section Finite

variable {ι : Type*} [Fintype ι]

/-- **Gaussian integration by parts** for finitely many jointly Gaussian real variables,
polynomial growth: if `(Y₀, (Yᵢ)_{i ∈ ι})` is jointly Gaussian and `φ : (ι → ℝ) → ℝ` is
differentiable with `φ` and `Dφ` of polynomial growth, then
`∫ (Y₀ - 𝔼 Y₀) φ(Y) = ∫ Dφ(Y) (Cov(Y₀, Yᵢ))ᵢ`. -/
theorem HasGaussianLaw.integral_sub_mul_eq_integral_fderiv_of_polyGrowth
    {Y₀ : Ω → ℝ} {Y : ι → Ω → ℝ} (hY : HasGaussianLaw (fun ω ↦ (Y₀ ω, fun i ↦ Y i ω)) P)
    {φ : (ι → ℝ) → ℝ} (hφ : Differentiable ℝ φ) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hφ_growth : ∀ y, |φ y| ≤ C * (1 + ‖y‖) ^ m)
    (hφ'_growth : ∀ y, ‖fderiv ℝ φ y‖ ≤ C * (1 + ‖y‖) ^ m) :
    ∫ ω, (Y₀ ω - P[Y₀]) * φ (fun i ↦ Y i ω) ∂P =
      ∫ ω, fderiv ℝ φ (fun i ↦ Y i ω) (fun i ↦ cov[Y₀, Y i; P]) ∂P := by
  have hc : (∫ ω', (Y₀ ω' - P[Y₀]) • (fun i ↦ Y i ω') ∂P) = fun i ↦ cov[Y₀, Y i; P] :=
    funext fun i ↦ hY.apply_integral_sub_smul (ContinuousLinearMap.proj i)
  rw [hY.integral_sub_mul_eq_integral_fderiv_integral_smul hφ hC hφ_growth hφ'_growth, hc]

/-- **Gaussian integration by parts** (Stein's identity). If `(Y₀, (Yᵢ)_{i ∈ ι})` is jointly
Gaussian and `φ : (ι → ℝ) → ℝ` is bounded and differentiable with bounded derivative, then
`∫ (Y₀ - 𝔼 Y₀) φ(Y) = ∫ Dφ(Y) (Cov(Y₀, Yᵢ))ᵢ`. -/
theorem HasGaussianLaw.integral_sub_mul_eq_integral_fderiv
    {Y₀ : Ω → ℝ} {Y : ι → Ω → ℝ} (hY : HasGaussianLaw (fun ω ↦ (Y₀ ω, fun i ↦ Y i ω)) P)
    {φ : (ι → ℝ) → ℝ} (hφ : Differentiable ℝ φ) (hφb : ∃ C, ∀ x, |φ x| ≤ C)
    (hφ'b : ∃ C, ∀ x, ‖fderiv ℝ φ x‖ ≤ C) :
    ∫ ω, (Y₀ ω - P[Y₀]) * φ (fun i ↦ Y i ω) ∂P =
      ∫ ω, fderiv ℝ φ (fun i ↦ Y i ω) (fun i ↦ cov[Y₀, Y i; P]) ∂P := by
  obtain ⟨C, hC⟩ := hφb
  obtain ⟨C', hC'⟩ := hφ'b
  have hK : 0 ≤ max C C' := (abs_nonneg _).trans ((hC 0).trans (le_max_left _ _))
  exact hY.integral_sub_mul_eq_integral_fderiv_of_polyGrowth hφ hK (m := 0)
    (fun y ↦ by simpa using (hC y).trans (le_max_left C C'))
    (fun y ↦ by simpa using (hC' y).trans (le_max_right C C'))

/-- Witness for `HasGaussianLaw.integral_sub_mul_eq_integral_fderiv_of_polyGrowth` at
`ι = Unit`, `Y = Y₀`, `φ = id`: for `Y₀` Gaussian, `∫ (Y₀ - 𝔼 Y₀) Y₀ dP = Var Y₀`. -/
theorem HasGaussianLaw.integral_sub_mul_self_eq_variance {Y₀ : Ω → ℝ} (hY : HasGaussianLaw Y₀ P) :
    ∫ ω, (Y₀ ω - P[Y₀]) * Y₀ ω ∂P = Var[Y₀; P] := by
  have := hY.isProbabilityMeasure
  let L : ℝ →L[ℝ] ℝ × (Unit → ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
  have hL : HasGaussianLaw (fun ω ↦ (Y₀ ω, fun _ : Unit ↦ Y₀ ω)) P := hY.map_fun L
  let φ : (Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
  have h := hL.integral_sub_mul_eq_integral_fderiv_of_polyGrowth (Y := fun _ ↦ Y₀) (φ := φ)
    φ.differentiable zero_le_one (m := 1)
    (fun y ↦ by simpa [φ] using (norm_le_pi_norm y ()).trans (le_add_of_nonneg_left zero_le_one))
    (fun y ↦ by
      rw [φ.fderiv, pow_one, one_mul]
      exact (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simpa [φ] using norm_le_pi_norm v ()).trans (le_add_of_nonneg_right (norm_nonneg y)))
  simp only [φ, ContinuousLinearMap.fderiv, ContinuousLinearMap.proj_apply] at h
  rw [h, integral_const, covariance_self hY.aemeasurable]
  simp

end Finite

section Process

variable {T : Type*} {X : T → Ω → ℝ}

/-- **Gaussian integration by parts** for a real Gaussian process, polynomial growth: for
`t₀ : T`, finitely many indices `t : ι → T`, and `φ` differentiable with `φ` and `Dφ` of
polynomial growth, `∫ (X t₀ - 𝔼 X t₀) φ(X t) = ∫ Dφ(X t) (Cov(X t₀, X (t i)))ᵢ`. -/
theorem IsGaussianProcess.integral_sub_mul_eq_integral_fderiv_of_polyGrowth
    (hX : IsGaussianProcess X P) (t₀ : T) {ι : Type*} [Fintype ι] (t : ι → T)
    {φ : (ι → ℝ) → ℝ} (hφ : Differentiable ℝ φ) {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (hφ_growth : ∀ y, |φ y| ≤ C * (1 + ‖y‖) ^ m)
    (hφ'_growth : ∀ y, ‖fderiv ℝ φ y‖ ≤ C * (1 + ‖y‖) ^ m) :
    ∫ ω, (X t₀ ω - P[X t₀]) * φ (fun i ↦ X (t i) ω) ∂P =
      ∫ ω, fderiv ℝ φ (fun i ↦ X (t i) ω) (fun i ↦ cov[X t₀, X (t i); P]) ∂P := by
  classical
  let I : Finset T := insert t₀ (Finset.univ.image t)
  let L : (I → ℝ) →L[ℝ] ℝ × (ι → ℝ) :=
    { toFun x := (x ⟨t₀, Finset.mem_insert_self _ _⟩,
        fun i ↦ x ⟨t i, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
      map_add' x y := rfl
      map_smul' c x := rfl }
  exact HasGaussianLaw.integral_sub_mul_eq_integral_fderiv_of_polyGrowth
    ((hX.hasGaussianLaw I).map L) hφ hC hφ_growth hφ'_growth

/-- **Gaussian integration by parts** for a real Gaussian process: for `t₀ : T`, finitely many
indices `t : ι → T`, and `φ` bounded and differentiable with bounded derivative,
`∫ (X t₀ - 𝔼 X t₀) φ(X t) = ∫ Dφ(X t) (Cov(X t₀, X (t i)))ᵢ`. -/
theorem IsGaussianProcess.integral_sub_mul_eq_integral_fderiv
    (hX : IsGaussianProcess X P) (t₀ : T) {ι : Type*} [Fintype ι] (t : ι → T)
    {φ : (ι → ℝ) → ℝ} (hφ : Differentiable ℝ φ) (hφb : ∃ C, ∀ x, |φ x| ≤ C)
    (hφ'b : ∃ C, ∀ x, ‖fderiv ℝ φ x‖ ≤ C) :
    ∫ ω, (X t₀ ω - P[X t₀]) * φ (fun i ↦ X (t i) ω) ∂P =
      ∫ ω, fderiv ℝ φ (fun i ↦ X (t i) ω) (fun i ↦ cov[X t₀, X (t i); P]) ∂P := by
  obtain ⟨C, hC⟩ := hφb
  obtain ⟨C', hC'⟩ := hφ'b
  have hK : 0 ≤ max C C' := (abs_nonneg _).trans ((hC 0).trans (le_max_left _ _))
  exact hX.integral_sub_mul_eq_integral_fderiv_of_polyGrowth t₀ t hφ hK (m := 0)
    (fun y ↦ by simpa using (hC y).trans (le_max_left C C'))
    (fun y ↦ by simpa using (hC' y).trans (le_max_right C C'))

end Process

end ProbabilityTheory
