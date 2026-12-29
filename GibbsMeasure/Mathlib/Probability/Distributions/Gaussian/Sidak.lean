/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.LogConcave
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Šidák's inequality

For a centred Gaussian vector `X = (Xᵢ)` and symmetric intervals `Iᵢ` (for instance
`Iᵢ = [-cᵢ, cᵢ]` or `(-cᵢ, cᵢ)`),
```
P(∀ i, Xᵢ ∈ Iᵢ) ≥ ∏ᵢ P(Xᵢ ∈ Iᵢ).
```

## Main statements

* `ProbabilityTheory.multivariateGaussian_mul_le_inter`: the **Khatri–Šidák inequality**,
  `N{⟪w, x⟫ ∈ I} · N(K) ≤ N({⟪w, x⟫ ∈ I} ∩ K)` for a centred Gaussian `N = N(0, S)`, a symmetric
  interval `I` and a measurable convex set `K = -K`.
* `ProbabilityTheory.prod_le_multivariateGaussian_setOf_forall_mem`: **Šidák's inequality**,
  `∏ᵢ N{xᵢ ∈ Iᵢ} ≤ N{∀ i, xᵢ ∈ Iᵢ}`; with `Iᵢ = [-cᵢ, cᵢ]` and `(-cᵢ, cᵢ)`:
  `ProbabilityTheory.prod_le_multivariateGaussian_setOf_forall_abs_le`,
  `ProbabilityTheory.prod_le_multivariateGaussian_setOf_forall_abs_lt`.
* `ProbabilityTheory.HasGaussianLaw.prod_le_measure_forall_mem`: the same for a random vector
  `X : Ω → ι → ℝ` with Gaussian law and centred coordinates.

## Proof

Write `x = R x + ⟪w, x⟫ v` with `v = Var⟪w, x⟫⁻¹ S w` (and `v = 0` when the variance vanishes,
in which case `S w = 0`). Then `⟪w, x⟫` and `R x` are uncorrelated, hence independent
(`ProbabilityTheory.HasGaussianLaw.indepFun_of_covariance_inner`), and `R x` is the centred
Gaussian `N(0, R S Rᵀ)` (`ProbabilityTheory.multivariateGaussian_map_toEuclideanLin`). So
`N({⟪w, x⟫ ∈ J} ∩ K) = ∫_J g dρ` with `ρ` the law of `⟪w, x⟫` and
`g t = N(0, R S Rᵀ){r | r + t v ∈ K}`. By Anderson's inequality
(`ProbabilityTheory.multivariateGaussian_setOf_add_smul_mem_le`) `g` is nonincreasing in `|t|`,
so it is larger on the symmetric interval `I` than off it, and Chebyshev's association inequality
for a set (`MeasureTheory.measure_mul_lintegral_le_setLIntegral`) gives `ρ(I) ∫ g dρ ≤ ∫_I g dρ`.
Šidák's inequality follows by induction on the coordinates, `K` being an intersection of
symmetric slabs; the random-vector form identifies the law with `multivariateGaussian`
(`ProbabilityTheory.IsGaussian.eq_multivariateGaussian`).

Searched: Mathlib at the pin and open Mathlib PRs ("Sidak", "Gaussian correlation", "Anderson",
"Khatri"): none. The general Gaussian correlation inequality (Royen) is not needed: one of the
two sets is a slab.
-/

@[expose] public section

open MeasureTheory Matrix WithLp
open scoped ENNReal InnerProductSpace

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The Khatri–Šidák inequality.** For a centred Gaussian measure `N(0, S)` on
`EuclideanSpace ℝ ι`, a vector `w`, a measurable symmetric interval `I ⊆ ℝ` (`OrdConnected`,
`-I = I`) and a measurable convex set `K` symmetric under `x ↦ -x`,
`N{x | ⟪w, x⟫ ∈ I} · N(K) ≤ N({x | ⟪w, x⟫ ∈ I} ∩ K)`. -/
theorem multivariateGaussian_mul_le_inter {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (w : EuclideanSpace ℝ ι) {I : Set ℝ} (hI : MeasurableSet I) (hIc : I.OrdConnected)
    (hIs : ∀ t ∈ I, -t ∈ I) {K : Set (EuclideanSpace ℝ ι)} (hK : MeasurableSet K)
    (hKc : Convex ℝ K) (hKs : ∀ x ∈ K, -x ∈ K) :
    multivariateGaussian 0 S {x | ⟪w, x⟫_ℝ ∈ I} * multivariateGaussian 0 S K ≤
      multivariateGaussian 0 S ({x | ⟪w, x⟫_ℝ ∈ I} ∩ K) := by
  have hSt : Sᵀ = S := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.isHermitian
  have hsymm : ∀ u z : ι → ℝ, u ⬝ᵥ S *ᵥ z = z ⬝ᵥ S *ᵥ u := fun u z ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hSt, dotProduct_comm]
  -- the regression vector `V = Var(⟪w, x⟫)⁻¹ S w`
  obtain ⟨W, hW⟩ : ∃ W : ι → ℝ, W = ofLp w := ⟨_, rfl⟩
  obtain ⟨σ2, hσ2⟩ : ∃ σ2 : ℝ, σ2 = W ⬝ᵥ S *ᵥ W := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ι → ℝ, V = σ2⁻¹ • (S *ᵥ W) := ⟨_, rfl⟩
  have hkey : ∀ z, W ⬝ᵥ S *ᵥ z = σ2 * (V ⬝ᵥ z) := fun z ↦ by
    by_cases hσ : σ2 = 0
    · have hSW : S *ᵥ W = 0 := hS.dotProduct_mulVec_zero_iff.mp (by simpa [hσ2] using hσ)
      rw [hσ, zero_mul, hsymm, hSW, dotProduct_zero]
    · rw [hV, smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hσ, one_mul, hsymm,
        dotProduct_comm]
  -- the decomposition `x = R x + ⟪w, x⟫ v` with `R = 1 - V Wᵀ`
  obtain ⟨M, hM⟩ : ∃ M : Matrix ι ι ℝ, M = 1 - vecMulVec V W := ⟨_, rfl⟩
  set v : EuclideanSpace ℝ ι := toLp 2 V with hv
  set T : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ w with hTdef
  set R : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) with hRdef
  have hT : ∀ x, T x = W ⬝ᵥ ofLp x := fun x ↦ by
    rw [hTdef, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm, hW]
  have hdec : ∀ x, R x + T x • v = x := fun x ↦ by
    apply ofLp_injective
    rw [ofLp_add, ofLp_smul, hRdef, LinearMap.coe_toContinuousLinearMap',
      ofLp_toEuclideanLin_apply, hM, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul,
      hT, hv, ofLp_toLp, sub_add_cancel]
  -- `⟪w, x⟫` and `R x` are independent
  have hind : IndepFun T R (multivariateGaussian 0 S) := by
    have hG : HasGaussianLaw (fun x ↦ (T x, R x)) (multivariateGaussian 0 S) :=
      (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian 0 S)).map_fun (T.prod R)
    refine hG.indepFun_of_covariance_inner fun a b ↦ ?_
    have h1 : (fun x ↦ ⟪a, T x⟫_ℝ) = fun x ↦ ⟪a • w, x⟫_ℝ := by
      funext x
      rw [hTdef, innerSL_apply_apply, real_inner_smul_left, real_inner_comm, RCLike.inner_apply,
        conj_trivial]
    have h2 : (fun x ↦ ⟪b, R x⟫_ℝ) = fun x ↦ ⟪Matrix.toEuclideanLin Mᵀ b, x⟫_ℝ := by
      funext x
      exact inner_toEuclideanLin M b x
    rw [h1, h2, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS, ofLp_toEuclideanLin_apply, ofLp_smul, ← hW, hM,
      transpose_sub, transpose_one, transpose_vecMulVec, sub_mulVec, one_mulVec,
      vecMulVec_mulVec, op_smul_eq_smul, mulVec_sub, mulVec_smul, dotProduct_sub,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, hkey, ← hσ2, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    ring
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map T.continuous.aemeasurable
    R.continuous.aemeasurable).mp hind
  -- the law of `R x` is the centred Gaussian `N(0, M S Mᵀ)`
  have hν : (multivariateGaussian 0 S).map R = multivariateGaussian 0 (M * S * Mᵀ) := by
    rw [show (R : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) = Matrix.toEuclideanLin M from rfl,
      multivariateGaussian_map_toEuclideanLin hS M, map_zero]
  have hνS : (M * S * Mᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same M
  set ρ := (multivariateGaussian 0 S).map T with hρ
  set g : ℝ → ℝ≥0∞ := fun t ↦ multivariateGaussian 0 (M * S * Mᵀ) {r | r + t • v ∈ K} with hg
  have hcont : Continuous fun p : ℝ × EuclideanSpace ℝ ι ↦ p.2 + p.1 • v := by fun_prop
  -- measures of sets described through `(⟪w, x⟫, R x)`
  have hrepr : ∀ J : Set ℝ, MeasurableSet J →
      multivariateGaussian 0 S ({x | ⟪w, x⟫_ℝ ∈ J} ∩ K) = ∫⁻ t in J, g t ∂ρ := by
    intro J hJ
    have hD : MeasurableSet {p : ℝ × EuclideanSpace ℝ ι | p.1 ∈ J ∧ p.2 + p.1 • v ∈ K} :=
      (measurable_fst hJ).inter (hcont.measurable hK)
    have hset : {x | ⟪w, x⟫_ℝ ∈ J} ∩ K =
        (fun x ↦ (T x, R x)) ⁻¹' {p | p.1 ∈ J ∧ p.2 + p.1 • v ∈ K} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, hdec]
      rfl
    rw [hset, ← Measure.map_apply (T.continuous.measurable.prodMk R.continuous.measurable) hD,
      hprod, Measure.prod_apply hD, ← lintegral_indicator hJ, hν]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ J
    · simp [ht, hg]
    · simp [ht]
  have hK' : multivariateGaussian 0 S K = ∫⁻ t, g t ∂ρ := by
    rw [← setLIntegral_univ, ← hrepr Set.univ MeasurableSet.univ]
    simp
  have hI' : multivariateGaussian 0 S {x | ⟪w, x⟫_ℝ ∈ I} = ρ I := by
    rw [hρ, Measure.map_apply T.continuous.measurable hI]
    rfl
  rw [hI', hK', hrepr I hI]
  refine measure_mul_lintegral_le_setLIntegral hI fun t ht t' ht' ↦ ?_
  -- `g` is larger inside the symmetric interval than outside it
  have habs : |t| ≤ |t'| := by
    by_contra hlt
    push Not at hlt
    have hmem : ∀ u ∈ I, |u| ∈ I ∧ -|u| ∈ I := fun u hu ↦ by
      rcases abs_choice u with h | h <;> rw [h]
      · exact ⟨hu, hIs u hu⟩
      · exact ⟨hIs u hu, by rw [neg_neg]; exact hu⟩
    exact ht' (hIc.out (hmem t ht).2 (hmem t ht).1 (abs_le.mp hlt.le))
  exact multivariateGaussian_setOf_add_smul_mem_le hνS hK hKc hKs v habs

/-- **Šidák's inequality.** For a centred Gaussian measure `N(0, S)` on `EuclideanSpace ℝ ι` and
measurable symmetric intervals `I i ⊆ ℝ`,
`∏ i, N{x | x i ∈ I i} ≤ N{x | ∀ i, x i ∈ I i}`: the coordinates of a centred Gaussian vector are
positively dependent on symmetric intervals. -/
theorem prod_le_multivariateGaussian_setOf_forall_mem {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {I : ι → Set ℝ} (hI : ∀ i, MeasurableSet (I i)) (hIc : ∀ i, (I i).OrdConnected)
    (hIs : ∀ i, ∀ t ∈ I i, -t ∈ I i) :
    ∏ i, multivariateGaussian 0 S {x | x i ∈ I i} ≤
      multivariateGaussian 0 S {x | ∀ i, x i ∈ I i} := by
  have hcoord : ∀ (i : ι) (x : EuclideanSpace ℝ ι),
      ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = x i := fun i x ↦ by
    simp [EuclideanSpace.inner_single_left]
  have hmeas : ∀ s : Finset ι,
      MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i ∈ s, x i ∈ I i} := fun s ↦ by
    have : {x : EuclideanSpace ℝ ι | ∀ i ∈ s, x i ∈ I i} =
        ⋂ i ∈ s, (fun x : EuclideanSpace ℝ ι ↦ x i) ⁻¹' I i := by
      ext x; simp
    rw [this]
    exact Finset.measurableSet_biInter s fun i _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable (hI i)
  suffices h : ∀ s : Finset ι, ∏ i ∈ s, multivariateGaussian 0 S {x | x i ∈ I i} ≤
      multivariateGaussian 0 S {x | ∀ i ∈ s, x i ∈ I i} by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    have hKc : Convex ℝ {x : EuclideanSpace ℝ ι | ∀ i ∈ s, x i ∈ I i} := by
      intro x hx y hy a b ha hb hab i hi
      have hconv : Convex ℝ (I i) := (hIc i).convex
      simpa using hconv (hx i hi) (hy i hi) ha hb hab
    have hKs : ∀ x ∈ {x : EuclideanSpace ℝ ι | ∀ i ∈ s, x i ∈ I i},
        -x ∈ {x : EuclideanSpace ℝ ι | ∀ i ∈ s, x i ∈ I i} :=
      fun x hx i hi ↦ by simpa using hIs i _ (hx i hi)
    have hKS := multivariateGaussian_mul_le_inter hS (EuclideanSpace.single j 1) (hI j) (hIc j)
      (hIs j) (hmeas s) hKc hKs
    simp only [hcoord] at hKS
    calc multivariateGaussian 0 S {x | x j ∈ I j} *
          ∏ i ∈ s, multivariateGaussian 0 S {x | x i ∈ I i}
        ≤ multivariateGaussian 0 S {x | x j ∈ I j} *
            multivariateGaussian 0 S {x | ∀ i ∈ s, x i ∈ I i} := by gcongr
      _ ≤ _ := hKS
      _ = _ := by
        congr 1
        ext x
        simp

/-- **Šidák's inequality for symmetric slabs**:
`∏ i, N{x | |x i| ≤ c i} ≤ N{x | ∀ i, |x i| ≤ c i}` for a centred Gaussian measure `N(0, S)`. -/
theorem prod_le_multivariateGaussian_setOf_forall_abs_le {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (c : ι → ℝ) :
    ∏ i, multivariateGaussian 0 S {x | |x i| ≤ c i} ≤
      multivariateGaussian 0 S {x | ∀ i, |x i| ≤ c i} := by
  have h := prod_le_multivariateGaussian_setOf_forall_mem hS (I := fun i ↦ Set.Icc (-c i) (c i))
    (fun _ ↦ measurableSet_Icc) (fun _ ↦ Set.ordConnected_Icc)
    (fun i t ht ↦ ⟨neg_le_neg ht.2, by simpa using neg_le_neg ht.1⟩)
  simpa [abs_le] using h

/-- **Šidák's inequality for open symmetric slabs**:
`∏ i, N{x | |x i| < c i} ≤ N{x | ∀ i, |x i| < c i}` for a centred Gaussian measure `N(0, S)`. -/
theorem prod_le_multivariateGaussian_setOf_forall_abs_lt {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (c : ι → ℝ) :
    ∏ i, multivariateGaussian 0 S {x | |x i| < c i} ≤
      multivariateGaussian 0 S {x | ∀ i, |x i| < c i} := by
  have h := prod_le_multivariateGaussian_setOf_forall_mem hS (I := fun i ↦ Set.Ioo (-c i) (c i))
    (fun _ ↦ measurableSet_Ioo) (fun _ ↦ Set.ordConnected_Ioo)
    (fun i t ht ↦ ⟨neg_lt_neg ht.2, by simpa using neg_lt_neg ht.1⟩)
  simpa [abs_lt] using h

omit [DecidableEq ι] in
/-- **Šidák's inequality for centred Gaussian vectors.** If `X : Ω → ι → ℝ` has a Gaussian law
under `P` with centred coordinates, then for measurable symmetric intervals `I i ⊆ ℝ`,
`∏ i, P{X i ∈ I i} ≤ P{∀ i, X i ∈ I i}`. -/
theorem HasGaussianLaw.prod_le_measure_forall_mem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ι → ℝ} (hX : HasGaussianLaw X P)
    (hX0 : ∀ i, ∫ ω, X ω i ∂P = 0) {I : ι → Set ℝ} (hI : ∀ i, MeasurableSet (I i))
    (hIc : ∀ i, (I i).OrdConnected) (hIs : ∀ i, ∀ t ∈ I i, -t ∈ I i) :
    ∏ i, P {ω | X ω i ∈ I i} ≤ P {ω | ∀ i, X ω i ∈ I i} := by
  classical
  set L : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  have hY : HasGaussianLaw (fun ω ↦ L (X ω)) P := hX.map_equiv_fun L
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  set ν := P.map fun ω ↦ L (X ω)
  have : IsGaussian ν := hY.isGaussian_map
  have hYm : AEMeasurable (fun ω ↦ L (X ω)) P := hY.aemeasurable
  have hmean : ∫ x, x ∂ν = 0 := by
    apply ofLp_injective
    ext i
    rw [ofLp_zero, Pi.zero_apply]
    have h : ∫ x, x i ∂ν = (∫ x, x ∂ν) i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (IsGaussian.integrable_id (μ := ν))
    change (∫ x, x ∂ν) i = 0
    rw [← h, integral_map hYm (by fun_prop)]
    exact hX0 i
  have hν := IsGaussian.eq_multivariateGaussian ν
  rw [hmean] at hν
  have hcoord : ∀ i, MemLp (fun x : EuclideanSpace ℝ ι ↦ x i) 2 ν := fun i ↦
    IsGaussian.memLp_dual ν (EuclideanSpace.proj i) 2 (by simp)
  have hset : ∀ D : Set (EuclideanSpace ℝ ι), MeasurableSet D →
      P ((fun ω ↦ L (X ω)) ⁻¹' D) = ν D := fun D hD ↦
    (Measure.map_apply_of_aemeasurable hYm hD).symm
  have hcm : ∀ i, MeasurableSet {x : EuclideanSpace ℝ ι | x i ∈ I i} := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable (hI i)
  have hall : MeasurableSet {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ I i} := by
    have : {x : EuclideanSpace ℝ ι | ∀ i, x i ∈ I i} = ⋂ i, {x | x i ∈ I i} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter hcm
  have hC : (Matrix.of fun i j ↦
      cov[fun x : EuclideanSpace ℝ ι ↦ x i, fun x ↦ x j; ν]).PosSemidef :=
    Matrix.posSemidef_covariance hcoord
  have h := prod_le_multivariateGaussian_setOf_forall_mem hC hI hIc hIs
  rw [← hν, ← hset _ hall] at h
  simp only [← hset _ (hcm _)] at h
  exact h

section Functionals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **A functional of norm at most `c` stays in `[-c r, c r]` with probability at least
`N(0, 1)[-r, r]`** under the standard Gaussian: its law is `N(0, ‖ℓ‖²)`, the image of `N(0, 1)`
under `z ↦ ‖ℓ‖ z`. -/
theorem gaussianReal_real_abs_le_le_stdGaussian (ℓ : StrongDual ℝ E) {c : ℝ} (hℓ : ‖ℓ‖ ≤ c)
    (r : ℝ) :
    (gaussianReal 0 1).real {z | |z| ≤ r} ≤ (stdGaussian E).real {x | |ℓ x| ≤ c * r} := by
  have hmap : (stdGaussian E).map ℓ = (gaussianReal 0 1).map (‖ℓ‖ * ·) := by
    rw [gaussianReal_map_const_mul, IsGaussian.map_eq_gaussianReal,
      integral_strongDual_stdGaussian, variance_dual_stdGaussian, mul_zero, mul_one]
    congr
    exact Real.toNNReal_of_nonneg (by positivity)
  have hset : {x : E | |ℓ x| ≤ c * r} = ℓ ⁻¹' {y : ℝ | |y| ≤ c * r} := rfl
  have hm : MeasurableSet {y : ℝ | |y| ≤ c * r} :=
    measurableSet_le continuous_abs.measurable measurable_const
  rw [hset, ← map_measureReal_apply ℓ.continuous.measurable hm, hmap,
    map_measureReal_apply (continuous_const_mul _).measurable hm]
  refine measureReal_mono (fun z hz ↦ ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hz ⊢
  rw [abs_mul, abs_norm]
  calc ‖ℓ‖ * |z| ≤ c * |z| := mul_le_mul_of_nonneg_right hℓ (abs_nonneg z)
    _ ≤ c * r := mul_le_mul_of_nonneg_left hz ((norm_nonneg ℓ).trans hℓ)

omit [DecidableEq ι] in
/-- **Šidák's inequality for functionals of the standard Gaussian**: for finitely many linear
functionals of norm at most `c` and every `r`,
`N(0, 1)[-r, r] ^ #ι ≤ stdGaussian {x | ∀ i, |ℓ i x| ≤ c r}`. -/
theorem pow_le_stdGaussian_real_setOf_forall_abs_le (ℓ : ι → StrongDual ℝ E) {c : ℝ}
    (hℓ : ∀ i, ‖ℓ i‖ ≤ c) (r : ℝ) :
    (gaussianReal 0 1).real {z | |z| ≤ r} ^ Fintype.card ι ≤
      (stdGaussian E).real {x | ∀ i, |ℓ i x| ≤ c * r} := by
  classical
  have hX : HasGaussianLaw (fun x ↦ fun i ↦ ℓ i x) (stdGaussian E) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdGaussian E)).map_fun (ContinuousLinearMap.pi ℓ)
  have h := hX.prod_le_measure_forall_mem (fun i ↦ integral_strongDual_stdGaussian (ℓ i))
    (I := fun _ ↦ Set.Icc (-(c * r)) (c * r)) (fun _ ↦ measurableSet_Icc)
    (fun _ ↦ Set.ordConnected_Icc) (fun _ t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  simp only [Set.mem_Icc, ← abs_le] at h
  calc (gaussianReal 0 1).real {z | |z| ≤ r} ^ Fintype.card ι
      = ∏ _i : ι, (gaussianReal 0 1).real {z | |z| ≤ r} := by
        rw [Finset.prod_const, Finset.card_univ]
    _ ≤ ∏ i, (stdGaussian E).real {x | |ℓ i x| ≤ c * r} :=
        Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun i _ ↦
          gaussianReal_real_abs_le_le_stdGaussian (ℓ i) (hℓ i) r
    _ = (∏ i, (stdGaussian E) {x | |ℓ i x| ≤ c * r}).toReal := by
        rw [ENNReal.toReal_prod]
        rfl
    _ ≤ ((stdGaussian E) {x | ∀ i, |ℓ i x| ≤ c * r}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) h
    _ = (stdGaussian E).real {x | ∀ i, |ℓ i x| ≤ c * r} := rfl

end Functionals

/-- **A symmetric interval of positive length has positive standard Gaussian measure**. -/
theorem gaussianReal_real_abs_le_pos {r : ℝ} (hr : 0 < r) :
    0 < (gaussianReal 0 1).real {z | |z| ≤ r} := by
  have hS : {z : ℝ | |z| ≤ r} = Set.Icc (-r) r := by
    ext z
    simp [abs_le]
  rw [hS, measureReal_def]
  refine ENNReal.toReal_pos (fun h ↦ ?_) (measure_ne_top _ _)
  have h0 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h0
  linarith

end ProbabilityTheory

/-- info: 'ProbabilityTheory.gaussianReal_real_abs_le_le_stdGaussian'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.gaussianReal_real_abs_le_le_stdGaussian

/-- info: 'ProbabilityTheory.pow_le_stdGaussian_real_setOf_forall_abs_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.pow_le_stdGaussian_real_setOf_forall_abs_le

/-- info: 'ProbabilityTheory.gaussianReal_real_abs_le_pos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.gaussianReal_real_abs_le_pos
