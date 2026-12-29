/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.HolomorphicActivity
public import GibbsMeasure.Mathlib.Analysis.Complex.ContinuousMapHolomorphic
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.AnalyticSeveral

/-!
# Holomorphy of the connected logarithm `E_k^#` in the connection pair

The generic holomorphy layer of the clause "holomorphic on `R̃_{k+1} × 𝔛_{k+1}`" of
`E_k^*(m, 𝓔) ∈ K_{k+1}^{x,ℂ}` ([NL1, prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12528,
with the requirement of `K_{k+1}^{x,ℂ}` at l.8612–8613; the source's argument l.12579, with
prop:rgnl-finite-locality l.11589–11590: the coefficients of `F(Y)` "are continuous in these
arguments and analytic in the connection variables"). The file imports only modules upstream of
`CouplingLipschitz`, so that the norm and Lipschitz chain there can use it; the scaled correction
`E_k^*` itself is in `ChamberScaledCorrectionHolomorphy`.

The connected logarithm `E^#(X; ζ)` is a local cluster sum, in the Banach algebra of continuous
functions of the photon box coordinates `z`, of the fluctuation integrals of the Mayer activities of
`exp V(ζ) - 1`, with local terms `V(ζ, Y) = F(·, Y; ζ)`. It is holomorphic in the connection pair
`ζ` on an open set `U` on which the local terms obey the bound of Proposition 6.1 and `F(z, Y; ·)`
is holomorphic for every box point `z`:

* `ExteriorAlgebra.WeightedEven.differentiableOn_liftContinuous`: the continuous even lift
  `ζ ↦ (z ↦ F(z; ζ)) ∈ C(Box, 𝔸)` is holomorphic when `F(z; ·)` is, for every `z`, `F` is
  locally bounded and the lift has the values of `F` (holomorphy into `C(X, F)`,
  `differentiableOn_of_locallyBounded_of_differentiableOn_apply`).
* `AbelianGauge.differentiableOn_fluctuationLogarithm`,
  `AbelianGauge.differentiableOn_repr_fluctuationActivity`: `E^#(X)` is holomorphic on `U`, the
  majorant being the `V`-independent bound of
  `SimpleGraph.norm_map_mayerActivity_le_and_summable_localClusterTermAbs_torusFree`
  (`SimpleGraph.differentiableOn_localClusterSum_of_summable_of_finiteDimensional`).
* `Localization.differentiableOn_repr_localize`,
  `ExteriorAlgebra.differentiableOn_repr_linearMap_apply`,
  `AbelianGauge.differentiableOn_repr_finiteActivity`: the localized activity `F(Y)` is holomorphic
  in a parameter when its first families (at the parameters with coordinates `0` or `1`), its
  substitutions, its shifts and its local terms are.
* `Extraction.IsAnalyticOn.isAnalyticOn_interior_extendFamily_restrictFamily`,
  `Extraction.IsAnalyticOn.continuous_repr_restrictFamily`: a family analytic on an open domain
  satisfies the analyticity and continuity conditions of `holomorphicActivitySpace`.
* `Extraction.IsAnalyticOn.comp_add_fst`, `Extraction.IsAnalyticOn.comp_sub_fst`: analyticity
  travels along a translation of the first connection (the analogues of
  `IsGaugeCovariant.comp_add_fst`, `comp_sub_fst`); `Extraction.IsAnalyticOn.comp_prodMk_zero`:
  the restriction to `𝒞 = 0`.
* `Extraction.activityNorm_comp_le_of_mapsTo`: reading a family through a map `f` with
  `f(dom) ⊆ dom₀` does not increase the activity norm (for the family `R(𝒜' - A_χ, 𝒞')` read at
  the fermion boundary character).

At the chamber objects (reduction to the premises `hFb`, `hFv`, `hFd`; Divergences NLM1-8.1-M′):

* `AbelianGauge.isAnalyticOn_chamberFluctuationLogarithm`: `E_k^#` is holomorphic on an open set
  `U` of level-`k` pairs on which the local terms `F(z, Y; ζ)` obey the bound eq:rgnl-F-bound
  (`hFb`, the premise of the norm clause), lift to themselves (`hFv`) and are holomorphic in the
  pair for every box point (`hFd`).

The premise `hFd` on `R̃_k^- × 𝔛_k` is reduced to the FBM1 bounds in
`ChamberFiniteActivityDomain` (`differentiableOn_repr_chamberFiniteActivity_splitGaugeDomain`);
`hFb` is `weightedCoeffNorm_chamberFiniteActivity_weakenedBasisFluctuation_le`
(`PhotonDomainPreservation`) and `hFv` is
`val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation` (`CouplingLipschitz`); the
three premises at the chain constants are owed (Divergences NLM1-8.1-M′).

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
* [RN1] *Relevant extraction and contraction of local interactions*, now §RG of `QED3.tex`.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology ExteriorAlgebra

namespace ExteriorAlgebra.WeightedEven

variable {I M X : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  {b : Module.Basis I ℂ M} {w : I → ℝ} [Fact (∀ i, 0 < w i)] [TopologicalSpace X]
  [CompactSpace X] {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]

/-- **The continuous even lift is holomorphic in a parameter**: if `F(ζ, x)` is locally bounded in
the coefficient norm near every point of an open set `U`, its lift has the values `F ζ x` at every
`ζ ∈ U` (`hv`; by `val_liftContinuous` when `F ζ` has continuous coefficients and even values),
and `F(·, x)` is holomorphic on `U` for every `x` (coefficientwise), then
`ζ ↦ liftContinuous (F ζ) ∈ C(X, WeightedEven b w)` is holomorphic on `U`
(`differentiableOn_of_locallyBounded_of_differentiableOn_apply`; the sup norm of the lift is at
most the coefficient bound, `norm_liftContinuous_le`). -/
theorem differentiableOn_liftContinuous {F : D → X → ExteriorAlgebra ℂ M} {U : Set D}
    (hU : IsOpen U) (hb : ∀ ζ ∈ U, ∃ C, ∀ᶠ ζ' in 𝓝 ζ, ∀ x, weightedCoeffNorm b w (F ζ' x) ≤ C)
    (hv : ∀ ζ ∈ U, ∀ x, val b w (liftContinuous b w (F ζ) x) = F ζ x)
    (hd : ∀ x S, DifferentiableOn ℂ (fun ζ ↦ b.ExteriorAlgebra.repr (F ζ x) S) U) :
    DifferentiableOn ℂ (fun ζ ↦ liftContinuous b w (F ζ)) U := by
  refine differentiableOn_of_locallyBounded_of_differentiableOn_apply hU (fun ζ hζ ↦ ?_)
    fun x ↦ ?_
  · obtain ⟨C, hC⟩ := hb ζ hζ
    exact ⟨max C 0, hC.mono fun ζ' h ↦ norm_liftContinuous_le (le_max_right C 0)
      fun x ↦ (h x).trans (le_max_left C 0)⟩
  · refine differentiableOn_of_repr b w fun S ↦ (hd x S).congr fun ζ hζ ↦ ?_
    rw [hv ζ hζ x]

end ExteriorAlgebra.WeightedEven

namespace ExteriorAlgebra

variable {M N I J : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [Finite I] [LinearOrder I] [LinearOrder J] {D : Type*} [NormedAddCommGroup D]
  [NormedSpace ℂ D]

/-- **A linear map depending holomorphically on a parameter preserves holomorphic
coefficients**: if the coefficients of `φ ζ (e_T)` are holomorphic in `ζ` on `U` for every basis
monomial `e_T`, and those of `g ζ` are, so are those of `φ ζ (g ζ)` (each is
`∑_T g_T(ζ) φ(ζ)(e_T)_S`). The parameter version of `continuous_repr_linearMap_apply`. -/
theorem differentiableOn_repr_linearMap_apply (b : Module.Basis I ℂ M) (bN : Module.Basis J ℂ N)
    {φ : D → ExteriorAlgebra ℂ M →ₗ[ℂ] ExteriorAlgebra ℂ N} {U : Set D}
    (hφ : ∀ T S, DifferentiableOn ℂ
      (fun ζ ↦ bN.ExteriorAlgebra.repr (φ ζ (b.ExteriorAlgebra T)) S) U)
    {g : D → ExteriorAlgebra ℂ M}
    (hg : ∀ T, DifferentiableOn ℂ (fun ζ ↦ b.ExteriorAlgebra.repr (g ζ) T) U) (S : Finset J) :
    DifferentiableOn ℂ (fun ζ ↦ bN.ExteriorAlgebra.repr (φ ζ (g ζ)) S) U := by
  have := Fintype.ofFinite I
  have h : ∀ ζ, bN.ExteriorAlgebra.repr (φ ζ (g ζ)) S = ∑ T,
      b.ExteriorAlgebra.repr (g ζ) T * bN.ExteriorAlgebra.repr (φ ζ (b.ExteriorAlgebra T)) S :=
    fun ζ ↦ by
      conv_lhs => rw [← b.ExteriorAlgebra.sum_repr (g ζ)]
      rw [map_sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [h]
  exact DifferentiableOn.fun_sum fun T _ ↦ (hg T).mul (hφ T S)

end ExteriorAlgebra

namespace Localization

variable {B ι M I : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [AddCommGroup M]
  [Module ℂ M] [LinearOrder I] {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- **The localization preserves holomorphic coefficients**: if the coefficients of `G ζ X' y`
are holomorphic in `ζ` on `U` at the parameters `y` with coordinates `0` or `1` (the only
parameters at which `Loc` reads the families), so are those of `Loc (G ζ) (Y)`. The parameter
version of `continuous_repr_localize`. -/
theorem differentiableOn_repr_localize (b : Module.Basis I ℂ M) (𝒳 : Finset (Finset B))
    (P₀ : Finset B → Finset ι) (Y' : Finset B → Finset ι → Finset B)
    {G : D → Finset B → (ι → ℂ) → ExteriorAlgebra ℂ M} {U : Set D}
    (hG : ∀ X' ∈ 𝒳, ∀ y : ι → ℂ, (∀ c, y c = 0 ∨ y c = 1) → ∀ S,
      DifferentiableOn ℂ (fun ζ ↦ b.ExteriorAlgebra.repr (G ζ X' y) S) U) (Y : Finset B)
    (S : Finset I) :
    DifferentiableOn ℂ (fun ζ ↦ b.ExteriorAlgebra.repr (localize 𝒳 P₀ Y' (G ζ) Y) S) U := by
  have h : ∀ ζ, b.ExteriorAlgebra.repr (localize 𝒳 P₀ Y' (G ζ) Y) S =
      localize 𝒳 P₀ Y' (fun X' y ↦ b.ExteriorAlgebra.repr (G ζ X' y) S) Y := fun ζ ↦
    map_localize ((Finsupp.lapply S).comp b.ExteriorAlgebra.repr.toLinearMap) 𝒳 P₀ Y' (G ζ) Y
  simp only [h]
  simp only [localize, interpolate, mixedFwdDiff]
  refine DifferentiableOn.fun_sum fun X' hX' ↦ DifferentiableOn.fun_sum fun P hP ↦
    DifferentiableOn.fun_sum fun t ht ↦
      (hG X' hX' _ (fun c ↦ ?_) S).const_smul ((-1 : ℤ) ^ #(P \ t))
  have hPt : t ⊆ univ \ P₀ X' := (mem_powerset.1 ht).trans (mem_powerset.1 (mem_filter.1 hP).1)
  by_cases hc : c ∈ P₀ X'
  · have hct : c ∉ t := fun h ↦ (mem_sdiff.1 (hPt h)).2 hc
    right
    simp [vertex, hc, Finset.sum_apply, Pi.single_apply, hct]
  · by_cases hct : c ∈ t
    · right
      simp [vertex, hc, Finset.sum_apply, Pi.single_apply, hct]
    · left
      simp [vertex, hc, Finset.sum_apply, Pi.single_apply, hct]

end Localization

namespace AbelianGauge

section FiniteActivityHolomorphy

variable {B ι ι₂ T M I : Type*} [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype ι₂]
  [DecidableEq ι₂] [Fintype T] [AddCommGroup M] [Module ℂ M] [Finite I] [LinearOrder I]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- **The localized fluctuation activity is holomorphic in a parameter when its pieces are**
(the analyticity in the connection variables of [NL1, prop:rgnl-finite-locality], QED3.tex
31a47c5 l.11589–11590, reduced to the pieces): if the coefficients of the first families
`G ζ i X' y` (at the parameters with coordinates `0` or `1`, `X' ∈ 𝒳`), of the substitutions
`sub ζ Y'' (e_T)`, of the shifts `shift ζ y (e_T)` (at the parameters with coordinates `0` or
`1`) and of the local terms `I ζ X'` (`X' ∈ 𝒴`) are holomorphic in `ζ` on `U`, so are those of
`F(Y) = Loc (shift (E_{≤3}) + shift (I) - I) (Y)`. -/
theorem differentiableOn_repr_finiteActivity (b : Module.Basis I ℂ M) (𝒳 : Finset (Finset B))
    (P₀ : Finset B → Finset ι) (Y' : Finset B → Finset ι → Finset B)
    {sub : D → Finset B → ExteriorAlgebra ℂ M →ₗ[ℂ] ExteriorAlgebra ℂ M} {U : Set D}
    (hsub : ∀ Y'' T' S, DifferentiableOn ℂ
      (fun ζ ↦ b.ExteriorAlgebra.repr (sub ζ Y'' (b.ExteriorAlgebra T')) S) U)
    {G : D → T → Finset B → (ι → ℂ) → ExteriorAlgebra ℂ M}
    (hG : ∀ i, ∀ X' ∈ 𝒳, ∀ y : ι → ℂ, (∀ c, y c = 0 ∨ y c = 1) → ∀ S,
      DifferentiableOn ℂ (fun ζ ↦ b.ExteriorAlgebra.repr (G ζ i X' y) S) U)
    (𝒴 : Finset (Finset B)) (P₀₂ : Finset B → Finset ι₂) (Y'₂ : Finset B → Finset ι₂ → Finset B)
    {shift : D → (ι₂ → ℂ) → ExteriorAlgebra ℂ M →ₗ[ℂ] ExteriorAlgebra ℂ M}
    (hshift : ∀ y : ι₂ → ℂ, (∀ c, y c = 0 ∨ y c = 1) → ∀ T' S, DifferentiableOn ℂ
      (fun ζ ↦ b.ExteriorAlgebra.repr (shift ζ y (b.ExteriorAlgebra T')) S) U)
    {Iℓ : D → Finset B → ExteriorAlgebra ℂ M}
    (hI : ∀ X' ∈ 𝒴, ∀ S, DifferentiableOn ℂ (fun ζ ↦ b.ExteriorAlgebra.repr (Iℓ ζ X') S) U)
    (Y : Finset B) (S : Finset I) :
    DifferentiableOn ℂ (fun ζ ↦ b.ExteriorAlgebra.repr
      (finiteActivity 𝒳 P₀ Y' (sub ζ) (G ζ) 𝒴 P₀₂ Y'₂ (shift ζ) (Iℓ ζ) Y) S) U := by
  have := Fintype.ofFinite I
  have hE₃ : ∀ X' S, DifferentiableOn ℂ (fun ζ ↦
      b.ExteriorAlgebra.repr (firstActivity 𝒳 P₀ Y' (sub ζ) (G ζ) X') S) U := fun X' S ↦ by
    simp only [firstActivity, map_sum, Finsupp.finsetSum_apply]
    exact DifferentiableOn.fun_sum fun i _ ↦
      ExteriorAlgebra.differentiableOn_repr_linearMap_apply b b (φ := fun ζ ↦ sub ζ X')
        (hsub X') (fun S ↦ Localization.differentiableOn_repr_localize b 𝒳 P₀ Y'
          (G := fun ζ ↦ G ζ i) (hG i) X' S) S
  unfold finiteActivity
  refine Localization.differentiableOn_repr_localize
    (G := fun ζ ↦ secondFamily (shift ζ) (firstActivity 𝒳 P₀ Y' (sub ζ) (G ζ)) (Iℓ ζ)) b 𝒴 P₀₂
    Y'₂ (fun X' hX' y hy S ↦ ?_) Y S
  simp only [secondFamily, map_add, map_sub, Finsupp.add_apply, Finsupp.sub_apply]
  exact (ExteriorAlgebra.differentiableOn_repr_linearMap_apply b b (φ := fun ζ ↦ shift ζ y)
    (hshift y hy) (hE₃ X') S).add ((ExteriorAlgebra.differentiableOn_repr_linearMap_apply b b
      (φ := fun ζ ↦ shift ζ y) (hshift y hy) (hI X' hX') S).sub (hI X' hX' S))

end FiniteActivityHolomorphy

section LogarithmHolomorphy

open MeasureTheory SimpleGraph ExteriorAlgebra.WeightedEven EuclideanSpace Polymer

variable {κ N J L T : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]
  [Fintype J] [LinearOrder J] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
  {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)] [Fintype L]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [NeZero n] [Fintype T]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]

/-- **The connected logarithm is holomorphic in a parameter of its local terms** (several complex
parameters): if the local terms `V ζ t ∈ C(∏ Ω, 𝔸)` are holomorphic in `ζ` on an open set `U` of
a finite-dimensional space and obey there the bound
`‖V ζ t‖ ≤ H_cl e^{-(κ' - 2κ₀ - 2) d(sup t)}` of
`fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm`, with the same constants, then
`ζ ↦ E^#(X)` at the local terms `V ζ` is holomorphic on `U`. The fluctuation integrals of the
Mayer activities are holomorphic (`exp` is, and `ℐ` is continuous linear, `‖ℐ G‖ ≤ ‖G‖`), and the
majorant is the `V`-independent bound of
`SimpleGraph.norm_map_mayerActivity_le_and_summable_localClusterTermAbs_torusFree`. -/
theorem differentiableOn_fluctuationLogarithm (hwW : 0 ≤ wW)
    (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2) {sup : T → Finset (Fin 3 → ZMod n)}
    (hsupc : ∀ t, ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (sup t : Set (Fin 3 → ZMod n))).Connected) (hsupi : Function.Injective sup)
    {V : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex
      toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))}
    {U : Set D} (hU : IsOpen U) (hVd : ∀ t, DifferentiableOn ℂ (fun ζ ↦ V ζ t) U)
    {κ' κ₀ K₀ c_X H_cl : ℝ} (hcX : c_X = 54) (hκ₀ : κ₀ = 54 * Real.log 72)
    (hK₀ : K₀ = Real.exp κ₀ / 36) (hH : 0 ≤ H_cl)
    (hVb : ∀ ζ ∈ U, ∀ t, ‖V ζ t‖ ≤
      H_cl * Real.exp (-(κ' - 2 * κ₀ - 2) * (torusFreeTreeLength n (sup t)).toReal))
    (ha₃ : 0 ≤ κ' - 5 * κ₀ - 4) (hsmall₁ : H_cl ≤ 1)
    (hsmall₂ : 4 * H_cl * K₀ * c_X * Real.exp (3 * (κ' - 3 * κ₀ - 2)) ≤ 1)
    (hsmall₃ : 28 * (7 * c_X * K₀ * Real.exp (3 * (κ' - 3 * κ₀ - 2)) * H_cl) * Real.exp κ₀ *
      K₀ * Real.exp (3 * (κ' - 5 * κ₀ - 3)) ≤ 1 / 2) {Λ : Finset (Finset (Fin 3 → ZMod n))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (Y : Set (Fin 3 → ZMod n))).Connected) (X : Finset (Fin 3 → ZMod n)) :
    DifferentiableOn ℂ (fun ζ ↦ fluctuationLogarithm b₂ w wW ν μ sup (V ζ) Λ X) U := by
  have : ∀ l, Nonempty (Ω l) := fun l ↦ nonempty_of_isProbabilityMeasure (μ l)
  obtain ⟨hmaj, hsum⟩ := norm_map_mayerActivity_le_and_summable_localClusterTermAbs_torusFree
    (fieldGaussianIntegral b₂ w wW ν μ).toAddMonoidHom
    (norm_fieldGaussianIntegral_le b₂ w wW ν μ hwW hν) hsupc hsupi hcX hκ₀ hK₀ hH ha₃ hsmall₁
    hsmall₂ hsmall₃ hΛ
  have hexp : ∀ t, DifferentiableOn ℂ (fun ζ ↦ NormedSpace.exp (V ζ t)) U := fun t ζ hζ ↦
    (hasFDerivAt_exp (𝕂 := ℂ)).differentiableAt.comp_differentiableWithinAt ζ (hVd t ζ hζ)
  have hℐ : Continuous (fieldGaussianIntegral b₂ w wW ν μ) :=
    AddMonoidHomClass.continuous_of_bound _ 1 fun G ↦
      (norm_fieldGaussianIntegral_le b₂ w wW ν μ hwW hν G).trans_eq (one_mul _).symm
  have hact : ∀ Y : Finset (Fin 3 → ZMod n), DifferentiableOn ℂ (fun ζ ↦
      fieldGaussianIntegral b₂ w wW ν μ (mayerActivity (cubeWallGraph (Fin 3) (ZMod n)) sup
        (fun t ↦ NormedSpace.exp (V ζ t) - 1) Y)) U := fun Y ↦ by
    have hm : DifferentiableOn ℂ (fun ζ ↦ mayerActivity (cubeWallGraph (Fin 3) (ZMod n)) sup
        (fun t ↦ NormedSpace.exp (V ζ t) - 1) Y) U := by
      classical
      unfold SimpleGraph.mayerActivity
      refine DifferentiableOn.fun_sum fun C _ ζ hζ ↦ ?_
      exact (HasFDerivWithinAt.finsetProd (u := C)
        (g := fun t ζ ↦ NormedSpace.exp (V ζ t) - 1) fun i _ ↦
          (((hexp i).sub_const 1) ζ hζ).hasFDerivWithinAt).differentiableWithinAt
    exact (⟨fieldGaussianIntegral b₂ w wW ν μ, hℐ⟩ :
      _ →L[ℂ] WeightedEven b₂ w).differentiable.comp_differentiableOn hm
  exact differentiableOn_localClusterSum_of_summable_of_finiteDimensional id hU
    (fun Y _ ↦ hact Y) (fun Y hY ζ hζ ↦ hmaj _ (hVb ζ hζ) Y hY) X (hsum X)

/-- **The coefficients of the connected-logarithm activity are holomorphic in the parameter**:
`ζ ↦ E^#(X; ζ)_S` at the local terms `V ζ`, under the hypotheses of
`differentiableOn_fluctuationLogarithm` (the coefficient functional of the finite-dimensional
algebra `WeightedEven b₂ w` is continuous linear). -/
theorem differentiableOn_repr_fluctuationActivity (hwW : 0 ≤ wW)
    (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2) {sup : T → Finset (Fin 3 → ZMod n)}
    (hsupc : ∀ t, ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (sup t : Set (Fin 3 → ZMod n))).Connected) (hsupi : Function.Injective sup)
    {V : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod b₂).reindex
      toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))}
    {U : Set D} (hU : IsOpen U) (hVd : ∀ t, DifferentiableOn ℂ (fun ζ ↦ V ζ t) U)
    {κ' κ₀ K₀ c_X H_cl : ℝ} (hcX : c_X = 54) (hκ₀ : κ₀ = 54 * Real.log 72)
    (hK₀ : K₀ = Real.exp κ₀ / 36) (hH : 0 ≤ H_cl)
    (hVb : ∀ ζ ∈ U, ∀ t, ‖V ζ t‖ ≤
      H_cl * Real.exp (-(κ' - 2 * κ₀ - 2) * (torusFreeTreeLength n (sup t)).toReal))
    (ha₃ : 0 ≤ κ' - 5 * κ₀ - 4) (hsmall₁ : H_cl ≤ 1)
    (hsmall₂ : 4 * H_cl * K₀ * c_X * Real.exp (3 * (κ' - 3 * κ₀ - 2)) ≤ 1)
    (hsmall₃ : 28 * (7 * c_X * K₀ * Real.exp (3 * (κ' - 3 * κ₀ - 2)) * H_cl) * Real.exp κ₀ *
      K₀ * Real.exp (3 * (κ' - 5 * κ₀ - 3)) ≤ 1 / 2) {Λ : Finset (Finset (Fin 3 → ZMod n))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (Y : Set (Fin 3 → ZMod n))).Connected) (X : Finset (Fin 3 → ZMod n)) (S : Finset J) :
    DifferentiableOn ℂ (fun ζ ↦ b₂.ExteriorAlgebra.repr
      (fluctuationActivity b₂ w wW ν μ sup V Λ X ζ) S) U := by
  have h := differentiableOn_fluctuationLogarithm b₂ w wW ν μ hwW hν hsupc hsupi hU hVd hcX hκ₀
    hK₀ hH hVb ha₃ hsmall₁ hsmall₂ hsmall₃ hΛ X
  let Φ : WeightedEven b₂ w →L[ℂ] ℂ := LinearMap.toContinuousLinearMap ((Finsupp.lapply S).comp
    (b₂.ExteriorAlgebra.repr.toLinearMap.comp (val b₂ w).toLinearMap))
  exact Φ.differentiable.comp_differentiableOn h

end LogarithmHolomorphy

end AbelianGauge

namespace AbelianGauge.Extraction

variable {C D G : Type*} [Finite G] [LinearOrder G] [NormedAddCommGroup D] [NormedSpace ℂ D]

/-- **On an open domain an analytic family satisfies the analyticity condition of
`holomorphicActivitySpace`**: the extension by zero of its restriction agrees with it on the
domain. -/
theorem IsAnalyticOn.isAnalyticOn_interior_extendFamily_restrictFamily {dom : Set D}
    (hdom : IsOpen dom) {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} (hE : IsAnalyticOn dom E) :
    IsAnalyticOn (interior dom) (extendFamily dom (restrictFamily dom E)) := by
  rw [hdom.interior_eq]
  exact fun X S ↦ (hE X S).congr fun ζ hζ ↦ by
    rw [extendFamily_apply_of_mem _ hζ]
    rfl

/-- **An analytic family satisfies the continuity condition of `holomorphicActivitySpace`**: the
coefficients of its restriction to the domain are continuous (complex differentiable on the
domain). -/
theorem IsAnalyticOn.continuous_repr_restrictFamily {dom : Set D}
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} (hE : IsAnalyticOn dom E) (X : Finset C)
    (S : Finset G) :
    Continuous fun ζ : dom ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (restrictFamily dom E X ζ) S :=
  ((hE X S).continuousOn.domRestrict).congr fun _ ↦ rfl

/-- **Analyticity along a translation of the first connection** (home: `Activity`, after
`IsAnalyticOn.differentiableOn_repr_comp`; the analogue of `IsGaugeCovariant.comp_add_fst`): if
`E` is analytic on `U`, so is `(𝒜, 𝒞) ↦ E(𝒜 + c, 𝒞)` on the translated set
`{p | (p.1 + c, p.2) ∈ U}` (the translation is affine, `DifferentiableOn.comp`). -/
theorem IsAnalyticOn.comp_add_fst {D₁ D₂ : Type*} [NormedAddCommGroup D₁] [NormedSpace ℂ D₁]
    [NormedAddCommGroup D₂] [NormedSpace ℂ D₂] {U : Set (D₁ × D₂)}
    {E : Finset C → D₁ × D₂ → ExteriorAlgebra ℂ (G → ℂ)} (hE : IsAnalyticOn U E) (c : D₁) :
    IsAnalyticOn {p : D₁ × D₂ | (p.1 + c, p.2) ∈ U}
      fun X (p : D₁ × D₂) ↦ E X (p.1 + c, p.2) := fun X S ↦
  (hE X S).comp ((differentiableOn_fst.add_const c).prodMk differentiableOn_snd) fun _ hp ↦ hp

/-- `IsAnalyticOn.comp_add_fst` for `(𝒜, 𝒞) ↦ E(𝒜 - c, 𝒞)`. -/
theorem IsAnalyticOn.comp_sub_fst {D₁ D₂ : Type*} [NormedAddCommGroup D₁] [NormedSpace ℂ D₁]
    [NormedAddCommGroup D₂] [NormedSpace ℂ D₂] {U : Set (D₁ × D₂)}
    {E : Finset C → D₁ × D₂ → ExteriorAlgebra ℂ (G → ℂ)} (hE : IsAnalyticOn U E) (c : D₁) :
    IsAnalyticOn {p : D₁ × D₂ | (p.1 - c, p.2) ∈ U}
      fun X (p : D₁ × D₂) ↦ E X (p.1 - c, p.2) := fun X S ↦
  (hE X S).comp ((differentiableOn_fst.sub_const c).prodMk differentiableOn_snd) fun _ hp ↦ hp

end AbelianGauge.Extraction

namespace AbelianGauge

section ChamberHolomorphy

open Matrix MeasureTheory SimpleGraph ExteriorAlgebra.WeightedEven EuclideanSpace LatticeGauge
  LatticeGauge.Abelian CubicalCell AffineSignedPerm Extraction Polymer

variable {L k M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
  (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * (M * K'))) → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →
    (Fin 3 → ZMod (L * (M * K'))) → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **`E_k^#` is holomorphic in the connection pair** (reduction of the analyticity of the kernels
of `E_k^#` on the scaled domain, the holomorphy clause of [NL1, prop:rgnl-scaled-correction],
QED3.tex 31a47c5 l.12579, to three premises on the local terms `F(z, Y; ζ)` on an open set `U`
of connection pairs, NOT the source statement; Divergences NLM1-8.1-M′): if on `U`

* `hFb`: `F(z, Y; ζ)` obeys the bound eq:rgnl-F-bound of the norm clause
  (`activityNorm_reblockFamily_chamberFluctuationLogarithm_le`) at every box point,
* `hFv`: the continuous even lift of `F(·, Y; ζ)` has the values of `F`
  (`val_liftContinuous_chamberFiniteActivity_weakenedBasisFluctuation` at each pair of the domain),
* `hFd`: every coefficient of `F(z, Y; ·)` is holomorphic on `U`, for every box point `z` (owed:
  the analyticity in the connection variables of prop:rgnl-finite-locality, l.11589–11590),

under `κ ≥ 7κ₀ + 7`, `c_S e^{1/4-5ε} ≤ 1` and `w_W ≥ 1`, then every coefficient of
`E_k^#(X; ζ)` is holomorphic on `U`: the local terms are holomorphic into the Banach algebra of
continuous functions of the box coordinates (`WeightedEven.differentiableOn_liftContinuous`) and
the connected logarithm is (`differentiableOn_repr_fluctuationActivity`). -/
theorem isAnalyticOn_chamberFluctuationLogarithm
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ)
    (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))] (hwW : 1 ≤ wW)
    {𝒴 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))} (hU : IsOpen U)
    {κ e ε : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 < e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hFb : ∀ ζ ∈ U, ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
        (chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
          𝒳 (weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (z c : ℝ)) ζ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size K Y))
    (hFv : ∀ ζ ∈ U, ∀ Y ∈ 𝒴,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2))).reindex toLex) (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
        (liftContinuous _ _ (fun z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕
            NoncentralFace (Fin 3) L (M * K'), Set.Icc (-p₀) p₀ ↦
          chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
            𝒳 (weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (z c : ℝ)) ζ Y) z) =
        chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
          𝒳 (weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (z c : ℝ)) ζ Y)
    (hFd : ∀ Y ∈ 𝒴,
      ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀) S,
      DifferentiableOn ℂ (fun ζ ↦ (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ
          Fin 2)).prod (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex).ExteriorAlgebra.repr
        (chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y
          𝒳 (weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (z c : ℝ)) ζ Y) S) U)
    {Λ : Finset (Finset (Fin 3 → ZMod K))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected) :
    IsAnalyticOn U fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V'
      bT μT hT ν' m' E y 𝒳 b p₀ wW wl 𝒴 Λ X ζ := by
  have hν : ∀ t : (Fin 3 → ZMod (L * (M * K'))) × s,
      ‖((((1 : (Fin 3 → ZMod (L * (M * K'))) × s → ℂˣ) t)⁻¹ :
      ℂˣ) : ℂ)‖ ≤ wW ^ 2 := fun t ↦ by
    simp only [Pi.one_apply, inv_one, Units.val_one, norm_one]
    nlinarith
  have hc0 : 0 ≤ count₀ := by rw [count₀]; positivity
  have ht : 0 ≤ e ^ (1 / 4 - 5 * ε) := Real.rpow_nonneg he.le _
  have hH0 : 0 ≤ 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) := by
    rw [sizeConst]
    positivity
  have hH : ∀ Y, 0 ≤ 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
      Real.exp (-(κ - 2 * decay₀ - 2) * size K Y) := fun Y ↦ by positivity
  have hκ₀0 : 0 ≤ decay₀ := by
    rw [decay₀]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  obtain ⟨h1, h2, h3⟩ := cluster_smallness_of_smallCharge (c_X := sizeConst) (κ₀ := decay₀)
    (K₀ := count₀) rfl rfl rfl hκ ht rfl hcS
  intro X S
  exact differentiableOn_repr_fluctuationActivity _ wl wW (fun _ ↦ 1)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) (by linarith) hν
    (sup := (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K)))
    (V := fun ζ Y ↦ liftContinuous _ _ fun z ↦
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳
        (weakenedBasisFluctuation (L ^ k) L M K M K' k b fun c ↦ (z c : ℝ)) ζ Y)
    (fun t ↦ h𝒴 t.1 t.2) Subtype.val_injective hU
    (fun t ↦ differentiableOn_liftContinuous hU
      (fun ζ hζ ↦ ⟨_, eventually_of_mem (hU.mem_nhds hζ) fun ζ' hζ' z ↦ hFb ζ' hζ' t.1 t.2 z⟩)
      (fun ζ hζ z ↦ hFv ζ hζ t.1 t.2 z) (fun z S ↦ hFd t.1 t.2 z S))
    (c_X := sizeConst) (κ₀ := decay₀) (K₀ := count₀) rfl rfl rfl hH0
    (fun ζ hζ t ↦ norm_liftContinuous_le (hH t.1) (hFb ζ hζ t.1 t.2))
    (by linarith only [hκ, hκ₀0]) h1 h2 h3 hΛ X S

end ChamberHolomorphy

end AbelianGauge

namespace AbelianGauge.Extraction

variable {C G D₁ D₂ : Type*} [Finite G] [LinearOrder G] [NormedAddCommGroup D₁]
  [NormedSpace ℂ D₁] [NormedAddCommGroup D₂] [NormedSpace ℂ D₂]

/-- **Restriction of an analytic pair family to the zero second argument**: a family analytic on
the image of `s` under `A ↦ (A, 0)` restricts to a family analytic on `s`. -/
theorem IsAnalyticOn.comp_prodMk_zero {s : Set D₁}
    {E : Finset C → D₁ × D₂ → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsAnalyticOn ((fun A ↦ (A, (0 : D₂))) '' s) E) :
    IsAnalyticOn s fun X A ↦ E X (A, 0) := fun X S ↦
  (hE X S).comp (differentiableOn_id.prodMk (differentiableOn_const 0)) fun A hA ↦ ⟨A, hA, rfl⟩

/-- **Reading a family through a map into the domain does not increase the activity norm** (home:
`Activity`, after `le_activityNorm`): if `f` maps `dom` into `dom₀`, the activity norm on `dom` of
`(X, ζ) ↦ E(X; f ζ)` is at most that of `E` on `dom₀` (each `E(X; f ζ)`, `ζ ∈ dom`, is a term of
the supremum on `dom₀`). At `f = (𝒜, 𝒞) ↦ (𝒜 - A_χ, 𝒞)` it bounds the family read at the
fermion boundary character; at `f = (·, 0)` it is `activityNorm_apply_zero_le`. -/
theorem activityNorm_comp_le_of_mapsTo {C G D D₀ : Type*} [Fintype G] [LinearOrder G]
    {w : G → ℝ} {κ : ℝ} {d : Finset C → ℝ} {dom : Set D} {dom₀ : Set D₀} {f : D → D₀}
    (hf : Set.MapsTo f dom dom₀) (E : Finset C → D₀ → ExteriorAlgebra ℂ (G → ℂ)) :
    activityNorm w κ d dom (fun X ζ ↦ E X (f ζ)) ≤ activityNorm w κ d dom₀ E :=
  iSup_le fun X ↦ iSup_le fun _ ↦ iSup_le fun hζ ↦ le_activityNorm E X (hf hζ)

end AbelianGauge.Extraction
