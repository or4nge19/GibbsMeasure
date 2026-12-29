/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Linear images of the standard Gaussian

Let `T : E → F` be a linear map between finite-dimensional real inner product spaces which is an
isometry on the range of an orthogonal projection `Q` and vanishes on its kernel, `‖T x‖ = ‖Q x‖`,
and whose range is a subspace `K`. Then the image of the standard Gaussian of `E` under `T` is the
standard Gaussian of `K` (`ProbabilityTheory.map_stdGaussian_eq_of_norm_eq`). This is the form in
which a Gaussian is written in coordinates adapted to a decomposition of its quadratic form: the
coordinates may be redundant (`Q ≠ 1`), and the map need only be onto `K`.

* `ContinuousLinearMap.adjoint_apply_eq_of_norm_eq`: `T* T = Q`;
* `ContinuousLinearMap.norm_adjoint_apply_eq_of_norm_eq`: `‖T* t‖ = ‖P_K t‖`;
* `ContinuousLinearMap.norm_comp_eq_norm_adjoint`: `‖L ∘ T‖ = ‖T* L^♯‖` for a functional `L`;
* `ContinuousLinearMap.apply_adjoint_apply_of_mem`: `T T* f = f` for `f ∈ K`; and the
  self-adjointness, idempotence and contraction of `Q`
  (`ContinuousLinearMap.inner_apply_eq_of_inner_apply_apply`,
  `ContinuousLinearMap.apply_apply_eq_of_inner_apply_apply`,
  `ContinuousLinearMap.norm_apply_le_of_inner_apply_apply`);
* `EuclideanSpace.real_inner_toLp_toLp`: `⟪a, b⟫ = a ⬝ᵥ b` in coordinates.

A coisometry, `T T* = 1`, maps the standard Gaussian of `E` to the standard Gaussian of `F`
(`ProbabilityTheory.map_stdGaussian_eq_stdGaussian_of_apply_adjoint`); in coordinates, a linear map
`T : (n → ℝ) → (m → ℝ)` with a transpose `S` (`T x ⬝ᵥ y = x ⬝ᵥ S y`) and `T S = 1` maps the product
of standard Gaussians on `n` to that on `m`
(`ProbabilityTheory.map_pi_gaussianReal_eq_of_apply_transpose`): the coordinates of the standard
Gaussian in an orthonormal family are independent standard Gaussians.

Every positive operator `Q` is the covariance operator of a centred Gaussian, a linear image of a
product of standard Gaussians (`ProbabilityTheory.exists_isProbabilityMeasure_charFun_eq`:
characteristic function `exp (-⟪Q t, t⟫ / 2)`).
-/

@[expose] public section

noncomputable section

open MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

namespace ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The norm of a functional composed with `T` is the norm of the adjoint of its Riesz vector. -/
theorem norm_comp_eq_norm_adjoint (T : E →L[ℝ] F) (L : StrongDual ℝ F) :
    ‖L.comp T‖ = ‖adjoint T ((toDual ℝ F).symm L)‖ := by
  have h : L.comp T = toDual ℝ E (adjoint T ((toDual ℝ F).symm L)) := by
    ext x
    rw [comp_apply, toDual_apply_apply, adjoint_inner_left, ← toDual_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]
  rw [h, LinearIsometryEquiv.norm_map]

variable {T : E →L[ℝ] F} {Q : E →L[ℝ] E}

/-- **`T* T = Q`** when `‖T x‖ = ‖Q x‖` for an orthogonal projection `Q`. -/
theorem adjoint_apply_eq_of_norm_eq (hQ : ∀ x y, ⟪Q x, Q y⟫ = ⟪Q x, y⟫)
    (hT : ∀ x, ‖T x‖ = ‖Q x‖) (x : E) : adjoint T (T x) = Q x := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [adjoint_inner_left,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add, hT,
    hT, hT, map_add, ← real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    hQ]

/-- **`‖T* t‖ = ‖P_K t‖`** when `‖T x‖ = ‖Q x‖` for an orthogonal projection `Q` and the range
of `T` is `K`. -/
theorem norm_adjoint_apply_eq_of_norm_eq (hQ : ∀ x y, ⟪Q x, Q y⟫ = ⟪Q x, y⟫)
    (hT : ∀ x, ‖T x‖ = ‖Q x‖) {K : Submodule ℝ F} (hK : LinearMap.range (T : E →ₗ[ℝ] F) = K)
    (t : F) : ‖adjoint T t‖ = ‖K.starProjection t‖ := by
  have hperp : adjoint T (t - K.starProjection t) = 0 := by
    refine ext_inner_right ℝ fun x ↦ ?_
    rw [adjoint_inner_left, inner_zero_left]
    have hx : T x ∈ K := hK ▸ LinearMap.mem_range_self (T : E →ₗ[ℝ] F) x
    exact Submodule.inner_left_of_mem_orthogonal hx (K.sub_starProjection_mem_orthogonal t)
  obtain ⟨y, hy⟩ : K.starProjection t ∈ LinearMap.range (T : E →ₗ[ℝ] F) :=
    hK ▸ K.starProjection_apply_mem t
  have ht : adjoint T t = adjoint T (K.starProjection t) := by
    rw [← sub_eq_zero, ← map_sub, hperp]
  change T y = _ at hy
  rw [ht, ← hy, adjoint_apply_eq_of_norm_eq hQ hT, ← hT]

omit [FiniteDimensional ℝ E] in
/-- An orthogonal projection is self-adjoint: `⟪Q x, y⟫ = ⟪x, Q y⟫`. -/
theorem inner_apply_eq_of_inner_apply_apply (hQ : ∀ x y, ⟪Q x, Q y⟫ = ⟪Q x, y⟫) (x y : E) :
    ⟪Q x, y⟫ = ⟪x, Q y⟫ := by
  rw [← hQ, real_inner_comm, hQ, real_inner_comm]

omit [FiniteDimensional ℝ E] in
/-- An orthogonal projection is idempotent. -/
theorem apply_apply_eq_of_inner_apply_apply (hQ : ∀ x y, ⟪Q x, Q y⟫ = ⟪Q x, y⟫) (x : E) :
    Q (Q x) = Q x :=
  ext_inner_right ℝ fun y ↦ by rw [inner_apply_eq_of_inner_apply_apply hQ, hQ]

omit [FiniteDimensional ℝ E] in
/-- An orthogonal projection does not increase the norm. -/
theorem norm_apply_le_of_inner_apply_apply (hQ : ∀ x y, ⟪Q x, Q y⟫ = ⟪Q x, y⟫) (x : E) :
    ‖Q x‖ ≤ ‖x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg (Q x)) with h | h
  · rw [← h]; exact norm_nonneg _
  refine le_of_mul_le_mul_left ?_ h
  calc ‖Q x‖ * ‖Q x‖ = ⟪Q x, Q x⟫ := (real_inner_self_eq_norm_mul_norm _).symm
    _ = ⟪Q x, x⟫ := hQ x x
    _ ≤ ‖Q x‖ * ‖x‖ := real_inner_le_norm _ _

/-- **`T T* = 1` on `K`** when `‖T x‖ = ‖Q x‖` for an orthogonal projection `Q` and the range of
`T` is `K`. -/
theorem apply_adjoint_apply_of_mem (hQ : ∀ x y, ⟪Q x, Q y⟫ = ⟪Q x, y⟫)
    (hT : ∀ x, ‖T x‖ = ‖Q x‖) {K : Submodule ℝ F} (hK : LinearMap.range (T : E →ₗ[ℝ] F) = K)
    {f : F} (hf : f ∈ K) : T (adjoint T f) = f := by
  rw [← hK] at hf
  obtain ⟨y, rfl⟩ := hf
  change T (adjoint T (T y)) = T y
  rw [adjoint_apply_eq_of_norm_eq hQ hT, ← sub_eq_zero, ← map_sub, ← norm_eq_zero, hT, map_sub,
    apply_apply_eq_of_inner_apply_apply hQ, sub_self, norm_zero]

end ContinuousLinearMap

/-- The real inner product of two Euclidean vectors is the dot product of their coordinates. -/
theorem EuclideanSpace.real_inner_toLp_toLp {n : Type*} [Fintype n] (a b : n → ℝ) :
    ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫ = a ⬝ᵥ b := by
  rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]

namespace ProbabilityTheory

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- **Linear images of the standard Gaussian**: if `‖T x‖ = ‖Q x‖` for an orthogonal projection `Q`
of `E` and the range of `T` is `K`, then `T` maps the standard Gaussian of `E` to the standard
Gaussian of `K`. -/
theorem map_stdGaussian_eq_of_norm_eq {T : E →L[ℝ] F} {Q : E →L[ℝ] E}
    (hQ : ∀ x y, ⟪Q x, Q y⟫ = ⟪Q x, y⟫) (hT : ∀ x, ‖T x‖ = ‖Q x‖) {K : Submodule ℝ F}
    (hK : LinearMap.range (T : E →ₗ[ℝ] F) = K) :
    (stdGaussian E).map T = (stdGaussian K).map K.subtypeL := by
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian,
    ContinuousLinearMap.norm_comp_eq_norm_adjoint, ContinuousLinearMap.norm_comp_eq_norm_adjoint,
    ContinuousLinearMap.norm_adjoint_apply_eq_of_norm_eq hQ hT hK]
  congr 4
  set t := (toDual ℝ F).symm L
  have h : ContinuousLinearMap.adjoint K.subtypeL t = K.orthogonalProjectionOnto t := by
    refine ext_inner_right ℝ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, Submodule.subtypeL_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  rw [h, Submodule.starProjection_apply, Submodule.norm_coe]

/-- **A coisometry maps the standard Gaussian to the standard Gaussian**: if `T T* = 1`, then
`T` maps the standard Gaussian of `E` to the standard Gaussian of `F`. -/
theorem map_stdGaussian_eq_stdGaussian_of_apply_adjoint {T : E →L[ℝ] F}
    (hT : ∀ y, T (ContinuousLinearMap.adjoint T y) = y) :
    (stdGaussian E).map T = stdGaussian F := by
  apply Measure.ext_of_charFunDual
  ext L
  rw [charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian,
    ContinuousLinearMap.norm_comp_eq_norm_adjoint]
  set t := (toDual ℝ F).symm L
  have hnorm : ‖ContinuousLinearMap.adjoint T t‖ = ‖t‖ := by
    have h : ‖ContinuousLinearMap.adjoint T t‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ContinuousLinearMap.adjoint_inner_right, hT]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  rw [hnorm, LinearIsometryEquiv.norm_map]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F] in
/-- **The coordinates of the standard Gaussian in an orthonormal family**: a linear map
`T : (n → ℝ) → (m → ℝ)` with a transpose `S`, `T x ⬝ᵥ y = x ⬝ᵥ S y`, and `T S = 1` maps the
product of standard Gaussians on `n` to the product of standard Gaussians on `m`. -/
theorem map_pi_gaussianReal_eq_of_apply_transpose {n m : Type*} [Fintype n] [Fintype m]
    (T : (n → ℝ) →ₗ[ℝ] (m → ℝ)) (S : (m → ℝ) →ₗ[ℝ] (n → ℝ))
    (hTS : ∀ x y, T x ⬝ᵥ y = x ⬝ᵥ S y) (hST : ∀ y, T (S y) = y) :
    (Measure.pi fun _ : n ↦ gaussianReal 0 1).map T =
      Measure.pi fun _ : m ↦ gaussianReal 0 1 := by
  set Te : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m := LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap ∘ₗ T ∘ₗ
      (WithLp.linearEquiv 2 ℝ (n → ℝ)).toLinearMap)
  set Se : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ n := LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap ∘ₗ S ∘ₗ
      (WithLp.linearEquiv 2 ℝ (m → ℝ)).toLinearMap)
  have hTe_apply : ∀ x, Te x = WithLp.toLp 2 (T (WithLp.ofLp x)) := fun _ ↦ rfl
  have hSe_apply : ∀ y, Se y = WithLp.toLp 2 (S (WithLp.ofLp y)) := fun _ ↦ rfl
  have hadj : ContinuousLinearMap.adjoint Te = Se := by
    refine ((ContinuousLinearMap.eq_adjoint_iff Se Te).2 fun y x ↦ ?_).symm
    rw [hSe_apply, hTe_apply, ← WithLp.toLp_ofLp (p := 2) y, ← WithLp.toLp_ofLp (p := 2) x,
      EuclideanSpace.real_inner_toLp_toLp, EuclideanSpace.real_inner_toLp_toLp,
      WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp, dotProduct_comm,
      ← hTS, dotProduct_comm]
  have hTe : (stdGaussian (EuclideanSpace ℝ n)).map Te = stdGaussian (EuclideanSpace ℝ m) :=
    map_stdGaussian_eq_stdGaussian_of_apply_adjoint fun y ↦ by
      rw [hadj, hSe_apply, hTe_apply, WithLp.ofLp_toLp, hST, WithLp.toLp_ofLp]
  have hpin : Measure.pi (fun _ : n ↦ gaussianReal 0 1) =
      (stdGaussian (EuclideanSpace ℝ n)).map (WithLp.ofLp (p := 2)) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id.symm
  have hpim : Measure.pi (fun _ : m ↦ gaussianReal 0 1) =
      (stdGaussian (EuclideanSpace ℝ m)).map (WithLp.ofLp (p := 2)) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id.symm
  rw [hpin, hpim, Measure.map_map (by fun_prop) (by fun_prop), ← hTe,
    Measure.map_map (by fun_prop) Te.continuous.measurable]
  rfl

open Complex in
/-- **A centred Gaussian with covariance operator `Q`**: for a positive operator `Q` on a
finite-dimensional real inner product space there is a probability measure with characteristic
function `exp (-⟪Q t, t⟫ / 2)`. It is the image of the product of standard Gaussians on `ℝᵐ` under
`x ↦ ∑ᵢ xᵢ uᵢ`, for a decomposition `Q = ∑ᵢ |uᵢ⟩⟨uᵢ|` into rank-one positive operators
(`ContinuousLinearMap.isPositive_iff_eq_sum_rankOne`). -/
theorem exists_isProbabilityMeasure_charFun_eq {Q : E →ₗ[ℝ] E} (hQ : Q.IsPositive) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧ ∀ t, charFun μ t = cexp (-(⟪Q t, t⟫ : ℂ) / 2) := by
  obtain ⟨m, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.1
    ((LinearMap.isPositive_toContinuousLinearMap_iff Q).2 hQ)
  have hQt (t : E) : ⟪Q t, t⟫ = ∑ i, ⟪u i, t⟫ ^ 2 := by
    have h := congrArg (fun T : E →L[ℝ] E ↦ ⟪T t, t⟫) hu
    simp only [LinearMap.coe_toContinuousLinearMap', _root_.sum_apply, rankOne_apply, sum_inner,
      real_inner_smul_left] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hm : Measurable fun x : Fin m → ℝ ↦ ∑ i, x i • u i := by fun_prop
  refine ⟨(Measure.pi fun _ : Fin m ↦ gaussianReal 0 1).map (fun x ↦ ∑ i, x i • u i),
    inferInstance, fun t ↦ ?_⟩
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [sum_inner, ofReal_sum, Finset.sum_mul, exp_sum,
    integral_fintype_prod_eq_prod (f := fun i x ↦ cexp (⟪x • u i, t⟫ * I)),
    real_inner_smul_left, mul_comm _ (⟪_, _⟫), ofReal_mul, ← charFun_apply_real,
    charFun_gaussianReal]
  rw [hQt, ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_div, exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1
  push_cast
  ring

end ProbabilityTheory
