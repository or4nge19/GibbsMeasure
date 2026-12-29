/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeLipschitz
public import GibbsMeasure.Model.LatticeGauge.SmallFieldOneFormOperator
public import GibbsMeasure.Model.LatticeGauge.TowerLineEnergy
public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.SelfAdjointBasis

/-!
# The gauge transformation in colour coordinates

T. Bałaban, CMP 99 (1985), 75, (1.81)–(1.89) and (5.7), in the coordinates of a basis `b` of
`selfAdjoint A`: the gauge function of real coordinates `c` is
`λ_c = (levelSiteBasis b K).equivFun.symm c`, `x ↦ ∑ₐ c (x, a) bₐ`. The covariant differences
`D` at the colour field `Ad U` act on `c` as minus the gauge directions `D(U) λ_c`, and `Dᴴ`
acts on the coordinates of a `1`-form as the background divergence `δ_U`, read in the complex
coordinates of `b` (`Module.Basis.ofSelfAdjoint`). No carrier is introduced.

## Main results

* `torusDiffMatrix_adjointColour_mulVec_levelSiteBasis`: `D c = -⟦D(U) λ_c⟧`;
* `conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_ofSelfAdjoint_repr`: `Dᴴ ⟦Y⟧ = ⟦δ_U Y⟧`;
* `conjTranspose_mul_torusDiffMatrix_adjointColour_mulVec_levelSiteBasis`:
  `Dᴴ D c = -⟦δ_U D(U) λ_c⟧`;
* `norm_gaugeDirection_levelSiteBasis_le`: `‖D(U) λ_c‖` by its coordinates, when `Ad U` preserves
  the real span of `b`;
* `exists_isSelfAdjoint_fderiv_linkChart_zero_apply`: the pure-gauge coefficient `g(λ)` of a small
  Hermitian `λ` preserves Hermitian elements, so it commutes with `star`
  (`ContinuousLinearMap.map_star_of_forall_isSelfAdjoint`);
* `Module.Basis.exists_norm_ofSelfAdjoint_repr_apply_sum_smul_le`: coordinates of `T (∑ₐ wₐ bₐ)`;
* `conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_laplacian_add_add`: the coordinate form
  `Dᴴ⟦A′⟧ = Δc + ⟦(g - 1)(∑ₐ (Δc)ₐ bₐ)⟧ + ⟦δA′ + g(δ D λ_c)⟧` of the system (5.7).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
  {L N K : ℕ} [NeZero L] [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
  (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)

/-- **The covariant differences on coordinates** (T. Bałaban, CMP 99 (1985), 75, (1.17)): at the
colour field `Ad U`, `D c` is minus the coordinates of the gauge directions `D(U) λ_c`. -/
theorem torusDiffMatrix_adjointColour_mulVec_levelSiteBasis
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (c : (ι → ZMod (towerSize L N K)) × κ → ℝ) :
    torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ (fun r ↦ (c r : ℂ)) =
      fun r ↦ -((b.repr (gaugeDirection (Pi.single · 1) U
        ((levelSiteBasis (L := L) (N := N) b K).equivFun.symm c) ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ) := by
  funext r
  obtain ⟨⟨x, μ⟩, α⟩ := r
  have hc : (fun r : (ι → ZMod (towerSize L N K)) × κ ↦ (c r : ℂ)) = fun r ↦
      ((b.repr ((levelSiteBasis (L := L) (N := N) b K).equivFun.symm c r.1) r.2 : ℝ) : ℂ) :=
    funext fun ⟨x, a⟩ ↦ by
      simp only [levelSiteBasis_equivFun_symm_apply, Module.Basis.repr_sum_self]
  rw [hc]
  exact torusDiffMatrix_adjointColour_mulVec b hτ hb U _ x μ α

/-- **The colour divergence on coordinates**: `Dᴴ` at `Ad U` maps the coordinates of a `1`-form
`Y` to the complex coordinates of its background divergence `δ_U Y`. -/
theorem conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_ofSelfAdjoint_repr {n : ℕ}
    [NeZero n] (U : LatticeLink (ι → ZMod n) ι → unitary A)
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))ᴴ *ᵥ
        (fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      fun r ↦ b.ofSelfAdjoint.repr (backgroundDivergence (Pi.single · 1) U Y r.1) r.2 := by
  funext r
  obtain ⟨y, α⟩ := r
  rw [conjTranspose_torusDiffMatrix_adjointColour_mulVec b hτ hb U Y y α,
    ← Module.Basis.ofSelfAdjoint_repr_coe, backgroundDivergence_apply]
  refine congrArg (fun z ↦ b.ofSelfAdjoint.repr z α) ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun ν _ ↦ rfl

/-- **The colour Laplacian on coordinates**: `Dᴴ D c` is minus the complex coordinates of
`δ_U D(U) λ_c`. -/
theorem conjTranspose_mul_torusDiffMatrix_adjointColour_mulVec_levelSiteBasis
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (c : (ι → ZMod (towerSize L N K)) × κ → ℝ) :
    (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))ᴴ *ᵥ
        (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ
          fun r ↦ (c r : ℂ)) =
      fun r ↦ -b.ofSelfAdjoint.repr (backgroundDivergence (Pi.single · 1) U
        (gaugeDirection (Pi.single · 1) U
          ((levelSiteBasis (L := L) (N := N) b K).equivFun.symm c)) r.1) r.2 := by
  rw [torusDiffMatrix_adjointColour_mulVec_levelSiteBasis b hτ hb U c]
  have e : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ -((b.repr
      (gaugeDirection (Pi.single · 1) U ((levelSiteBasis (L := L) (N := N) b K).equivFun.symm c)
        ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) = -fun r ↦ ((b.repr
      (gaugeDirection (Pi.single · 1) U ((levelSiteBasis (L := L) (N := N) b K).equivFun.symm c)
        ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ) := rfl
  rw [e, mulVec_neg, conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_ofSelfAdjoint_repr]
  rfl

omit [DecidableEq κ] in
/-- For `y` in the real span of `b`, `‖y‖ ≤ ∑ᵢ ‖bᵢ‖ ‖cᵢ(y)‖`, `c` the coordinates in
`b.ofSelfAdjoint`. -/
theorem _root_.Module.Basis.norm_le_sum_mul_norm_ofSelfAdjoint_repr
    (b : Module.Basis κ ℝ (selfAdjoint A)) {y : A}
    (hy : y ∈ Submodule.span ℝ (Set.range fun i ↦ (b i : A))) :
    ‖y‖ ≤ ∑ i, ‖(b i : A)‖ * ‖b.ofSelfAdjoint.repr y i‖ := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
  have hc : ∑ i, c i • (b i : A) = ∑ i, (c i : ℂ) • b.ofSelfAdjoint i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.Basis.ofSelfAdjoint_apply, Complex.coe_smul]
  have hr : ∀ i, b.ofSelfAdjoint.repr (∑ i, c i • (b i : A)) i = (c i : ℂ) := fun i ↦ by
    rw [hc, Module.Basis.repr_sum_self]
  simp only [hr, Complex.norm_real, Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]

omit [DecidableEq κ] in
/-- **The gauge directions of a coordinate gauge function by their coordinates**: if `Ad (U l)`
maps the real span of `b` into itself, then `‖D(U) λ_c (l)‖ ≤ ∑ₐ ‖bₐ‖ ‖⟦D(U) λ_c (l)⟧ₐ‖`. The
invariance is stated elementwise; it is the comap form `𝔤 ≤ 𝔤.comap (Ad (U l))` by `Iff.rfl`. -/
theorem norm_gaugeDirection_levelSiteBasis_le
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (hU : ∀ l, ∀ y ∈ Submodule.span ℝ (Set.range fun a ↦ (b a : A)),
      unitaryConj (U l) y ∈ Submodule.span ℝ (Set.range fun a ↦ (b a : A)))
    (c : (ι → ZMod (towerSize L N K)) × κ → ℝ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ‖(gaugeDirection (Pi.single · 1) U
        ((levelSiteBasis (L := L) (N := N) b K).equivFun.symm c) l : A)‖ ≤
      ∑ a, ‖(b a : A)‖ * ‖b.ofSelfAdjoint.repr (gaugeDirection (Pi.single · 1) U
        ((levelSiteBasis (L := L) (N := N) b K).equivFun.symm c) l : A) a‖ := by
  refine b.norm_le_sum_mul_norm_ofSelfAdjoint_repr ?_
  have hlam : ∀ x, (((levelSiteBasis (L := L) (N := N) b K).equivFun.symm c x : selfAdjoint A) :
      A) ∈ Submodule.span ℝ (Set.range fun a ↦ (b a : A)) := fun x ↦ by
    simp only [levelSiteBasis_equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum,
      selfAdjoint.val_smul]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  rw [coe_gaugeDirection_apply, ← unitaryConj_apply]
  exact Submodule.sub_mem _ (hlam _) (hU l _ (hlam _))

/-- A complex-linear map that maps self-adjoint elements to self-adjoint elements commutes with
`star`. -/
theorem _root_.ContinuousLinearMap.map_star_of_forall_isSelfAdjoint {B : Type*} [NormedRing B]
    [StarRing B] [NormedAlgebra ℂ B] [StarModule ℂ B] (T : B →L[ℂ] B)
    (hT : ∀ y, IsSelfAdjoint y → IsSelfAdjoint (T y)) (z : B) : T (star z) = star (T z) := by
  obtain ⟨u, hu, v, hv, rfl⟩ : ∃ u : B, IsSelfAdjoint u ∧ ∃ v : B, IsSelfAdjoint v ∧
      z = u + Complex.I • v :=
    ⟨realPart z, selfAdjoint.mem_iff.1 (realPart z).2, imaginaryPart z,
      selfAdjoint.mem_iff.1 (imaginaryPart z).2,
      (realPart_add_I_smul_imaginaryPart z).symm⟩
  rw [star_add, star_smul, hu.star_eq, hv.star_eq, map_add, map_smul, map_add, map_smul, star_add,
    star_smul, (hT u hu).star_eq, (hT v hv).star_eq]

variable (A) in
/-- **The pure-gauge coefficient of a small Hermitian generator preserves Hermitian elements**:
there is `ρ > 0` such that for self-adjoint `λ` with `‖λ‖ < ρ`, the derivative
`g(λ) = D(h ↦ linkChart (-λ) 0 (-(λ + h)))(0)` maps self-adjoint elements to self-adjoint ones. -/
theorem exists_isSelfAdjoint_fderiv_linkChart_zero_apply : ∃ ρ > 0, ∀ lam : A,
    IsSelfAdjoint lam → ‖lam‖ < ρ → ∀ y : A, IsSelfAdjoint y →
      IsSelfAdjoint (fderiv ℂ (fun h ↦ linkChart (-lam) 0 (-(lam + h))) 0 y) := by
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.1 (eventually_star_linkChart (A := A))
  refine ⟨δ / 2, by positivity, fun lam hlam hlamδ y hy ↦ ?_⟩
  have hm : AnalyticAt ℂ (fun h : A ↦ ((-lam, (0 : A), -(lam + h)) : A × A × A)) 0 :=
    analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.add analyticAt_id).neg)
  have he : AnalyticAt ℂ (fun h : A ↦ conjExp (-lam) 0 (-(lam + h))) 0 :=
    (analyticAt_conjExp (-lam, (0 : A), -(lam + 0))).comp_of_eq hm rfl
  have hl := (NormedSpace.localLog_spec ℂ A).1.comp_of_eq he (by
    simp only [add_zero]
    exact conjExp_self_zero (-lam))
  have hF : AnalyticAt ℂ (fun h : A ↦ linkChart (-lam) 0 (-(lam + h))) 0 :=
    (hl.const_smul (c := Complex.I)).neg
  have hy' : HasDerivAt (fun t : ℝ ↦ t • y) y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const y
  have hc : HasDerivAt (fun t : ℝ ↦ linkChart (-lam) 0 (-(lam + t • y)))
      (fderiv ℂ (fun h : A ↦ linkChart (-lam) 0 (-(lam + h))) 0 y) 0 :=
    (hF.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hy'
      (zero_smul ℝ y).symm
  have hsa : ∀ s : ℝ, ‖s • y‖ < δ / 2 → IsSelfAdjoint (linkChart (-lam) 0 (-(lam + s • y))) := by
    intro s hs'
    have hp : dist ((-lam, (0 : A), -(lam + s • y)) : A × A × A) 0 < δ := by
      rw [dist_zero_right, Prod.norm_mk, Prod.norm_mk, norm_neg, norm_zero, norm_neg]
      refine max_lt (by linarith) (max_lt hδ ?_)
      exact (norm_add_le _ _).trans_lt (by linarith)
    exact hs hp (by rw [star_neg, hlam.star_eq]) (star_zero A)
      (by rw [star_neg, star_add, hlam.star_eq, star_smul, hy.star_eq, star_trivial])
  have hev : ∀ᶠ t : ℝ in nhds 0, ‖t • y‖ < δ / 2 := by
    have ht : Filter.Tendsto (fun t : ℝ ↦ t • y) (nhds 0) (nhds 0) := by
      simpa using hy'.continuousAt.tendsto
    exact (ht.eventually (Metric.ball_mem_nhds _ (half_pos hδ))).mono fun t ht ↦
      mem_ball_zero_iff.1 ht
  refine (isClosed_eq continuous_star continuous_id).mem_of_tendsto hc.tendsto_slope_zero ?_
  filter_upwards [nhdsWithin_le_nhds hev] with t ht
  have h1 := hsa (0 + t) (by rwa [zero_add])
  have h0 := hsa 0 (by rw [zero_smul, norm_zero]; positivity)
  exact (IsSelfAdjoint.all t⁻¹).smul (h1.sub h0)

omit [DecidableEq κ] in
/-- **Coordinates of a linear image of a coordinate vector**: there is `C ≥ 0`, depending on `b`
only, such that `‖⟦T (∑ₐ wₐ bₐ)⟧_a‖ ≤ C ‖T‖ s` whenever `‖wₐ‖ ≤ s` for every `a`. -/
theorem _root_.Module.Basis.exists_norm_ofSelfAdjoint_repr_apply_sum_smul_le
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ C ≥ 0, ∀ (T : A →L[ℂ] A) (w : κ → ℂ) (s : ℝ), (∀ a, ‖w a‖ ≤ s) → ∀ a,
      ‖b.ofSelfAdjoint.repr (T (∑ a', w a' • (b a' : A))) a‖ ≤ C * ‖T‖ * s := by
  refine ⟨(∑ a, ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord a)‖) *
    ∑ a', ‖(b a' : A)‖, by positivity, fun T w s hw a ↦ ?_⟩
  have h1 : ‖b.ofSelfAdjoint.repr (T (∑ a', w a' • (b a' : A))) a‖ ≤
      (∑ a, ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord a)‖) *
        ‖T (∑ a', w a' • (b a' : A))‖ := by
    have h := (LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord a)).le_opNorm
      (T (∑ a', w a' • (b a' : A)))
    rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun a ↦ ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord a)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)) (norm_nonneg _))
  have h2 : ‖∑ a', w a' • (b a' : A)‖ ≤ s * ∑ a', ‖(b a' : A)‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a' _ ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hw a') (norm_nonneg _)
  calc _ ≤ _ := h1
    _ ≤ (∑ a, ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord a)‖) *
        (‖T‖ * (s * ∑ a', ‖(b a' : A)‖)) :=
      mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))) (by positivity)
    _ = _ := by ring

omit [Fintype κ] [DecidableEq κ] in
/-- If `Ad u` maps the real span of `b` into itself, so does `Ad u⁻¹` (the span is
finite-dimensional and `Ad u` is injective). -/
theorem unitaryConj_inv_mem_span_of_forall_mem [Finite κ] (u : unitary A)
    (hu : ∀ y ∈ Submodule.span ℝ (Set.range fun a ↦ (b a : A)),
      unitaryConj u y ∈ Submodule.span ℝ (Set.range fun a ↦ (b a : A)))
    {y : A} (hy : y ∈ Submodule.span ℝ (Set.range fun a ↦ (b a : A))) :
    unitaryConj u⁻¹ y ∈ Submodule.span ℝ (Set.range fun a ↦ (b a : A)) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range fun a ↦ (b a : A))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hc : ∀ z : A, unitaryConj u⁻¹ (unitaryConj u z) = z := fun z ↦ by
    rw [unitaryConj_apply, unitaryConj_apply, ← Unitary.star_eq_inv, Unitary.coe_star, star_star]
    simp only [← mul_assoc, Unitary.star_mul_self_of_mem u.2, one_mul]
    rw [mul_assoc, Unitary.star_mul_self_of_mem u.2, mul_one]
  let f : Submodule.span ℝ (Set.range fun a ↦ (b a : A)) →ₗ[ℝ]
      Submodule.span ℝ (Set.range fun a ↦ (b a : A)) :=
    (unitaryConj u).toLinearMap.restrict hu
  have hf : Function.Injective f := fun z w h ↦ Subtype.ext (by
    have h' : unitaryConj u (z : A) = unitaryConj u (w : A) := congrArg Subtype.val h
    rw [← hc (z : A), ← hc (w : A), h'])
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.1 hf) ⟨y, hy⟩
  have hz' : unitaryConj u (z : A) = y := congrArg Subtype.val hz
  rw [← hz', hc]
  exact z.2

omit [DecidableEq κ] in
/-- For `y` in the real span of `b`, `∑ₐ ⟦y⟧ₐ bₐ = y`, `⟦·⟧` the coordinates in
`b.ofSelfAdjoint`. -/
theorem _root_.Module.Basis.sum_ofSelfAdjoint_repr_smul_of_mem_span
    (b : Module.Basis κ ℝ (selfAdjoint A)) {y : A}
    (hy : y ∈ Submodule.span ℝ (Set.range fun i ↦ (b i : A))) :
    ∑ a, b.ofSelfAdjoint.repr y a • (b a : A) = y := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
  have hc : ∑ i, c i • (b i : A) = ∑ i, (c i : ℂ) • b.ofSelfAdjoint i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Module.Basis.ofSelfAdjoint_apply, Complex.coe_smul]
  rw [hc, Module.Basis.repr_sum_self]
  simp only [Module.Basis.ofSelfAdjoint_apply]

omit [Fintype κ] [DecidableEq κ] in
/-- If `Ad (U l)` maps the real span of `b` into itself for every link, the gauge directions and
their background divergence of a coordinate gauge function lie in that span. -/
theorem mem_span_gaugeDirection_levelSiteBasis [Finite κ]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (hU : ∀ l, ∀ y ∈ Submodule.span ℝ (Set.range fun a ↦ (b a : A)),
      unitaryConj (U l) y ∈ Submodule.span ℝ (Set.range fun a ↦ (b a : A)))
    (c : (ι → ZMod (towerSize L N K)) × κ → ℝ) :
    (∀ l, (gaugeDirection (Pi.single · 1) U
        ((levelSiteBasis (L := L) (N := N) b K).equivFun.symm c) l : A) ∈
      Submodule.span ℝ (Set.range fun a ↦ (b a : A))) ∧
    ∀ x, backgroundDivergence (Pi.single · 1) U (gaugeDirection (Pi.single · 1) U
        ((levelSiteBasis (L := L) (N := N) b K).equivFun.symm c)) x ∈
      Submodule.span ℝ (Set.range fun a ↦ (b a : A)) := by
  have := Fintype.ofFinite κ
  have hlam : ∀ x, (((levelSiteBasis (L := L) (N := N) b K).equivFun.symm c x : selfAdjoint A) :
      A) ∈ Submodule.span ℝ (Set.range fun a ↦ (b a : A)) := fun x ↦ by
    simp only [levelSiteBasis_equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum,
      selfAdjoint.val_smul]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hD : ∀ l, (gaugeDirection (Pi.single · 1) U
      ((levelSiteBasis (L := L) (N := N) b K).equivFun.symm c) l : A) ∈
        Submodule.span ℝ (Set.range fun a ↦ (b a : A)) := fun l ↦ by
    rw [coe_gaugeDirection_apply, ← unitaryConj_apply]
    exact Submodule.sub_mem _ (hlam _) (hU l _ (hlam _))
  refine ⟨hD, fun x ↦ ?_⟩
  rw [backgroundDivergence_apply]
  exact Submodule.sum_mem _ fun ν _ ↦ Submodule.sub_mem _
    (unitaryConj_inv_mem_span_of_forall_mem b _ (hU _) (hD _)) (hD _)

/-- **The background divergence of a gauge transform in coordinates** (the coordinate form of
T. Bałaban, CMP 99 (1985), 75, (5.7), read by the perturbed Landau system): if `Ad (U l)` maps the
real span of `b` into itself, then for every `1`-form `A'`, coordinates `c` and family `g` of
complex-linear maps, with `Δ = Dᴴ D` and `λ = λ_c`,
`Dᴴ ⟦A'⟧ = Δ c + ⟦(g - 1)(∑ₐ (Δ c)ₐ bₐ)⟧ + ⟦δ_U A' + g (δ_U D(U) λ)⟧`. -/
theorem conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_laplacian_add_add
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (hU : ∀ l, ∀ y ∈ Submodule.span ℝ (Set.range fun a ↦ (b a : A)),
      unitaryConj (U l) y ∈ Submodule.span ℝ (Set.range fun a ↦ (b a : A)))
    (A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
    (c : (ι → ZMod (towerSize L N K)) × κ → ℝ) (g : (ι → ZMod (towerSize L N K)) → A →L[ℂ] A) :
    (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))ᴴ *ᵥ
        (fun r ↦ ((b.repr (A' ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))ᴴ *ᵥ
          (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ
            fun r ↦ (c r : ℂ)) +
        (fun r ↦ b.ofSelfAdjoint.repr ((g r.1 - 1) (∑ a,
          ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)))ᴴ *ᵥ
            (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) *ᵥ
              fun r ↦ (c r : ℂ))) (r.1, a) • (b a : A))) r.2) +
        fun r ↦ b.ofSelfAdjoint.repr (backgroundDivergence (Pi.single · 1) U A' r.1 +
          g r.1 (backgroundDivergence (Pi.single · 1) U (gaugeDirection (Pi.single · 1) U
            ((levelSiteBasis (L := L) (N := N) b K).equivFun.symm c)) r.1)) r.2 := by
  have hY := (mem_span_gaugeDirection_levelSiteBasis b U hU c).2
  rw [conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_ofSelfAdjoint_repr b hτ hb U A',
    conjTranspose_mul_torusDiffMatrix_adjointColour_mulVec_levelSiteBasis b hτ hb U c]
  generalize backgroundDivergence (Pi.single · 1) U (gaugeDirection (Pi.single · 1) U
    ((levelSiteBasis (L := L) (N := N) b K).equivFun.symm c)) = Y at hY ⊢
  funext r
  obtain ⟨x, α⟩ := r
  have hr : ∑ a, (-b.ofSelfAdjoint.repr (Y x) a) • (b a : A) = -(Y x) := by
    simp only [neg_smul, Finset.sum_neg_distrib,
      Module.Basis.sum_ofSelfAdjoint_repr_smul_of_mem_span b (hY x)]
  simp only [Pi.add_apply, hr, FunLike.coe_sub, Pi.sub_apply, one_apply_eq_self, map_neg,
    map_sub, map_add, Finsupp.neg_apply, Finsupp.sub_apply, Finsupp.add_apply]
  ring

end LatticeGauge

/-- info:
'LatticeGauge.torusDiffMatrix_adjointColour_mulVec_levelSiteBasis' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusDiffMatrix_adjointColour_mulVec_levelSiteBasis

/-- info:
'LatticeGauge.conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_ofSelfAdjoint_repr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_ofSelfAdjoint_repr

/-- info:
'LatticeGauge.conjTranspose_mul_torusDiffMatrix_adjointColour_mulVec_levelSiteBasis' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.conjTranspose_mul_torusDiffMatrix_adjointColour_mulVec_levelSiteBasis

/-- info:
'Module.Basis.norm_le_sum_mul_norm_ofSelfAdjoint_repr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Module.Basis.norm_le_sum_mul_norm_ofSelfAdjoint_repr

/-- info:
'LatticeGauge.norm_gaugeDirection_levelSiteBasis_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_gaugeDirection_levelSiteBasis_le

/-- info:
'ContinuousLinearMap.map_star_of_forall_isSelfAdjoint' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.map_star_of_forall_isSelfAdjoint

/-- info:
'LatticeGauge.exists_isSelfAdjoint_fderiv_linkChart_zero_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_isSelfAdjoint_fderiv_linkChart_zero_apply

/-- info:
'Module.Basis.exists_norm_ofSelfAdjoint_repr_apply_sum_smul_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Module.Basis.exists_norm_ofSelfAdjoint_repr_apply_sum_smul_le

/-- info:
'LatticeGauge.unitaryConj_inv_mem_span_of_forall_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.unitaryConj_inv_mem_span_of_forall_mem

/-- info:
'Module.Basis.sum_ofSelfAdjoint_repr_smul_of_mem_span' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Module.Basis.sum_ofSelfAdjoint_repr_smul_of_mem_span

/-- info:
'LatticeGauge.mem_span_gaugeDirection_levelSiteBasis' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_span_gaugeDirection_levelSiteBasis

/-- info:
'LatticeGauge.conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_laplacian_add_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.conjTranspose_torusDiffMatrix_adjointColour_mulVec_eq_laplacian_add_add
