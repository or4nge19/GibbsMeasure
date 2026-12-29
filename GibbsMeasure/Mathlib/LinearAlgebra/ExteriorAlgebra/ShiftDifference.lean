/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedAnalytic
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution

/-!
# The difference of a shift by a field in a second factor

NLM1 prop:rgnl-finite-bounds, the bound on `G₄ + G₅`: for an expression `y` of the old generators
and a field `W` in the fluctuation generators, the shifted expression `y(ψ + W ψ)` minus `y(ψ)` is
small when `W` is small. With the generators of `M × N` in the order old, fluctuation:

* `ExteriorAlgebra.differentiable_repr_mul`: products of coefficientwise differentiable families
  are coefficientwise differentiable;
* `ExteriorAlgebra.differentiableOn_repr_map`, `differentiableOn_repr_map_of_differentiableOn`:
  the coefficients of `map (φ s) y` (resp. `map (φ s) (y s)`) are holomorphic in `s` when the
  coordinates of `φ s` (and the coefficients of `y s`) are;
* `ExteriorAlgebra.differentiable_repr_map_add_smul`, `differentiableOn_repr_map_add_smul`: the
  substitution `ψ ↦ φ₀ ψ + t g ψ` of a fixed element has coefficients differentiable in `t`
  (polynomials), and so has that of a coefficientwise differentiable family `y t`;
* `ExteriorAlgebra.weightedCoeffNorm_map_inl_add_smul_inr_le`: the substitution bound for the
  shift `ψ ↦ (ψ, t W ψ)` under the column bound `w'_ψ + |t| ∑ |W| w'_W ≤ w_ψ`;
* `ExteriorAlgebra.weightedCoeffNorm_map_inl_add_inr_sub_map_inl_le`: if the column bound holds
  with `R > 1` in place of `|t|`, then `‖y(ψ + W ψ) - y(ψ)‖' ≤ 2 ‖y‖ / R` (the Schwarz difference
  estimate `weightedCoeffNorm_sub_le_of_differentiableOn` on the disc `|t| < R`; NLM1's contour
  `C_{r₄}` with `(r₄ - 1)⁻¹ ≤ 2 / r₄`).
* `ExteriorAlgebra.weightedCoeffNorm_map_inr_add_inl_sub_le_of_differentiableOn`: the same for
  an element moving holomorphically along the contour (the bounds on `G₂`, `G₃`).
* The same with the fluctuation generators first, the order of
  `ExteriorAlgebra.WeightedEven.fieldGaussianIntegral` (`weightedCoeffNorm_map_inr_add_smul_inl_le`,
  `weightedCoeffNorm_map_inr_add_inl_sub_map_inr_le`), and for fields given by substitution
  matrices `pairMap W W̄` (`weightedCoeffNorm_map_shift_pairMap_le`: the bounds on `G_{≤3}^W`
  and on `G₄ + G₅` from the column sums of `W`, `W̄`).

## References

* NLM1 (*The nonlinear renormalization step*), §5.3, Proposition 5.4 `prop:rgnl-finite-bounds`
  (the bounds on `G₄`, `G₅` from `r₄ C_W ≤ (3/4) h_{k,2}`).
-/

@[expose] public section

noncomputable section

open Module Metric Finset

namespace ExteriorAlgebra

variable {M N I J : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

omit [Fintype I] in
/-- **Products of coefficientwise differentiable families** are coefficientwise
differentiable on a set. -/
theorem differentiableOn_repr_mul [Finite I] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (b : Basis I ℂ M) {U : Set E} {f g : E → ExteriorAlgebra ℂ M}
    (hf : ∀ S, DifferentiableOn ℂ (fun t ↦ b.ExteriorAlgebra.repr (f t) S) U)
    (hg : ∀ S, DifferentiableOn ℂ (fun t ↦ b.ExteriorAlgebra.repr (g t) S) U) (T : Finset I) :
    DifferentiableOn ℂ (fun t ↦ b.ExteriorAlgebra.repr (f t * g t) T) U := by
  have := Fintype.ofFinite I
  have h (t : E) : b.ExteriorAlgebra.repr (f t * g t) T =
      ∑ S, ∑ S', b.ExteriorAlgebra.repr (f t) S * b.ExteriorAlgebra.repr (g t) S' *
        b.ExteriorAlgebra.repr (b.ExteriorAlgebra S * b.ExteriorAlgebra S') T := by
    conv_lhs => rw [← b.ExteriorAlgebra.sum_repr (f t), ← b.ExteriorAlgebra.sum_repr (g t),
      sum_mul_sum]
    simp only [smul_mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, mul_assoc]
  simp only [h]
  exact DifferentiableOn.fun_sum fun S _ ↦ DifferentiableOn.fun_sum fun S' _ ↦
    ((hf S).mul (hg S')).mul_const _

omit [Fintype I] in
/-- **Products of coefficientwise differentiable families** are coefficientwise
differentiable. -/
theorem differentiable_repr_mul [Finite I] (b : Basis I ℂ M) {f g : ℂ → ExteriorAlgebra ℂ M}
    (hf : ∀ S, Differentiable ℂ fun t ↦ b.ExteriorAlgebra.repr (f t) S)
    (hg : ∀ S, Differentiable ℂ fun t ↦ b.ExteriorAlgebra.repr (g t) S) (T : Finset I) :
    Differentiable ℂ fun t ↦ b.ExteriorAlgebra.repr (f t * g t) T := by
  simp only [← differentiableOn_univ] at hf hg ⊢
  exact differentiableOn_repr_mul b hf hg T

omit [Fintype J] in
/-- **The coefficients of a substitution affine in a parameter are differentiable**: for linear
maps `φ₀`, `g`, the coefficients of `map (φ₀ + t g) y` are differentiable in `t`. -/
theorem differentiable_repr_map_add_smul [Finite J] (bN : Basis J ℂ N) (φ₀ g : M →ₗ[ℂ] N)
    (y : ExteriorAlgebra ℂ M) (S : Finset J) :
    Differentiable ℂ fun t : ℂ ↦ bN.ExteriorAlgebra.repr (map (φ₀ + t • g) y) S := by
  induction y using ExteriorAlgebra.induction generalizing S with
  | algebraMap r =>
    simp only [AlgHom.commutes]
    exact differentiable_const _
  | ι m =>
    simp only [map_apply_ι, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact (differentiable_const _).add (differentiable_id.mul (differentiable_const _))
  | mul x y hx hy =>
    simp only [map_mul]
    exact differentiable_repr_mul bN hx hy S
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply]
    exact (hx S).add (hy S)

omit [Fintype I] [Fintype J] in
/-- **The coefficients of a substitution holomorphic in parameters are holomorphic**: if every
coordinate of the linear maps `φ s` is differentiable on `U`, so are the coefficients of
`map (φ s) y` (NLM1 prop:rgnl-finite-locality: the localized families are holomorphic in the
weakening parameters). -/
theorem differentiableOn_repr_map [Finite J] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (bN : Basis J ℂ N) {U : Set E} (φ : E → M →ₗ[ℂ] N)
    (hφ : ∀ m j, DifferentiableOn ℂ (fun s ↦ bN.repr (φ s m) j) U) (y : ExteriorAlgebra ℂ M)
    (S : Finset J) : DifferentiableOn ℂ (fun s ↦ bN.ExteriorAlgebra.repr (map (φ s) y) S) U := by
  have := Fintype.ofFinite J
  induction y using ExteriorAlgebra.induction generalizing S with
  | algebraMap r =>
    simp only [AlgHom.commutes]
    exact differentiableOn_const _
  | ι m =>
    have h (s : E) : bN.ExteriorAlgebra.repr (map (φ s) (ι ℂ m)) S =
        ∑ j, bN.repr (φ s m) j * bN.ExteriorAlgebra.repr (ι ℂ (bN j)) S := by
      rw [map_apply_ι]
      conv_lhs => rw [← bN.sum_repr (φ s m)]
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
        smul_eq_mul]
    simp only [h]
    exact DifferentiableOn.fun_sum fun j _ ↦ (hφ m j).mul_const _
  | mul x y hx hy =>
    simp only [map_mul]
    exact differentiableOn_repr_mul bN hx hy S
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply]
    exact (hx S).add (hy S)

omit [Fintype I] [Fintype J] in
/-- **The coefficients of a holomorphically moving substitution of a holomorphically moving
element are holomorphic**: if the coordinates of `φ s` and the coefficients of `y s` are
differentiable on `U`, so are the coefficients of `map (φ s) (y s)`. -/
theorem differentiableOn_repr_map_of_differentiableOn [Finite I] [Finite J] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (b : Basis I ℂ M) (bN : Basis J ℂ N) {U : Set E}
    (φ : E → M →ₗ[ℂ] N) (hφ : ∀ m j, DifferentiableOn ℂ (fun s ↦ bN.repr (φ s m) j) U)
    {y : E → ExteriorAlgebra ℂ M}
    (hy : ∀ S, DifferentiableOn ℂ (fun s ↦ b.ExteriorAlgebra.repr (y s) S) U) (T : Finset J) :
    DifferentiableOn ℂ (fun s ↦ bN.ExteriorAlgebra.repr (map (φ s) (y s)) T) U := by
  have := Fintype.ofFinite I
  have h (s : E) : bN.ExteriorAlgebra.repr (map (φ s) (y s)) T =
      ∑ S, b.ExteriorAlgebra.repr (y s) S *
        bN.ExteriorAlgebra.repr (map (φ s) (b.ExteriorAlgebra S)) T := by
    conv_lhs => rw [← b.ExteriorAlgebra.sum_repr (y s)]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
  simp only [h]
  exact DifferentiableOn.fun_sum fun S _ ↦ (hy S).mul (differentiableOn_repr_map bN φ hφ _ T)

omit [Fintype I] [Fintype J] in
/-- **The coefficients of an affine substitution of a moving element are differentiable**: if the
coefficients of `y t` are differentiable on `U`, so are those of `map (φ₀ + t g) (y t)`. -/
theorem differentiableOn_repr_map_add_smul [Finite I] [Finite J] (b : Basis I ℂ M)
    (bN : Basis J ℂ N) (φ₀ g : M →ₗ[ℂ] N) {U : Set ℂ} {y : ℂ → ExteriorAlgebra ℂ M}
    (hy : ∀ S, DifferentiableOn ℂ (fun t ↦ b.ExteriorAlgebra.repr (y t) S) U) (T : Finset J) :
    DifferentiableOn ℂ (fun t ↦ bN.ExteriorAlgebra.repr (map (φ₀ + t • g) (y t)) T) U := by
  have := Fintype.ofFinite I
  have h (t : ℂ) : bN.ExteriorAlgebra.repr (map (φ₀ + t • g) (y t)) T =
      ∑ S, b.ExteriorAlgebra.repr (y t) S *
        bN.ExteriorAlgebra.repr (map (φ₀ + t • g) (b.ExteriorAlgebra S)) T := by
    conv_lhs => rw [← b.ExteriorAlgebra.sum_repr (y t)]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
  simp only [h]
  exact DifferentiableOn.fun_sum fun S _ ↦
    (hy S).mul (differentiable_repr_map_add_smul bN φ₀ g _ T).differentiableOn

variable (b : Basis I ℂ M) (bN : Basis J ℂ N) {w : I → ℝ} {w' : I ⊕ₗ J → ℝ}

/-- **The substitution bound for a shift by a field in a second factor**: with the generators of
`M × N` in the order old (`b`), fluctuation (`bN`), if
`w'_{inl i} + ‖t‖ ∑_j ‖(f (b i))_j‖ w'_{inr j} ≤ w i`, then
`‖map (ψ ↦ (ψ, t f ψ)) y‖' ≤ ‖y‖`. -/
theorem weightedCoeffNorm_map_inl_add_smul_inr_le (hw' : 0 ≤ w') (f : M →ₗ[ℂ] N) (t : ℂ)
    (hcol : ∀ i, w' (toLex (Sum.inl i)) +
      ‖t‖ * ∑ j, ‖bN.repr (f (b i)) j‖ * w' (toLex (Sum.inr j)) ≤ w i)
    (y : ExteriorAlgebra ℂ M) :
    weightedCoeffNorm ((b.prod bN).reindex toLex) w'
        (map (LinearMap.inl ℂ M N + t • (LinearMap.inr ℂ M N ∘ₗ f)) y) ≤
      weightedCoeffNorm b w y := by
  refine weightedCoeffNorm_map_le_of_sum_le hw' (fun i ↦ ?_) y
  refine le_trans (le_of_eq ?_) (hcol i)
  rw [← Equiv.sum_comp toLex, Fintype.sum_sum_type]
  simp only [Basis.repr_reindex_apply, Equiv.symm_apply_apply, Basis.prod_repr_inl,
    Basis.prod_repr_inr, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_zero, add_zero, zero_add, map_smul, Finsupp.smul_apply,
    smul_eq_mul, norm_mul, Basis.repr_self, mul_sum, mul_assoc]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    simp [hi'.symm]
  · simp

/-- **The difference of a shift by a small field** (NLM1 prop:rgnl-finite-bounds, the bound on
`G₄ + G₅`): if `w'_{inl i} + R ∑_j ‖(f (b i))_j‖ w'_{inr j} ≤ w i` with `R > 1`, then
`‖y(ψ + f ψ) - y(ψ)‖' ≤ 2 ‖y‖ / R`, where `y(ψ + f ψ) = map (ψ ↦ (ψ, f ψ)) y` and
`y(ψ) = map (ψ ↦ (ψ, 0)) y`. -/
theorem weightedCoeffNorm_map_inl_add_inr_sub_map_inl_le (hw' : 0 ≤ w') (f : M →ₗ[ℂ] N)
    {R : ℝ} (hR : 1 < R)
    (hcol : ∀ i, w' (toLex (Sum.inl i)) +
      R * ∑ j, ‖bN.repr (f (b i)) j‖ * w' (toLex (Sum.inr j)) ≤ w i)
    (y : ExteriorAlgebra ℂ M) :
    weightedCoeffNorm ((b.prod bN).reindex toLex) w'
        (map (LinearMap.inl ℂ M N + LinearMap.inr ℂ M N ∘ₗ f) y - map (LinearMap.inl ℂ M N) y) ≤
      2 * weightedCoeffNorm b w y / R := by
  set F : ℂ → ExteriorAlgebra ℂ (M × N) :=
    fun t ↦ map (LinearMap.inl ℂ M N + t • (LinearMap.inr ℂ M N ∘ₗ f)) y with hF
  have hK : ∀ t ∈ ball (0 : ℂ) R, weightedCoeffNorm ((b.prod bN).reindex toLex) w' (F t) ≤
      weightedCoeffNorm b w y := by
    intro t ht
    have htR : ‖t‖ ≤ R := (mem_ball_zero_iff.1 ht).le
    refine weightedCoeffNorm_map_inl_add_smul_inr_le b bN hw' f t (fun i ↦ ?_) y
    have hs : 0 ≤ ∑ j, ‖bN.repr (f (b i)) j‖ * w' (toLex (Sum.inr j)) :=
      sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (hw' _)
    nlinarith [hcol i, mul_le_mul_of_nonneg_right htR hs]
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by simpa using hR
  have h := weightedCoeffNorm_sub_le_of_differentiableOn ((b.prod bN).reindex toLex) hw'
    (F := F) (c := 0) (z := 1)
    (fun S ↦ (differentiable_repr_map_add_smul _ _ _ y S).differentiableOn) hK h1
  have e1 : F 1 = map (LinearMap.inl ℂ M N + LinearMap.inr ℂ M N ∘ₗ f) y := by
    simp [hF]
  have e0 : F 0 = map (LinearMap.inl ℂ M N) y := by
    simp [hF]
  rw [e1, e0, dist_zero_right, norm_one, mul_one] at h
  exact h

/-! ### The fluctuation-first order of `fieldGaussianIntegral` -/

section FluctuationFirst

variable (bW : Basis J ℂ N) (b : Basis I ℂ M) {w : I → ℝ} {w' : J ⊕ₗ I → ℝ}

theorem weightedCoeffNorm_ι_inr_basis (i : I) :
    weightedCoeffNorm ((bW.prod b).reindex toLex) w' (ι ℂ (LinearMap.inr ℂ N M (b i))) =
      w' (toLex (Sum.inr i)) := by
  have h := weightedCoeffNorm_ι_basis (b := (bW.prod b).reindex toLex) (w := w')
    (toLex (Sum.inr i))
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply] at h
  simpa using h

theorem weightedCoeffNorm_ι_inl_basis (j : J) :
    weightedCoeffNorm ((bW.prod b).reindex toLex) w' (ι ℂ (LinearMap.inl ℂ N M (bW j))) =
      w' (toLex (Sum.inl j)) := by
  have h := weightedCoeffNorm_ι_basis (b := (bW.prod b).reindex toLex) (w := w')
    (toLex (Sum.inl j))
  rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply] at h
  simpa using h

/-- **The substitution bound for the shift `ψ ↦ ψ + t W ψ`, fluctuation generators first** (the
order of `ExteriorAlgebra.WeightedEven.fieldGaussianIntegral`): if every old generator `b i` has
`w'_{inr i} + |t| ‖ι (f (b i))‖' ≤ w i`, then `‖y(ψ + t f ψ)‖' ≤ ‖y‖`. -/
theorem weightedCoeffNorm_map_inr_add_smul_inl_le (hw' : 0 ≤ w') (f : M →ₗ[ℂ] N) (t : ℂ)
    (hcol : ∀ i, w' (toLex (Sum.inr i)) + ‖t‖ * weightedCoeffNorm ((bW.prod b).reindex toLex) w'
      (ι ℂ (LinearMap.inl ℂ N M (f (b i)))) ≤ w i)
    (y : ExteriorAlgebra ℂ M) :
    weightedCoeffNorm ((bW.prod b).reindex toLex) w'
        (map (LinearMap.inr ℂ N M + t • (LinearMap.inl ℂ N M ∘ₗ f)) y) ≤
      weightedCoeffNorm b w y := by
  refine weightedCoeffNorm_map_le hw' (fun i ↦ ?_) y
  refine le_trans ?_ (hcol i)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
    map_add, map_smul]
  refine (weightedCoeffNorm_add_le hw' _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · exact weightedCoeffNorm_ι_inr_basis bW b i
  · exact weightedCoeffNorm_smul_le hw' _ _

/-- **The difference of the shift by a small field, fluctuation generators first**: if
`w'_{inr i} + R ‖ι (f (b i))‖' ≤ w i` with `R > 1`, then `‖y(ψ + f ψ) - y(ψ)‖' ≤ 2 ‖y‖ / R`. -/
theorem weightedCoeffNorm_map_inr_add_inl_sub_map_inr_le (hw' : 0 ≤ w') (f : M →ₗ[ℂ] N)
    {R : ℝ} (hR : 1 < R)
    (hcol : ∀ i, w' (toLex (Sum.inr i)) + R * weightedCoeffNorm ((bW.prod b).reindex toLex) w'
      (ι ℂ (LinearMap.inl ℂ N M (f (b i)))) ≤ w i)
    (y : ExteriorAlgebra ℂ M) :
    weightedCoeffNorm ((bW.prod b).reindex toLex) w'
        (map (LinearMap.inr ℂ N M + LinearMap.inl ℂ N M ∘ₗ f) y - map (LinearMap.inr ℂ N M) y) ≤
      2 * weightedCoeffNorm b w y / R := by
  set F : ℂ → ExteriorAlgebra ℂ (N × M) :=
    fun t ↦ map (LinearMap.inr ℂ N M + t • (LinearMap.inl ℂ N M ∘ₗ f)) y with hF
  have hK : ∀ t ∈ ball (0 : ℂ) R, weightedCoeffNorm ((bW.prod b).reindex toLex) w' (F t) ≤
      weightedCoeffNorm b w y := by
    intro t ht
    have htR : ‖t‖ ≤ R := (mem_ball_zero_iff.1 ht).le
    refine weightedCoeffNorm_map_inr_add_smul_inl_le bW b hw' f t (fun i ↦ ?_) y
    have hs := weightedCoeffNorm_nonneg (b := (bW.prod b).reindex toLex) hw'
      (ι ℂ (LinearMap.inl ℂ N M (f (b i))))
    nlinarith [hcol i, mul_le_mul_of_nonneg_right htR hs]
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by simpa using hR
  have h := weightedCoeffNorm_sub_le_of_differentiableOn ((bW.prod b).reindex toLex) hw'
    (F := F) (c := 0) (z := 1)
    (fun S ↦ (differentiable_repr_map_add_smul _ _ _ y S).differentiableOn) hK h1
  have e1 : F 1 = map (LinearMap.inr ℂ N M + LinearMap.inl ℂ N M ∘ₗ f) y := by
    simp [hF]
  have e0 : F 0 = map (LinearMap.inr ℂ N M) y := by
    simp [hF]
  rw [e1, e0, dist_zero_right, norm_one, mul_one] at h
  exact h

/-- **The contour difference of a shifted moving element** (NLM1 prop:rgnl-finite-bounds, the
bounds on `G₂`, `G₃`: `C_r F(X; ψ + t J Ψ)` with `F` moving along the contour): if the coefficients
of `y t` are differentiable on `|t| < R`, `R > 1`, with `‖y t‖ ≤ K` there, and
`w'_{inr i} + R ‖ι (f (b i))‖' ≤ w i`, then `‖y 1 (ψ + f ψ) - y 0 (ψ)‖' ≤ 2 K / R`. -/
theorem weightedCoeffNorm_map_inr_add_inl_sub_le_of_differentiableOn (hw' : 0 ≤ w')
    (f : M →ₗ[ℂ] N) {R K : ℝ} (hR : 1 < R)
    (hcol : ∀ i, w' (toLex (Sum.inr i)) + R * weightedCoeffNorm ((bW.prod b).reindex toLex) w'
      (ι ℂ (LinearMap.inl ℂ N M (f (b i)))) ≤ w i)
    {y : ℂ → ExteriorAlgebra ℂ M}
    (hy : ∀ S, DifferentiableOn ℂ (fun t ↦ b.ExteriorAlgebra.repr (y t) S) (ball 0 R))
    (hK : ∀ t ∈ ball (0 : ℂ) R, weightedCoeffNorm b w (y t) ≤ K) :
    weightedCoeffNorm ((bW.prod b).reindex toLex) w'
        (map (LinearMap.inr ℂ N M + LinearMap.inl ℂ N M ∘ₗ f) (y 1) -
          map (LinearMap.inr ℂ N M) (y 0)) ≤
      2 * K / R := by
  set F : ℂ → ExteriorAlgebra ℂ (N × M) :=
    fun t ↦ map (LinearMap.inr ℂ N M + t • (LinearMap.inl ℂ N M ∘ₗ f)) (y t) with hF
  have hK' : ∀ t ∈ ball (0 : ℂ) R, weightedCoeffNorm ((bW.prod b).reindex toLex) w' (F t) ≤
      K := by
    intro t ht
    have htR : ‖t‖ ≤ R := (mem_ball_zero_iff.1 ht).le
    refine (weightedCoeffNorm_map_inr_add_smul_inl_le bW b hw' f t (fun i ↦ ?_) (y t)).trans
      (hK t ht)
    have hs := weightedCoeffNorm_nonneg (b := (bW.prod b).reindex toLex) hw'
      (ι ℂ (LinearMap.inl ℂ N M (f (b i))))
    nlinarith [hcol i, mul_le_mul_of_nonneg_right htR hs]
  have h1 : (1 : ℂ) ∈ ball (0 : ℂ) R := by simpa using hR
  have h := weightedCoeffNorm_sub_le_of_differentiableOn ((bW.prod b).reindex toLex) hw'
    (F := F) (c := 0) (z := 1)
    (fun S ↦ differentiableOn_repr_map_add_smul b _ _ _ hy S) hK' h1
  have e1 : F 1 = map (LinearMap.inr ℂ N M + LinearMap.inl ℂ N M ∘ₗ f) (y 1) := by
    simp [hF]
  have e0 : F 0 = map (LinearMap.inr ℂ N M) (y 0) := by
    simp [hF]
  rw [e1, e0, dist_zero_right, norm_one, mul_one] at h
  exact h

end FluctuationFirst

/-! ### Fields given by substitution matrices -/

section PairMap

variable {κ V : Type*} [Fintype κ] [LinearOrder κ] [Fintype V] [LinearOrder V]
  {w' : (V ×ₗ Fin 2) ⊕ₗ (κ ×ₗ Fin 2) → ℝ}

omit [Fintype V] in
/-- **The substitution matrices enter linearly**: if the entries of `P s`, `Q s` are
differentiable on `U`, so are the coordinates of `pairMap (P s) (Q s) m`. -/
theorem differentiableOn_pairMap_apply [Finite V] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set E} {P Q : E → Matrix V κ ℂ}
    (hP : ∀ k i, DifferentiableOn ℂ (fun s ↦ P s k i) U)
    (hQ : ∀ k i, DifferentiableOn ℂ (fun s ↦ Q s k i) U) (m : κ ×ₗ Fin 2 → ℂ)
    (q : V ×ₗ Fin 2) : DifferentiableOn ℂ (fun s ↦ pairMap (P s) (Q s) m q) U := by
  have := Fintype.ofFinite V
  have h (s : E) : pairMap (P s) (Q s) m q =
      ∑ r, m r * pairMap (P s) (Q s) (Pi.single r 1) q := by
    conv_lhs => rw [show m = ∑ r, m r • Pi.single r (1 : ℂ) from by
      ext r'; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [h]
  refine DifferentiableOn.fun_sum fun r _ ↦ (differentiableOn_const _).mul ?_
  obtain ⟨⟨i, c⟩, rfl⟩ := toLex.surjective r
  obtain ⟨⟨k, c'⟩, rfl⟩ := toLex.surjective q
  have hc : c = (0 : Fin 2) ∨ c = 1 := by omega
  rcases hc with rfl | rfl
  · simp only [pairMap_single_zero, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact DifferentiableOn.fun_sum fun k' _ ↦ by
      split_ifs
      · exact hP k' i
      · exact differentiableOn_const _
  · simp only [pairMap_single_one, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact DifferentiableOn.fun_sum fun k' _ ↦ by
      split_ifs
      · exact hQ k' i
      · exact differentiableOn_const _

/-- **The generator image of a field `W` in the fluctuation generators**: the unbarred old
generator `ψ_i` goes to `∑_k W_{k i} W_k`, of norm at most `∑_k ‖W_{k i}‖ w'_{(k, 0)}`; the barred
one to `∑_k (W̄)_{k i} W̄_k`. -/
theorem weightedCoeffNorm_ι_inl_pairMap_le (hw' : 0 ≤ w') (W Wb : Matrix V κ ℂ)
    (q : κ ×ₗ Fin 2) :
    weightedCoeffNorm (((Pi.basisFun ℂ (V ×ₗ Fin 2)).prod (Pi.basisFun ℂ (κ ×ₗ Fin 2))).reindex
        toLex) w'
      (ι ℂ (LinearMap.inl ℂ (V ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ)
        (pairMap W Wb (Pi.basisFun ℂ (κ ×ₗ Fin 2) q)))) ≤
      ∑ k, ‖(if (ofLex q).2 = 0 then W else Wb) k (ofLex q).1‖ *
        w' (toLex (Sum.inl (toLex (k, (ofLex q).2)))) := by
  obtain ⟨⟨i, c⟩, rfl⟩ := toLex.surjective q
  have hc : c = (0 : Fin 2) ∨ c = 1 := by omega
  rw [Pi.basisFun_apply]
  rcases hc with rfl | rfl
  · rw [pairMap_single_zero, map_sum, map_sum]
    refine (weightedCoeffNorm_sum_le hw' _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [map_smul, map_smul]
    refine (weightedCoeffNorm_smul_le hw' _ _).trans (le_of_eq ?_)
    have h := weightedCoeffNorm_ι_inl_basis (Pi.basisFun ℂ (V ×ₗ Fin 2))
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (w' := w') (toLex (k, 0))
    rw [Pi.basisFun_apply, LinearMap.inl_apply] at h
    rw [LinearMap.inl_apply, h]
    simp
  · rw [pairMap_single_one, map_sum, map_sum]
    refine (weightedCoeffNorm_sum_le hw' _ _).trans (sum_le_sum fun k _ ↦ ?_)
    rw [map_smul, map_smul]
    refine (weightedCoeffNorm_smul_le hw' _ _).trans (le_of_eq ?_)
    have h := weightedCoeffNorm_ι_inl_basis (Pi.basisFun ℂ (V ×ₗ Fin 2))
      (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (w' := w') (toLex (k, 1))
    rw [Pi.basisFun_apply, LinearMap.inl_apply] at h
    rw [LinearMap.inl_apply, h]
    simp

/-- **The bound on `G_{≤3}^W` and `G₄ + G₅`** (NLM1 prop:rgnl-finite-bounds, second localization)
for the fields `W`, `W̄` of the old generators: with the fluctuation generators first and the
column bounds `w'_{old (i, c)} + R ∑_k ‖W^{(c)}_{k i}‖ w'_{fl (k, c)} ≤ w (i, c)`, `R > 1`,
* `‖y(ψ + t W ψ)‖' ≤ ‖y‖` for `|t| ≤ R` (at `t = 1` the bound on `G_{≤3}^W`), and
* `‖y(ψ + W ψ) - y(ψ)‖' ≤ 2 ‖y‖ / R` (the bound on `G₄ + G₅`). -/
theorem weightedCoeffNorm_map_shift_pairMap_le (hw' : 0 ≤ w') (W Wb : Matrix V κ ℂ)
    {w : κ ×ₗ Fin 2 → ℝ} {R : ℝ} (hR : 1 < R)
    (hcol : ∀ q : κ ×ₗ Fin 2, w' (toLex (Sum.inr q)) +
      R * ∑ k, ‖(if (ofLex q).2 = 0 then W else Wb) k (ofLex q).1‖ *
        w' (toLex (Sum.inl (toLex (k, (ofLex q).2)))) ≤ w q)
    (y : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) :
    (∀ t : ℂ, ‖t‖ ≤ R →
      weightedCoeffNorm (((Pi.basisFun ℂ (V ×ₗ Fin 2)).prod
          (Pi.basisFun ℂ (κ ×ₗ Fin 2))).reindex toLex) w'
        (map (LinearMap.inr ℂ _ _ + t • (LinearMap.inl ℂ _ _ ∘ₗ pairMap W Wb)) y) ≤
        weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w y) ∧
    weightedCoeffNorm (((Pi.basisFun ℂ (V ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (κ ×ₗ Fin 2))).reindex toLex) w'
      (map (LinearMap.inr ℂ _ _ + LinearMap.inl ℂ _ _ ∘ₗ pairMap W Wb) y -
        map (LinearMap.inr ℂ (V ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ)) y) ≤
      2 * weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w y / R := by
  have hR0 : 0 ≤ R := by linarith
  have hcol' : ∀ q, w' (toLex (Sum.inr q)) + R * weightedCoeffNorm
      (((Pi.basisFun ℂ (V ×ₗ Fin 2)).prod (Pi.basisFun ℂ (κ ×ₗ Fin 2))).reindex toLex) w'
      (ι ℂ (LinearMap.inl ℂ (V ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ)
        (pairMap W Wb (Pi.basisFun ℂ (κ ×ₗ Fin 2) q)))) ≤ w q := fun q ↦
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (weightedCoeffNorm_ι_inl_pairMap_le hw' W Wb q) hR0) _) (hcol q)
  refine ⟨fun t ht ↦ weightedCoeffNorm_map_inr_add_smul_inl_le _ _ hw' _ t (fun q ↦ ?_) y,
    weightedCoeffNorm_map_inr_add_inl_sub_map_inr_le _ _ hw' _ hR hcol' y⟩
  have hs := weightedCoeffNorm_nonneg (b := ((Pi.basisFun ℂ (V ×ₗ Fin 2)).prod
    (Pi.basisFun ℂ (κ ×ₗ Fin 2))).reindex toLex) hw'
    (ι ℂ (LinearMap.inl ℂ (V ×ₗ Fin 2 → ℂ) (κ ×ₗ Fin 2 → ℂ)
      (pairMap W Wb (Pi.basisFun ℂ (κ ×ₗ Fin 2) q))))
  nlinarith [hcol' q, mul_le_mul_of_nonneg_right ht hs]

end PairMap

end ExteriorAlgebra
