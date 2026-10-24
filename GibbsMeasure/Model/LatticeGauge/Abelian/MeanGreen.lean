/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanMinimizer
public import GibbsMeasure.Model.LatticeGauge.LocalGreen

/-!
# The block-mean Green function: normalisation and `L²` decay

On the fine torus `(ℤ/nN)^ι` with blocks of side `n`, the **normalised block-mean form**

  `meanForm n N ι w = ∇ᵀ∇ + w Q′ᵀQ′`

(`∇` the lattice gradient, `Q′ = torusSiteAverage n N` the block mean) is the operator
`-Δ + w Q′ᵀQ′` of the fine lattice in lattice units. With `w = a n^d / n²` it is the block-mean
form `blockMeanForm n N ι a = n² meanForm n N ι w` of the lattice of spacing `n⁻¹`
(`blockMeanForm_eq_smul_meanForm`), and the minimiser is `H = w (meanForm w)⁻¹ Q′ᵀ`
(`meanMinimizer_eq`).

* **The flat covariant block operator**: at the trivial gauge field, with one colour and all
  bonds, the covariant block operator of `LatticeGauge.LocalGreen` is the complexified block-mean
  form (`covariantBlockOperator_one_eq`): its covariant difference is the gradient
  (`covariantDiffMatrix_one_eq`) and its covariant block sum is `n^d Q′`
  (`torusBlockSumMatrix_one_eq`).
* **`L²` decay, uniformly in the block side, the torus and the coupling**
  (`exists_abs_dotProduct_inv_meanForm_mulVec_le`): for `0 < a₁ ≤ a₂` there are `C` and `ε₀ > 0`
  such that for `a ∈ [a₁, a₂]` and real `f`, `g` whose supports are at `ℓ¹` distance at least `D`,
  `|⟨g, (meanForm n N ι (a n^d / n²))⁻¹ f⟩| ≤ C n² e^{-ε₀ D / n} ‖g‖ ‖f‖`. This is
  T. Bałaban, CMP 89 (1983), Corollary 2.3 (2.30), at `U = 1`, from the Combes–Thomas estimate of
  `norm_star_dotProduct_inv_covariantBlockOperator_mulVec_le` and the lower bound
  `mul_re_dotProduct_le_re_dotProduct_covariantBlockOperator_mulVec`.
-/

@[expose] public section

open Finset Matrix Function Complex

namespace LatticeGauge.Abelian

section Normalisation

variable {n N : ℕ} [NeZero n] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (n N ι) in
/-- **The normalised block-mean form** `∇ᵀ∇ + w Q′ᵀQ′` on the fine torus, in lattice units. -/
noncomputable def meanForm (w : ℝ) : Matrix (ι → ZMod (n * N)) (ι → ZMod (n * N)) ℝ :=
  (LinearMap.toMatrix' (gradient (X := ι → ZMod (n * N)) (ι := ι) (Pi.single · 1)))ᵀ *
      LinearMap.toMatrix' (gradient (X := ι → ZMod (n * N)) (ι := ι) (Pi.single · 1)) +
    w • ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))ᵀ *
      LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))

/-- `B = n² (∇ᵀ∇ + (a n^d / n²) Q′ᵀQ′)`. -/
theorem blockMeanForm_eq_smul_meanForm (a : ℝ) :
    blockMeanForm n N ι a =
      ((n : ℝ) ^ 2) • meanForm n N ι (a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 2) := by
  have hn : ((n : ℝ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne n))
  rw [blockMeanForm, meanForm, smul_add, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, mul_div_cancel₀ _ hn, sq]

theorem posDef_meanForm {a : ℝ} (ha : 0 < a) :
    (meanForm n N ι (a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 2)).PosDef := by
  have hn : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.2 (NeZero.pos n)) 2
  have h := posDef_blockMeanForm (ℓ := n) (N := N) (ι := ι) ha
  rw [blockMeanForm_eq_smul_meanForm] at h
  have := h.smul (inv_pos.2 hn)
  rwa [smul_smul, inv_mul_cancel₀ hn.ne', one_smul] at this

/-- **The minimiser through the normalised form**: `H = w (meanForm w)⁻¹ Q′ᵀ`,
`w = a n^d / n²`. -/
theorem meanMinimizer_eq {a : ℝ} (ha : 0 < a) :
    meanMinimizer n N ι a = (a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 2) •
      ((meanForm n N ι (a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 2))⁻¹ *
        (LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))ᵀ) := by
  have hn : ((n : ℝ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne n))
  have hdet : IsUnit (meanForm n N ι (a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 2)).det :=
    (isUnit_iff_isUnit_det _).1 (posDef_meanForm ha).isUnit
  have hinv : (((n : ℝ) ^ 2) • meanForm n N ι (a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 2))⁻¹ =
      ((n : ℝ) ^ 2)⁻¹ • (meanForm n N ι (a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 2))⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn, one_smul,
      nonsing_inv_mul _ hdet]
  rw [meanMinimizer, blockMeanForm_eq_smul_meanForm, hinv, Matrix.smul_mul, smul_smul]
  congr 1

end Normalisation

/-! ### The flat covariant block operator -/

section Flat

variable {n N : ℕ} [NeZero n] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The entries of the block mean: `Q′(z, y) = n^{-d}` if `y` lies in the block `z`. -/
theorem toMatrix'_torusSiteAverage_apply (z : ι → ZMod N) (y : ι → ZMod (n * N)) :
    LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N) z y =
      if torusBlockIndex n N y = z then ((n : ℝ) ^ Fintype.card ι)⁻¹ else 0 := by
  have h := congrFun (transpose_toMatrix'_torusSiteAverage_mulVec (ℓ := n) (N := N) (ι := ι)
    (Pi.single z 1)) y
  rw [mulVec_single_one] at h
  simp only [col_apply, transpose_apply, Pi.single_apply] at h
  rw [h]
  split_ifs <;> simp

/-- The sites with the one-point colour fibre. -/
def siteUnitChart (X : Type*) : X ≃ X × Unit :=
  (Equiv.prodPUnit X).symm

variable (ι) in
/-- The links with the one-point colour fibre. -/
def linkUnitChart (X : Type*) : LatticeLink X ι ≃ (X × ι) × Unit :=
  LatticeLink.equivProd.trans (Equiv.prodPUnit (X × ι)).symm

omit [LinearOrder ι] in
/-- **The flat covariant difference is the gradient**, on every torus `(ℤ/M)^ι`. -/
theorem covariantDiffMatrix_one_eq [DecidableEq ι] {M : ℕ} [NeZero M] :
    covariantDiffMatrix (n := Unit) (Pi.single · 1) (fun (_ : ι → ZMod M) (_ : ι) ↦ True)
      (1 : LatticeLink (ι → ZMod M) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) =
      chartMatrix (linkUnitChart ι (ι → ZMod M)) (siteUnitChart (ι → ZMod M))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod M) (ι := ι) (Pi.single · 1))) := by
  ext b y
  obtain ⟨⟨x, μ⟩, ⟨⟩⟩ := b
  obtain ⟨y, ⟨⟩⟩ := y
  simp only [covariantDiffMatrix, of_apply, chartMatrix_apply, LinearMap.toMatrix'_apply,
    gradient_apply, linkUnitChart, siteUnitChart, Equiv.symm_symm, Equiv.prodPUnit_apply,
    Equiv.symm_trans_apply, LatticeLink.equivProd_symm_apply, LatticeLink.target, Pi.one_apply,
    Prod.mk.injEq, and_true]
  have e1 : (Pi.single y (1 : ℝ) : (ι → ZMod M) → ℝ) (x + Pi.single μ 1) =
      if y = x + Pi.single μ 1 then 1 else 0 := by
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  have e2 : (Pi.single y (1 : ℝ) : (ι → ZMod M) → ℝ) x = if y = x then 1 else 0 := by
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  simp only [↓reduceIte]
  rw [e1, e2]
  split_ifs <;> simp

/-- **The flat covariant block sum is `n^d` times the block mean**. -/
theorem torusBlockSumMatrix_one_eq (o : List ι) :
    torusBlockSumMatrix (n := Unit) n N o
      (1 : LatticeLink (ι → ZMod (n * N)) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) =
      (((n : ℝ) ^ Fintype.card ι : ℝ) : ℂ) •
        chartMatrix (siteUnitChart (ι → ZMod N)) (siteUnitChart (ι → ZMod (n * N)))
          (LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N)) := by
  have hn : ((n : ℝ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne n))
  ext b y
  obtain ⟨z, ⟨⟩⟩ := b
  obtain ⟨y, ⟨⟩⟩ := y
  rw [Matrix.smul_apply, chartMatrix_apply]
  simp only [torusBlockSumMatrix, of_apply, siteUnitChart, Equiv.symm_symm, Equiv.prodPUnit_apply,
    toMatrix'_torusSiteAverage_apply, torusBlockTransport, pathHolonomy_one]
  split_ifs with h
  · simp
  · simp

/-- **The flat covariant block operator is the complexified block-mean form**. -/
theorem covariantBlockOperator_one_eq (o : List ι) (a : ℝ) :
    covariantBlockOperator (n := Unit) (fun (_ : ι → ZMod (n * N)) (_ : ι) ↦ True) o
      (1 : LatticeLink (ι → ZMod (n * N)) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)) a =
      chartMatrix (siteUnitChart (ι → ZMod (n * N))) (siteUnitChart (ι → ZMod (n * N)))
        (blockMeanForm n N ι a) := by
  have hn : ((n : ℝ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne n))
  have hD : (chartMatrix (linkUnitChart ι (ι → ZMod (n * N))) (siteUnitChart (ι → ZMod (n * N)))
      (LinearMap.toMatrix' (gradient (X := ι → ZMod (n * N)) (ι := ι) (Pi.single · 1))))ᴴ *
      chartMatrix (linkUnitChart ι (ι → ZMod (n * N))) (siteUnitChart (ι → ZMod (n * N)))
        (LinearMap.toMatrix' (gradient (X := ι → ZMod (n * N)) (ι := ι) (Pi.single · 1))) =
      chartMatrix (siteUnitChart (ι → ZMod (n * N))) (siteUnitChart (ι → ZMod (n * N)))
        ((LinearMap.toMatrix' (gradient (X := ι → ZMod (n * N)) (ι := ι) (Pi.single · 1)))ᵀ *
          LinearMap.toMatrix' (gradient (X := ι → ZMod (n * N)) (ι := ι) (Pi.single · 1))) := by
    rw [← chartMatrix_transpose, ← chartMatrix_mul]
  have hS : (chartMatrix (siteUnitChart (ι → ZMod N)) (siteUnitChart (ι → ZMod (n * N)))
      (LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N)))ᴴ *
      chartMatrix (siteUnitChart (ι → ZMod N)) (siteUnitChart (ι → ZMod (n * N)))
        (LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N)) =
      chartMatrix (siteUnitChart (ι → ZMod (n * N))) (siteUnitChart (ι → ZMod (n * N)))
        ((LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N))ᵀ *
          LinearMap.toMatrix' (torusSiteAverage (ι := ι) n N)) := by
    rw [← chartMatrix_transpose, ← chartMatrix_mul]
  rw [covariantBlockOperator, covariantDiffMatrix_one_eq, torusBlockSumMatrix_one_eq,
    conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hD, hS, blockMeanForm,
    transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, chartMatrix_apply, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, Fintype.card_fun, Fintype.card_fin,
    Complex.real_smul]
  push_cast
  field_simp

end Flat

/-! ### `L²` decay -/

section Decay

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [LinearOrder ι] in
/-- The complex pairing of real vectors read on a chart is the real pairing. -/
theorem star_dotProduct_chartMatrix_mulVec_eq {α γ : Type*} [Fintype α] [Fintype γ] (e : α ≃ γ)
    (T : Matrix α α ℝ) (x y : α → ℝ) :
    star (fun j ↦ (x (e.symm j) : ℂ)) ⬝ᵥ (chartMatrix e e T *ᵥ fun j ↦ (y (e.symm j) : ℂ)) =
      ((x ⬝ᵥ (T *ᵥ y) : ℝ) : ℂ) := by
  have h : chartMatrix e e T *ᵥ (fun j ↦ (y (e.symm j) : ℂ)) =
      fun j ↦ ((T *ᵥ y) (e.symm j) : ℂ) := by
    funext j
    simp only [mulVec, dotProduct, chartMatrix_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    exact Fintype.sum_equiv e.symm _ _ fun k ↦ rfl
  rw [h]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  exact Fintype.sum_equiv e.symm _ _ fun k ↦ rfl

/-- The second-order Combes–Thomas error of the flat block operator vanishes at rate zero, so
it is below any positive level for some positive rate. -/
theorem exists_pos_combesThomasError_lt (d : ℕ) {a₂ c : ℝ} (hc : 0 < c) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ d * (1 + 1) ^ 2 * (ε₀ ^ 2 / 2 * Real.exp (ε₀ ^ 2 / 2)) +
      a₂ * (Real.cosh (d * ε₀) - 1) * 1 ^ 2 < c := by
  set F : ℝ → ℝ := fun ε ↦ d * (1 + 1) ^ 2 * (ε ^ 2 / 2 * Real.exp (ε ^ 2 / 2)) +
    a₂ * (Real.cosh (d * ε) - 1) * 1 ^ 2 with hF
  have hcont : Continuous F := by
    simp only [hF]
    fun_prop
  have h0 : F 0 = 0 := by simp [hF]
  have hev : ∀ᶠ ε in nhds (0 : ℝ), F ε < c := by
    have := hcont.continuousAt (x := 0)
    rw [ContinuousAt, h0] at this
    exact this (Iio_mem_nhds hc)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / 2, half_pos hδ, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  linarith

variable (ι) in
/-- **`L²` decay of the block-mean Green function, uniformly in the block side, the torus and the
coupling** (T. Bałaban, CMP 89 (1983), Corollary 2.3, at `U = 1`): for `0 < a₁` and `a₂` there are
`C` and `ε₀ > 0` such that for `a ∈ [a₁, a₂]`, every `n`, `N` and real `f`, `g` whose supports are
at `ℓ¹` distance at least `D`,
`|⟨g, (meanForm n N ι (a n^d / n²))⁻¹ f⟩| ≤ C n² e^{-ε₀ D / n} ‖g‖ ‖f‖`. -/
theorem exists_abs_dotProduct_inv_meanForm_mulVec_le [Nonempty ι] {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ a ∈ Set.Icc a₁ a₂, ∀ (n N : ℕ) [NeZero n] [NeZero N]
      (f g : (ι → ZMod (n * N)) → ℝ) (D : ℝ),
      (∀ x y, g x ≠ 0 → f y ≠ 0 → D ≤ torusDist x y) →
      |g ⬝ᵥ ((meanForm n N ι (a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 2))⁻¹ *ᵥ f)| ≤
        C * (n : ℝ) ^ 2 * Real.exp (-(ε₀ * (D / n))) *
          (Real.sqrt (g ⬝ᵥ g) * Real.sqrt (f ⬝ᵥ f)) := by
  set d : ℕ := Fintype.card ι with hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Fintype.card_pos
  set γ₁ : ℝ := min (2 / (d : ℝ)) a₁ / 2 with hγ₁
  have hγ₁0 : 0 < γ₁ := half_pos (lt_min (by positivity) ha₁)
  obtain ⟨ε₀, hε₀, hs⟩ := exists_pos_combesThomasError_lt d (a₂ := a₂) (half_pos hγ₁0)
  refine ⟨(γ₁ / 2)⁻¹, ε₀, hε₀, fun a ha n N _ _ f g D hD ↦ ?_⟩
  have ha0 : 0 ≤ a := ha₁.le.trans ha.1
  set e := siteUnitChart (ι → ZMod (n * N))
  set o : List ι := (Finset.univ : Finset ι).sort (· ≤ ·)
  have ho : o.Nodup := Finset.sort_nodup _ _
  have ho' : ∀ μ, μ ∈ o := fun μ ↦ (Finset.mem_sort _).2 (Finset.mem_univ μ)
  set U : LatticeLink (ι → ZMod (n * N)) ι →
    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit) := 1
  have hU : ∀ p : LatticePlaquette (ι → ZMod (n * N)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit) - 1‖ ≤ 0 := fun p ↦ by
    simp [U, plaquetteHolonomy, squareHolonomy]
  have hB := fun v ↦ mul_re_dotProduct_le_re_dotProduct_covariantBlockOperator_mulVec
    (L := n) (N := N) (S := fun _ _ ↦ True) (fun _ _ _ ↦ trivial) ho ho' hU le_rfl
    (θ := 1 / 2) (by norm_num) (by norm_num) ha0 v
  have hγa : γ₁ ≤ (1 - 1 / 2) * min (2 / (d : ℝ)) a -
      ((1 / 2 : ℝ)⁻¹ - 1) * (d : ℝ) ^ 3 * ((n : ℝ) ^ 2 * 0) ^ 2 := by
    have := min_le_min_left (2 / (d : ℝ)) ha.1
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, hγ₁]
    linarith
  have hs' : (d : ℝ) * (Fintype.card Unit + 1) ^ 2 * (ε₀ ^ 2 / 2 * Real.exp (ε₀ ^ 2 / 2)) +
      a * (Real.cosh (d * ε₀) - 1) * Fintype.card Unit ^ 2 ≤ γ₁ / 2 := by
    have hcosh : 0 ≤ Real.cosh (d * ε₀) - 1 := by linarith [Real.one_le_cosh (d * ε₀)]
    have := mul_le_mul_of_nonneg_right ha.2 hcosh
    simp only [Fintype.card_unit, Nat.cast_one]
    nlinarith
  set f' : (ι → ZMod (n * N)) × Unit → ℂ := fun j ↦ (f (e.symm j) : ℂ)
  set g' : (ι → ZMod (n * N)) × Unit → ℂ := fun j ↦ (g (e.symm j) : ℂ)
  have hD' : ∀ p q, g' p ≠ 0 → f' q ≠ 0 → D ≤ torusDist p.1 q.1 := fun p q hp hq ↦
    hD p.1 q.1 (fun h ↦ hp (by simp [g', e, siteUnitChart, h]))
      (fun h ↦ hq (by simp [f', e, siteUnitChart, h]))
  have hre : ∀ v : (ι → ZMod (n * N)) × Unit → ℂ, 0 ≤ RCLike.re (star v ⬝ᵥ v) := fun v ↦ by
    rw [dotProduct, map_sum]
    refine sum_nonneg fun i _ ↦ ?_
    simp only [Pi.star_apply, RCLike.star_def, RCLike.re_to_complex, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
  have hB' : ∀ v, γ₁ * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ
      (covariantBlockOperator (L := n) (N := N) (fun _ _ ↦ True) o U a *ᵥ v)) := fun v ↦
    (mul_le_mul_of_nonneg_right hγa (hre v)).trans (hB v)
  have ht : (d : ℝ) * (Fintype.card Unit + 1) ^ 2 * (ε₀ ^ 2 / 2 * Real.exp (ε₀ ^ 2 / 2)) +
      a * (Real.cosh (d * ε₀) - 1) * Fintype.card Unit ^ 2 < γ₁ + RCLike.re (0 : ℂ) := by
    rw [map_zero, add_zero]
    linarith
  have key := norm_star_dotProduct_inv_covariantBlockOperator_mulVec_le
    (L := n) (N := N) (fun _ _ ↦ True) o U ha0 hB' hε₀.le ht (f := f') (g := g') hD'
  have hdetB : IsUnit (blockMeanForm n N ι a).det :=
    (isUnit_iff_isUnit_det _).1 (posDef_blockMeanForm (ℓ := n) (N := N) (ι := ι)
      (ha₁.trans_le ha.1)).isUnit
  have hop : covariantBlockOperator (L := n) (N := N) (fun _ _ ↦ True) o U a + (0 : ℂ) • 1 =
      chartMatrix e e (blockMeanForm n N ι a) := by
    rw [zero_smul, add_zero]
    exact covariantBlockOperator_one_eq o a
  rw [hop, ← chartMatrix_inv e _ hdetB, star_dotProduct_chartMatrix_mulVec_eq, Complex.norm_real,
    Real.norm_eq_abs] at key
  have hgg : RCLike.re (star g' ⬝ᵥ g') = g ⬝ᵥ g := by
    have := star_dotProduct_chartMatrix_mulVec_eq e 1 g g
    rw [chartMatrix_one, one_mulVec, one_mulVec] at this
    rw [this, RCLike.re_to_complex, Complex.ofReal_re]
  have hff : RCLike.re (star f' ⬝ᵥ f') = f ⬝ᵥ f := by
    have := star_dotProduct_chartMatrix_mulVec_eq e 1 f f
    rw [chartMatrix_one, one_mulVec, one_mulVec] at this
    rw [this, RCLike.re_to_complex, Complex.ofReal_re]
  rw [hgg, hff, map_zero, add_zero] at key
  -- `meanForm⁻¹ = n² B⁻¹`
  have hn : ((n : ℝ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne n))
  have hdetM : IsUnit (meanForm n N ι (a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 2)).det :=
    (isUnit_iff_isUnit_det _).1 (posDef_meanForm (ha₁.trans_le ha.1)).isUnit
  have hinv : (meanForm n N ι (a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 2))⁻¹ =
      ((n : ℝ) ^ 2) • (blockMeanForm n N ι a)⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [blockMeanForm_eq_smul_meanForm, Matrix.smul_mul]
    have h1 : (((n : ℝ) ^ 2) • meanForm n N ι (a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 2))⁻¹ =
        ((n : ℝ) ^ 2)⁻¹ • (meanForm n N ι (a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 2))⁻¹ := by
      refine inv_eq_left_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hn, one_smul,
        nonsing_inv_mul _ hdetM]
    rw [h1, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hn, one_smul, nonsing_inv_mul _ hdetM]
  have hgap : γ₁ / 2 ≤ γ₁ - ((d : ℝ) * (Fintype.card Unit + 1) ^ 2 *
      (ε₀ ^ 2 / 2 * Real.exp (ε₀ ^ 2 / 2)) +
        a * (Real.cosh (d * ε₀) - 1) * Fintype.card Unit ^ 2) := by linarith
  have hC : (γ₁ - ((d : ℝ) * (Fintype.card Unit + 1) ^ 2 * (ε₀ ^ 2 / 2 *
      Real.exp (ε₀ ^ 2 / 2)) + a * (Real.cosh (d * ε₀) - 1) * Fintype.card Unit ^ 2))⁻¹ ≤
      (γ₁ / 2)⁻¹ := inv_anti₀ (by positivity) hgap
  rw [hinv, smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul,
    abs_of_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos n)) 2)]
  have hpos : 0 ≤ Real.exp (-(ε₀ * (D / n))) * (Real.sqrt (g ⬝ᵥ g) * Real.sqrt (f ⬝ᵥ f)) := by
    positivity
  calc (n : ℝ) ^ 2 * |g ⬝ᵥ ((blockMeanForm n N ι a)⁻¹ *ᵥ f)|
      ≤ (n : ℝ) ^ 2 * ((γ₁ / 2)⁻¹ * Real.exp (-(ε₀ * (D / n))) *
          (Real.sqrt (g ⬝ᵥ g) * Real.sqrt (f ⬝ᵥ f))) := by
        gcongr
        refine key.trans ?_
        rw [mul_assoc, mul_assoc (γ₁ / 2)⁻¹]
        exact mul_le_mul_of_nonneg_right hC hpos
    _ = _ := by ring

end Decay

end LatticeGauge.Abelian
