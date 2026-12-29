/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanGreen
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCompose
public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauDecay
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakened
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.AverageComposition

/-!
# The scale decomposition of the block-mean Green function

On the fine torus `(ℤ/LbN)^ι`, the Green function of blocks of side `L b` with coupling `a`
splits into the Green function of blocks of side `b` with the same coupling and a smooth part at
the scale `b` (`inv_meanForm_mul_eq`):

  `G_{Lb} = G_b + H_b C H_bᵀ`,

`H_b = meanMinimizer b (L N) ι a` the block-mean minimiser of side `b`, `C` the covariance of the
intermediate field on `(ℤ/LN)^ι` (`meanStepCovariance`), when the step from `b` to `L b` is made
with the coupling `α = a L² / (L² - 1)` (the fixed point of `a ↦ α a / (a + α L^{-2})`, so that
the coupling stays `a` at every scale). This is the free flow of the block-spin renormalisation
group (J. Dimock, *The renormalization group according to Balaban I*, Rev. Math. Phys. 25 (2013),
(373)), from `Matrix.inv_add_smul_transpose_mul_comp_eq`.

* **Transport**: `siteCast` reads a site of `(ℤ/M)^ι` in `(ℤ/M')^ι` for `M = M'`; it preserves
  `torusDist` and the lattice Laplacian (`torusDist_siteCast`,
  `gradientGram_submatrix_siteCast`).
* **The averages**: `Q′_L Q′_L ᵀ = L^{-d}` (`meanMatrix_mul_transpose`), and the block mean of
  side `b` read on `(ℤ/LbN)^ι` composed with the block mean of side `L` is the block mean of side
  `L b` (`meanMatrix_mul_stepMatrix`).
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge.Abelian

section Transport

variable {ι : Type*}

/-- **Reading a site of `(ℤ/M)^ι` in `(ℤ/M')^ι`**, for `M = M'`. -/
def siteCast {M M' : ℕ} (h : M = M') : (ι → ZMod M) ≃ (ι → ZMod M') :=
  Equiv.piCongrRight fun _ ↦ (ZMod.ringEquivCongr h).toEquiv

theorem siteCast_rfl {M : ℕ} (x : ι → ZMod M) : siteCast rfl x = x := by
  funext σ
  simp [siteCast]

theorem siteTransport_apply_siteCast {M M' : ℕ} (h : M = M') (χ : (ι → ZMod M) → ℝ)
    (x : ι → ZMod M) : siteTransport h χ (siteCast h x) = χ x := by
  subst h
  rw [siteTransport_self, siteCast_rfl]

variable [Fintype ι]

theorem torusDist_siteCast {M M' : ℕ} (h : M = M') (x y : ι → ZMod M) :
    torusDist (siteCast h x) (siteCast h y) = torusDist x y := by
  subst h
  rw [siteCast_rfl, siteCast_rfl]

variable [LinearOrder ι]

theorem gradientGram_submatrix_siteCast {M M' : ℕ} [NeZero M] [NeZero M'] (h : M = M') :
    ((LinearMap.toMatrix' (gradient (X := ι → ZMod M') (ι := ι) (Pi.single · 1)))ᵀ *
        LinearMap.toMatrix' (gradient (X := ι → ZMod M') (ι := ι) (Pi.single · 1))).submatrix
          (siteCast h) (siteCast h) =
      (LinearMap.toMatrix' (gradient (X := ι → ZMod M) (ι := ι) (Pi.single · 1)))ᵀ *
        LinearMap.toMatrix' (gradient (X := ι → ZMod M) (ι := ι) (Pi.single · 1)) := by
  subst h
  ext x y
  simp [siteCast_rfl]

end Transport

section Averages

variable {L b N : ℕ} [NeZero L] [NeZero b] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (L N ι) in
/-- The block mean of side `L` from `(ℤ/LN)^ι` to `(ℤ/N)^ι` as a matrix. -/
noncomputable abbrev meanMatrix : Matrix (ι → ZMod N) (ι → ZMod (L * N)) ℝ :=
  LinearMap.toMatrix' (torusSiteAverage (ι := ι) L N)

variable (L b N ι) in
/-- **The block mean of side `b` read on `(ℤ/LbN)^ι`**, from `(ℤ/LbN)^ι` to `(ℤ/LN)^ι`. -/
noncomputable def stepMatrix : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * b * N)) ℝ :=
  (meanMatrix b (L * N) ι).submatrix id (siteCast (by ring : L * b * N = b * (L * N)))

/-- `Q′ Q′ᵀ = L^{-d}`: the rows of the block mean are orthogonal, of squared norm `L^{-d}`. -/
theorem meanMatrix_mul_transpose :
    meanMatrix L N ι * (meanMatrix L N ι)ᵀ = ((L : ℝ) ^ Fintype.card ι)⁻¹ • 1 := by
  have hL : ((L : ℝ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hv : ∀ ψ : (ι → ZMod N) → ℝ, (meanMatrix L N ι * (meanMatrix L N ι)ᵀ) *ᵥ ψ =
      ((L : ℝ) ^ Fintype.card ι)⁻¹ • ψ := by
    intro ψ
    rw [← mulVec_mulVec, transpose_toMatrix'_torusSiteAverage_mulVec, LinearMap.toMatrix'_mulVec]
    funext z
    rw [torusSiteAverage_apply, Pi.smul_apply, smul_eq_mul]
    have h : ∀ r ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        (((L : ℝ) ^ Fintype.card ι)⁻¹ * ψ (torusBlockIndex L N
          (torusBlockCenter L N z + ∑ ν, r ν • Pi.single ν 1))) =
        ((L : ℝ) ^ Fintype.card ι)⁻¹ * (((L : ℝ) ^ Fintype.card ι)⁻¹ * ψ z) := by
      intro r hr
      rw [sum_zsmul_single_one,
        (torusBlockIndex_torusBlockOffset_torusBlockCenter_add z (mem_blockOffsets.1 hr)).1]
    rw [sum_congr rfl h, sum_blockOffsets_inv_pow]
  ext z z'
  rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have := congrFun (hv (Pi.single z' 1)) z
  rw [mulVec_single_one, col_apply] at this
  rw [this, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **The step matrix reads the block mean of side `b`**: `stepMatrix = toMatrix' (Q′_b ∘ T)`,
`T` the relabelling of the torus. -/
theorem stepMatrix_eq :
    stepMatrix L b N ι = LinearMap.toMatrix' (torusSiteAverage (ι := ι) b (L * N) ∘ₗ
      (siteTransport (ι := ι) (by ring : L * b * N = b * (L * N))).toLinearMap) := by
  ext y x
  rw [stepMatrix, submatrix_apply, id, meanMatrix, LinearMap.toMatrix'_apply,
    LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have : (Pi.single (siteCast (by ring : L * b * N = b * (L * N)) x) (1 : ℝ) :
      (ι → ZMod (b * (L * N))) → ℝ) =
      siteTransport (ι := ι) (by ring : L * b * N = b * (L * N)) (Pi.single x 1) := by
    funext x'
    obtain ⟨x'', rfl⟩ := (siteCast (ι := ι) (by ring : L * b * N = b * (L * N))).surjective x'
    rw [siteTransport_apply_siteCast]
    simp only [Pi.single_apply, (siteCast (ι := ι) _).injective.eq_iff]
  rw [this]

/-- **The block means compose**: `Q′_L (Q′_b ∘ T) = Q′_{Lb}`. -/
theorem meanMatrix_mul_stepMatrix :
    meanMatrix L N ι * stepMatrix L b N ι = meanMatrix (L * b) N ι := by
  rw [stepMatrix_eq, meanMatrix, meanMatrix, ← LinearMap.toMatrix'_comp]
  congr 1
  refine LinearMap.ext fun χ ↦ ?_
  exact torusSiteAverage_torusSiteAverage_of_pos (NeZero.pos L) (NeZero.pos b) χ

end Averages

/-! ### The decomposition -/

section Decomposition

variable {L b N : ℕ} [NeZero L] [NeZero b] [NeZero N] {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The normalised weight `a n^d / n²` of blocks of side `n`. -/
noncomputable abbrev meanWeight (ι : Type*) [Fintype ι] (a : ℝ) (n : ℕ) : ℝ :=
  a * (n : ℝ) ^ Fintype.card ι / (n : ℝ) ^ 2

/-- **The step coupling** `α = a L² / (L² - 1)`: blocking by `L` with coupling `α` keeps the
coupling `a`, `α a / (a + α L^{-2}) = a`. -/
noncomputable def stepCoupling (L : ℕ) (a : ℝ) : ℝ := a * (L : ℝ) ^ 2 / ((L : ℝ) ^ 2 - 1)

theorem stepCoupling_pos {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) : 0 < stepCoupling L a := by
  have : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have h : (2 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  unfold stepCoupling
  apply div_pos (by positivity)
  linarith

omit [LinearOrder ι] in
/-- The composite weight: `w_{Lb} (w_b + α w_{Lb} L^{-d}) = w_b α w_{Lb}`. -/
theorem meanWeight_mul_add {L : ℕ} (hL : 2 ≤ L) (b : ℕ) [NeZero b] (a : ℝ) :
    meanWeight ι a (L * b) * (meanWeight ι a b + stepCoupling L a * (L * b : ℕ) ^ Fintype.card ι /
      ((L * b : ℕ) : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹) =
      meanWeight ι a b * (stepCoupling L a * (L * b : ℕ) ^ Fintype.card ι /
        ((L * b : ℕ) : ℝ) ^ 2) := by
  have hL0 : (L : ℝ) ≠ 0 := by have : (2 : ℝ) ≤ L := by exact_mod_cast hL
                               linarith
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne b)
  have hL1 : (L : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by
      have h : (2 : ℝ) ≤ L := by exact_mod_cast hL
      nlinarith
    linarith
  simp only [meanWeight, stepCoupling]
  push_cast
  rw [mul_pow]
  field_simp
  ring

variable (L b N ι) in
/-- **The form of the intermediate field** on `(ℤ/LN)^ι`:
`S = w_b - w_b² Q′_b G_b Q′_bᵀ + α w_{Lb} Q′_Lᵀ Q′_L`, `G_b = (meanForm b (L N) ι w_b)⁻¹`. -/
noncomputable def meanStepForm (a : ℝ) : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ :=
  meanWeight ι a b • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) -
    meanWeight ι a b ^ 2 • (meanMatrix b (L * N) ι * (meanForm b (L * N) ι (meanWeight ι a b))⁻¹ *
      (meanMatrix b (L * N) ι)ᵀ) +
    (stepCoupling L a * (L * b : ℕ) ^ Fintype.card ι / ((L * b : ℕ) : ℝ) ^ 2) •
      ((meanMatrix L N ι)ᵀ * meanMatrix L N ι)

variable (L b N ι) in
/-- **The covariance of the intermediate field** `C = S⁻¹`. -/
noncomputable def meanStepCovariance (a : ℝ) : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ :=
  (meanStepForm L b N ι a)⁻¹

/-- The relabelled sites of the fine torus. -/
abbrev fineCast (L b N : ℕ) : (ι → ZMod (L * b * N)) ≃ (ι → ZMod (b * (L * N))) :=
  siteCast (by ring : L * b * N = b * (L * N))

/-- The normalised block-mean form of side `b`, relabelled. -/
theorem meanForm_submatrix_fineCast (w : ℝ) :
    (meanForm b (L * N) ι w).submatrix (fineCast L b N) (fineCast L b N) =
      (LinearMap.toMatrix' (gradient (X := ι → ZMod (L * b * N)) (ι := ι) (Pi.single · 1)))ᵀ *
        LinearMap.toMatrix' (gradient (X := ι → ZMod (L * b * N)) (ι := ι) (Pi.single · 1)) +
      w • ((stepMatrix L b N ι)ᵀ * stepMatrix L b N ι) := by
  ext x y
  have hg := congrFun (congrFun (gradientGram_submatrix_siteCast (ι := ι)
    (by ring : L * b * N = b * (L * N))) x) y
  simp only [submatrix_apply] at hg
  simp only [meanForm, submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hg]
  rfl

/-- `B = w₁ + w₂ Q′_Lᵀ Q′_L` is positive definite. -/
theorem posDef_meanStepBlock {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 ≤ w₂) :
    (w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) +
      w₂ • ((meanMatrix L N ι)ᵀ * meanMatrix L N ι)).PosDef := by
  refine (PosDef.one.smul hw₁).add_posSemidef ?_
  refine PosSemidef.smul ?_ hw₂
  have := posSemidef_conjTranspose_mul_self (meanMatrix L N ι)
  rwa [conjTranspose_eq_transpose_of_trivial] at this

/-- **The scale decomposition of the block-mean Green function** (constant coupling `a`, step
coupling `α = a L² / (L² - 1)`, `L ≥ 2`): on `(ℤ/LbN)^ι`,
`(meanForm (L b) N ι w_{Lb})⁻¹ = G_b + H_b C H_bᵀ`, `G_b = (meanForm b (L N) ι w_b)⁻¹` and
`H_b = meanMinimizer b (L N) ι a` read on the relabelled torus, `C = meanStepCovariance`. -/
theorem inv_meanForm_mul_eq (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    (meanForm (L * b) N ι (meanWeight ι a (L * b)))⁻¹ =
      ((meanForm b (L * N) ι (meanWeight ι a b))⁻¹).submatrix (fineCast L b N) (fineCast L b N) +
        (meanMinimizer b (L * N) ι a).submatrix (fineCast L b N) id *
          meanStepCovariance L b N ι a *
            ((meanMinimizer b (L * N) ι a).submatrix (fineCast L b N) id)ᵀ := by
  set e := fineCast (ι := ι) L b N
  set A := (LinearMap.toMatrix' (gradient (X := ι → ZMod (L * b * N)) (ι := ι)
    (Pi.single · 1)))ᵀ * LinearMap.toMatrix' (gradient (X := ι → ZMod (L * b * N)) (ι := ι)
      (Pi.single · 1)) with hA
  set Q₁ := stepMatrix L b N ι with hQ₁
  set Q₂ := meanMatrix L N ι with hQ₂
  set w₁ := meanWeight ι a b with hw₁
  set w₂ := stepCoupling L a * (L * b : ℕ) ^ Fintype.card ι / ((L * b : ℕ) : ℝ) ^ 2 with hw₂
  set w := meanWeight ι a (L * b) with hw
  have hw₁0 : 0 < w₁ := by
    simp only [hw₁, meanWeight]
    have := Nat.cast_pos (α := ℝ) |>.2 (NeZero.pos b)
    positivity
  have hw₂0 : 0 ≤ w₂ := by
    simp only [hw₂]
    have := stepCoupling_pos hL ha
    positivity
  have hX : A + w₁ • (Q₁ᵀ * Q₁) = (meanForm b (L * N) ι w₁).submatrix e e :=
    (meanForm_submatrix_fineCast w₁).symm
  have hXpd : (meanForm b (L * N) ι w₁).PosDef := posDef_meanForm ha
  have hXu : IsUnit (A + w₁ • (Q₁ᵀ * Q₁)).det := by
    rw [hX, det_submatrix_equiv_self]
    exact (isUnit_iff_isUnit_det _).1 hXpd.isUnit
  have hM : meanForm (L * b) N ι w = A + w • ((Q₂ * Q₁)ᵀ * (Q₂ * Q₁)) := by
    rw [hQ₂, hQ₁, meanMatrix_mul_stepMatrix, meanForm]
  have hMu : IsUnit (A + w • ((Q₂ * Q₁)ᵀ * (Q₂ * Q₁))).det := by
    rw [← hM]
    exact (isUnit_iff_isUnit_det _).1 (posDef_meanForm ha).isUnit
  have hQ : Q₂ * Q₂ᵀ = ((L : ℝ) ^ Fintype.card ι)⁻¹ • 1 := meanMatrix_mul_transpose
  have hcomp : w * (w₁ + w₂ * ((L : ℝ) ^ Fintype.card ι)⁻¹) = w₁ * w₂ :=
    meanWeight_mul_add hL b a
  have hBu : IsUnit (w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) +
      w₂ • (Q₂ᵀ * Q₂)).det :=
    (isUnit_iff_isUnit_det _).1 (posDef_meanStepBlock hw₁0 hw₂0).isUnit
  have hSu' := isUnit_det_sub_mul_inv_mul_transpose A Q₁ Q₂ hQ hcomp hXu hBu hMu
  -- the intermediate form read on the relabelled torus
  have hR : Q₁ * (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ * Q₁ᵀ = meanMatrix b (L * N) ι *
      (meanForm b (L * N) ι w₁)⁻¹ * (meanMatrix b (L * N) ι)ᵀ := by
    rw [hX, inv_submatrix_equiv, hQ₁, stepMatrix, transpose_submatrix, submatrix_mul_equiv,
      submatrix_mul_equiv, submatrix_id_id]
  have hS : w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) -
      w₁ ^ 2 • (Q₁ * (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ * Q₁ᵀ) + w₂ • (Q₂ᵀ * Q₂) =
      meanStepForm L b N ι a := by
    rw [hR, meanStepForm]
  have hSu : IsUnit (w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) -
      w₁ ^ 2 • (Q₁ * (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ * Q₁ᵀ) + w₂ • (Q₂ᵀ * Q₂)).det := by
    have : w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) -
        w₁ ^ 2 • (Q₁ * (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ * Q₁ᵀ) + w₂ • (Q₂ᵀ * Q₂) =
        w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) + w₂ • (Q₂ᵀ * Q₂) -
          w₁ ^ 2 • (Q₁ * (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ * Q₁ᵀ) := by abel
    rw [this]
    exact hSu'
  have hc := inv_add_smul_transpose_mul_comp_eq A Q₁ Q₂ hQ hcomp hXu hSu
  rw [hS] at hc
  have hH : (meanMinimizer b (L * N) ι a).submatrix e id =
      w₁ • ((A + w₁ • (Q₁ᵀ * Q₁))⁻¹ * Q₁ᵀ) := by
    rw [meanMinimizer_eq ha, hX, inv_submatrix_equiv, hQ₁, stepMatrix, transpose_submatrix,
      submatrix_mul_equiv, submatrix_smul]
    rfl
  have hsymm : ((A + w₁ • (Q₁ᵀ * Q₁))⁻¹)ᵀ = (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ := by
    rw [hX, inv_submatrix_equiv, transpose_submatrix]
    exact congrArg (fun T ↦ T.submatrix e e) (PosDef.isSymm_inv hXpd)
  have hXinv : (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ = ((meanForm b (L * N) ι w₁)⁻¹).submatrix e e := by
    rw [hX, inv_submatrix_equiv]
  rw [hM, hc, hH, transpose_smul, transpose_mul, transpose_transpose, hsymm, ← hXinv,
    meanStepCovariance]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Matrix.mul_assoc]

/-- **The intermediate covariance through the composite propagator**:
`C = Aᵢ + w_b² Aᵢ Q₁ G_{Lb} Q₁ᵀ Aᵢ`, `Aᵢ = (w_b + α w_{Lb} Q′_Lᵀ Q′_L)⁻¹`,
`G_{Lb} = (meanForm (L b) N ι w_{Lb})⁻¹`, `Q₁ = stepMatrix`. -/
theorem meanStepCovariance_eq (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    meanStepCovariance L b N ι a =
      (meanWeight ι a b • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) +
        (stepCoupling L a * (L * b : ℕ) ^ Fintype.card ι / ((L * b : ℕ) : ℝ) ^ 2) •
          ((meanMatrix L N ι)ᵀ * meanMatrix L N ι))⁻¹ +
      meanWeight ι a b ^ 2 • ((meanWeight ι a b • (1 : Matrix (ι → ZMod (L * N))
        (ι → ZMod (L * N)) ℝ) + (stepCoupling L a * (L * b : ℕ) ^ Fintype.card ι /
          ((L * b : ℕ) : ℝ) ^ 2) • ((meanMatrix L N ι)ᵀ * meanMatrix L N ι))⁻¹ *
        stepMatrix L b N ι * (meanForm (L * b) N ι (meanWeight ι a (L * b)))⁻¹ *
          (stepMatrix L b N ι)ᵀ * (meanWeight ι a b • (1 : Matrix (ι → ZMod (L * N))
            (ι → ZMod (L * N)) ℝ) + (stepCoupling L a * (L * b : ℕ) ^ Fintype.card ι /
              ((L * b : ℕ) : ℝ) ^ 2) • ((meanMatrix L N ι)ᵀ * meanMatrix L N ι))⁻¹) := by
  set e := fineCast (ι := ι) L b N
  set A := (LinearMap.toMatrix' (gradient (X := ι → ZMod (L * b * N)) (ι := ι)
    (Pi.single · 1)))ᵀ * LinearMap.toMatrix' (gradient (X := ι → ZMod (L * b * N)) (ι := ι)
      (Pi.single · 1)) with hA
  set Q₁ := stepMatrix L b N ι with hQ₁
  set Q₂ := meanMatrix L N ι with hQ₂
  set w₁ := meanWeight ι a b with hw₁
  set w₂ := stepCoupling L a * (L * b : ℕ) ^ Fintype.card ι / ((L * b : ℕ) : ℝ) ^ 2 with hw₂
  set w := meanWeight ι a (L * b) with hw
  have hw₁0 : 0 < w₁ := by
    simp only [hw₁, meanWeight]
    have := Nat.cast_pos (α := ℝ) |>.2 (NeZero.pos b)
    positivity
  have hw₂0 : 0 ≤ w₂ := by
    simp only [hw₂]
    have := stepCoupling_pos hL ha
    positivity
  have hX : A + w₁ • (Q₁ᵀ * Q₁) = (meanForm b (L * N) ι w₁).submatrix e e :=
    (meanForm_submatrix_fineCast w₁).symm
  have hXu : IsUnit (A + w₁ • (Q₁ᵀ * Q₁)).det := by
    rw [hX, det_submatrix_equiv_self]
    exact (isUnit_iff_isUnit_det _).1 (posDef_meanForm ha).isUnit
  have hM : meanForm (L * b) N ι w = A + w • ((Q₂ * Q₁)ᵀ * (Q₂ * Q₁)) := by
    rw [hQ₂, hQ₁, meanMatrix_mul_stepMatrix, meanForm]
  have hMu : IsUnit (A + w • ((Q₂ * Q₁)ᵀ * (Q₂ * Q₁))).det := by
    rw [← hM]
    exact (isUnit_iff_isUnit_det _).1 (posDef_meanForm ha).isUnit
  have hQ : Q₂ * Q₂ᵀ = ((L : ℝ) ^ Fintype.card ι)⁻¹ • 1 := meanMatrix_mul_transpose
  have hcomp : w * (w₁ + w₂ * ((L : ℝ) ^ Fintype.card ι)⁻¹) = w₁ * w₂ :=
    meanWeight_mul_add hL b a
  have hBu : IsUnit (w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) +
      w₂ • (Q₂ᵀ * Q₂)).det :=
    (isUnit_iff_isUnit_det _).1 (posDef_meanStepBlock hw₁0 hw₂0).isUnit
  have hR : Q₁ * (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ * Q₁ᵀ = meanMatrix b (L * N) ι *
      (meanForm b (L * N) ι w₁)⁻¹ * (meanMatrix b (L * N) ι)ᵀ := by
    rw [hX, inv_submatrix_equiv, hQ₁, stepMatrix, transpose_submatrix, submatrix_mul_equiv,
      submatrix_mul_equiv, submatrix_id_id]
  have hS : meanStepForm L b N ι a = w₁ • (1 : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℝ) +
      w₂ • (Q₂ᵀ * Q₂) - w₁ ^ 2 • (Q₁ * (A + w₁ • (Q₁ᵀ * Q₁))⁻¹ * Q₁ᵀ) := by
    rw [hR, meanStepForm]
    abel
  rw [meanStepCovariance, hS, inv_sub_mul_inv_mul_transpose_eq A Q₁ Q₂ hQ hcomp hXu hBu hMu,
    ← hM]

end Decomposition

end LatticeGauge.Abelian
