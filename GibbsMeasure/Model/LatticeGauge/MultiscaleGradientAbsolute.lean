/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCodiffValue
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletAbsolute
public import GibbsMeasure.Mathlib.Analysis.Matrix.SingletonBlock

/-!
# Absolute gradient sums of the flat periodic one-form Green operator

The codifferential-source value estimate gives scalar absolute gradient columns by
self-adjointness. Bounded scalar-source differences give rows. The two bounds combine
at one common rate into a uniform block Schur bound, with every derivative direction
in its output block. `MultiscaleDirichletPhysical` transfers this to the full Dirichlet
gradient. These are flat estimates; REG-X separately owes the nonflat identification.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

open scoped Matrix.Norms.Operator in
/-- Absolute scalar gradient rows on a complete source cell. Bounded scalar sources
control the full forward difference, so extracting phases loses no scale power. -/
theorem exists_sum_norm_componentwise_mul_inv_multiscaleOneFormOperator_one_cell_row_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ H σ ϱ : ℝ, 0 < H ∧ 0 < σ ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      let K := multiscaleOneFormOperator (κ := Unit) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let D : Matrix (ι × (((ι → ZMod n) × ι) × Unit)) (BondOn univ Unit) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c, layerCorner L k Ω c = c →
      ∀ r : ι × (((ι → ZMod n) × ι) × Unit),
      (∑ j ∈ univ.filter (fun j : BondOn univ Unit ↦
        layerCorner L k Ω j.1.1.1 = c), ‖(D * K⁻¹) r j‖) ≤
        H * layerScale L k Ω r.2.1.1 * Real.exp (-(σ * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω r.2.1.1) c)) := by
  let : NeZero L := ⟨by omega⟩
  obtain ⟨H, σ, ϱ, hH, hσ, hϱ, HP⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_one_cell_le (ι := ι) hL ha
  refine ⟨H, σ, ϱ, hH, hσ, hϱ, fun n _ k Ω o hgeom ho ho' hsep ↦ ?_⟩
  intro K D c hc r
  classical
  let B := H * layerScale L k Ω r.2.1.1 * Real.exp (-(σ * layerDist
    (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω (layerCorner L k Ω r.2.1.1) c))
  have hB : 0 ≤ B := by
    have : 0 < layerScale L k Ω r.2.1.1 := layerScale_pos hgeom.one_le _
    dsimp only [B]
    positivity
  let row : BondOn univ Unit → ℂ := fun j ↦
    if layerCorner L k Ω j.1.1.1 = c then (D * K⁻¹) r j else 0
  have hrow : ∑ j, ‖row j‖ ≤ B := by
    rw [← linfty_opNorm_replicateRow (ι := Unit) row, linfty_opNorm_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ hB fun f ↦ ?_
    let fC : BondOn univ Unit → ℂ := fun j ↦
      if layerCorner L k Ω j.1.1.1 = c then f j else 0
    have hs : ∀ j, fC j ≠ 0 → layerCorner L k Ω j.1.1.1 = c := by
      intro j hj
      by_contra hn
      exact hj (by simp only [fC, ite_eq_right hn])
    have hm (q : (ι → ZMod n) × ι) :
        ‖euclideanField (fun z ↦ fC ⟨z, Or.inl (mem_univ _)⟩) q‖ ≤ ‖f‖ := by
      simp only [euclideanField, EuclideanSpace.norm_eq, Fintype.univ_unit,
        sum_singleton, Real.sqrt_sq (norm_nonneg _)]
      dsimp only [fC]
      split_ifs
      · exact norm_le_pi_norm f ⟨(q, ()), Or.inl (mem_univ _)⟩
      · simpa only [norm_zero] using norm_nonneg f
    have hv := (HP n k Ω o hgeom ho ho' hsep Unit c hc fC hs ‖f‖ hm
      r.2.1.1 r.1).2 r.2.1.2
    have hd := euclideanField_componentwise_torusDiff_mulVec
      (K⁻¹ *ᵥ fC) r.1 r.2.1.2 r.2.1.1
    rw [LatticeResolvent.latticeDerivCLM_apply, inv_one, one_smul] at hd
    have hv' : ‖euclideanField (fun q ↦ (D *ᵥ (K⁻¹ *ᵥ fC)) (r.1, q)) r.2.1‖ ≤
        B * ‖f‖ := by
      rw [hd]
      exact hv
    have heq : row ⬝ᵥ f = (D *ᵥ (K⁻¹ *ᵥ fC)) r := by
      rw [mulVec_mulVec]
      apply sum_congr rfl
      intro j _
      dsimp only [row, fC]
      split_ifs <;> simp
    change ‖fun _ : Unit ↦ row ⬝ᵥ f‖ ≤ B * ‖f‖
    rw [pi_norm_const, heq]
    simpa only [euclideanField, EuclideanSpace.norm_eq, Fintype.univ_unit,
      sum_singleton, Real.sqrt_sq (norm_nonneg _)] using hv'
  simpa only [row, apply_ite norm, norm_zero, sum_filter] using hrow

/-- Global scalar gradient rows with the physical `2 ← 3` weight. Three scale-ratio
powers are absorbed before counting complete source cells. -/
theorem exists_sum_norm_componentwise_mul_inv_multiscaleOneFormOperator_one_row_uniform_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B w ϱ : ℝ, 0 < B ∧ 0 < w ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      let K := multiscaleOneFormOperator (κ := Unit) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let D : Matrix (ι × (((ι → ZMod n) × ι) × Unit)) (BondOn univ Unit) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ r : ι × (((ι → ZMod n) × ι) × Unit),
      (∑ j, layerScale L k Ω r.2.1.1 ^ 2 / layerScale L k Ω j.1.1.1 ^ 3 *
        Real.exp (w * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω r.2.1.1) (layerCorner L k Ω j.1.1.1)) *
          ‖(D * K⁻¹) r j‖) ≤ B := by
  obtain ⟨H, σ, ϱ₀, hH, hσ, hϱ₀, HP⟩ :=
    exists_sum_norm_componentwise_mul_inv_multiscaleOneFormOperator_one_cell_row_le (ι := ι) hL ha
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hLr
  let ϱ := max ϱ₀ (2 + 12 * (Fintype.card ι + 1) * Real.log L / σ)
  have hϱ₀' : ϱ₀ ≤ ϱ := le_max_left _ _
  have hϱ : 1 < ϱ := hϱ₀.trans_le hϱ₀'
  have hnum : 12 * (Fintype.card ι + 1) * Real.log L ≤ σ * (ϱ - 1) := by
    have hρ : 2 + 12 * (Fintype.card ι + 1) * Real.log L / σ ≤ ϱ := le_max_right _ _
    exact ((div_le_iff₀ hσ).1 (show
      12 * (Fintype.card ι + 1) * Real.log L / σ ≤ ϱ - 1 by linarith only [hρ])).trans_eq
        (mul_comm _ _)
  let θ := Real.log L / (ϱ - 1)
  have hθ : 12 * θ ≤ σ := by
    have h12 : 12 * Real.log L ≤ σ * (ϱ - 1) := by
      nlinarith only [hnum, hlog, Nat.cast_nonneg (Fintype.card ι) (α := ℝ)]
    rw [show 12 * θ = (12 * Real.log L) / (ϱ - 1) by dsimp only [θ]; ring]
    exact (div_le_iff₀ (sub_pos.2 hϱ)).2 h12
  have hcount : 2 * Fintype.card ι * Real.log L ≤ σ / 2 / 2 * (ϱ - 1) := by
    nlinarith only [hnum, hlog]
  let B := H * (L : ℝ) ^ 3 * layerSumConst (Fintype.card ι) L (σ / 2)
  have hB : 0 < B := mul_pos (by positivity)
    (layerSumConst_pos _ _ (by omega) (half_pos hσ))
  refine ⟨B, σ / 4, ϱ, hB, by positivity, hϱ,
    fun n _ k Ω o hgeom ho ho' hsep ↦ ?_⟩
  intro K D r
  classical
  let s := layerScale L k Ω
  let δ := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
  let q := fun j : BondOn univ Unit ↦ layerCorner L k Ω j.1.1.1
  let C := univ.filter fun c : ι → ZMod n ↦ layerCorner L k Ω c = c
  let z := layerCorner L k Ω r.2.1.1
  have hs (y : ι → ZMod n) : 0 < s y := layerScale_pos hgeom.one_le y
  have hsr : 0 < s r.2.1.1 := hs _
  have hsz : s z = s r.2.1.1 := layerScale_layerCorner hgeom _
  have hδ (y : ι → ZMod n) : 0 ≤ δ z y := layerDist_nonneg (Nat.cast_nonneg L) _ _
  have hq (j : BondOn univ Unit) : q j ∈ C :=
    mem_filter.2 ⟨mem_univ _, layerCorner_layerCorner hgeom.one_le
      hgeom.nested hgeom.block _⟩
  have hP := HP n k Ω o hgeom ho ho' (fun j hj hk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱ₀' (by positivity)).trans_lt (hsep j hj hk x hx y hy))
  have hratio (c : ι → ZMod n) : s r.2.1.1 / s c ≤ L * Real.exp (θ * δ z c) := by
    apply (div_le_iff₀ (hs _)).2
    have hh := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep c z
    rw [layerDist_comm (Nat.cast_nonneg L) c z] at hh
    change s z ≤ L * s c * Real.exp (θ * δ z c) at hh
    rw [hsz] at hh
    exact hh.trans_eq (by ring)
  have hW (c : ι → ZMod n) : s r.2.1.1 ^ 2 / s c ^ 3 ≤
      ((L : ℝ) ^ 3 / s r.2.1.1) * Real.exp (σ / 4 * δ z c) := by
    have hsc := hs c
    calc
      _ = (s r.2.1.1 / s c) ^ 3 / s r.2.1.1 := by field_simp [(hs r.2.1.1).ne']
      _ ≤ (L * Real.exp (θ * δ z c)) ^ 3 / s r.2.1.1 := by gcongr; exact hratio c
      _ = ((L : ℝ) ^ 3 / s r.2.1.1) * Real.exp ((3 * θ) * δ z c) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (by linarith only [hθ]) (hδ c))) (by positivity)
  have hsum := Finset.sum_weight_mul_exp_le_of_sum_fiber_le C q hq
    (fun j ↦ ‖(D * K⁻¹) r j‖) (δ z) (fun c ↦ s r.2.1.1 ^ 2 / s c ^ 3)
    (C := H * s r.2.1.1) (A := (L : ℝ) ^ 3 / s r.2.1.1)
    (σ := σ) (w := σ / 4) (t := σ / 4) (by positivity)
    (fun c _ ↦ div_nonneg (sq_nonneg _) (pow_nonneg (hs c).le _)) (fun c _ ↦ hW c)
    (fun c hc ↦ hP c (mem_filter.1 hc).2 r)
  have hc := sum_exp_neg_layerDist_corner_le hgeom hϱ hsep (half_pos hσ) le_rfl hcount z
  have hc' : (∑ c ∈ C, Real.exp (-((σ - σ / 4 - σ / 4) * δ z c))) ≤
      layerSumConst (Fintype.card ι) L (σ / 2) := by
    simpa only [show σ - σ / 4 - σ / 4 = σ / 2 by ring] using hc
  calc
    _ = ∑ j, s r.2.1.1 ^ 2 / s (q j) ^ 3 * Real.exp (σ / 4 * δ z (q j)) *
        ‖(D * K⁻¹) r j‖ := by
      apply sum_congr rfl
      intro j _
      rw [show s (q j) = s j.1.1.1 from layerScale_layerCorner hgeom _]
    _ ≤ _ := hsum
    _ ≤ H * s r.2.1.1 * ((L : ℝ) ^ 3 / s r.2.1.1) *
        layerSumConst (Fintype.card ι) L (σ / 2) := by gcongr
    _ = B := by dsimp only [B]; field_simp [(hs r.2.1.1).ne']

open scoped Matrix.Norms.Operator in
/-- Scalar absolute gradient columns on complete output cells. Transposing the bounded
codifferential-source estimate retains the observation scale, without differentiating a
bounded scalar source. Constants precede all periodic geometries. -/
theorem exists_sum_norm_componentwise_mul_inv_multiscaleOneFormOperator_one_cell_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ H σ ϱ : ℝ, 0 < H ∧ 0 < σ ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      let K := multiscaleOneFormOperator (κ := Unit) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let D : Matrix (ι × (((ι → ZMod n) × ι) × Unit)) (BondOn univ Unit) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c, layerCorner L k Ω c = c → ∀ b : BondOn univ Unit,
      (∑ r ∈ univ.filter (fun r : ι × (((ι → ZMod n) × ι) × Unit) ↦
        layerCorner L k Ω r.2.1.1 = c), ‖(D * K⁻¹) r b‖) ≤
        H * layerScale L k Ω b.1.1.1 * Real.exp (-(σ * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω b.1.1.1) c)) := by
  obtain ⟨C, σ, ϱ, hC, hσ, hϱ, HP⟩ :=
    exists_norm_euclideanField_inv_multiscaleOneFormOperator_componentwise_le (ι := ι) hL ha
  let H := C * Real.exp (2 * Fintype.card ι * σ)
  have hH : 0 < H := by dsimp only [H]; positivity
  refine ⟨H, σ, ϱ, hH, hσ, hϱ, fun n _ k Ω o hgeom ho ho' hsep ↦ ?_⟩
  intro K D c hc b
  classical
  have hK : K.IsHermitian := (posSemidef_multiscaleOneFormOperator univ 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) ha.le).isHermitian
  have hT : (K⁻¹ * Dᴴ)ᴴ = D * K⁻¹ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hK.inv.eq]
  let B := H * layerScale L k Ω b.1.1.1 * Real.exp (-(σ * layerDist
    (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω (layerCorner L k Ω b.1.1.1) c))
  have hscale : 0 < layerScale L k Ω b.1.1.1 := layerScale_pos hgeom.one_le _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let row := fun r : ι × (((ι → ZMod n) × ι) × Unit) ↦
    if layerCorner L k Ω r.2.1.1 = c then (K⁻¹ * Dᴴ) b r else 0
  have hrow : ∑ r, ‖row r‖ ≤ B := by
    rw [← linfty_opNorm_replicateRow (ι := Unit) row, linfty_opNorm_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ hB fun f ↦ ?_
    let J := fun r : ι × (((ι → ZMod n) × ι) × Unit) ↦
      if layerCorner L k Ω r.2.1.1 = c then f r else 0
    have hs : ∀ r, J r ≠ 0 → layerCorner L k Ω r.2.1.1 = c := by
      intro r hr
      by_contra hn
      exact hr (by simp only [J, ite_eq_right hn])
    have hm (μ : ι) (q : (ι → ZMod n) × ι) :
        ‖euclideanField (fun r ↦ J (μ, r)) q‖ ≤ ‖f‖ := by
      simp only [euclideanField, EuclideanSpace.norm_eq, Fintype.univ_unit,
        sum_singleton, Real.sqrt_sq (norm_nonneg _)]
      dsimp only [J]
      split_ifs
      · exact norm_le_pi_norm f (μ, (q, ()))
      · simpa only [norm_zero] using norm_nonneg f
    have hv := HP n k Ω o hgeom ho ho' hsep Unit c hc J hs ‖f‖ hm b.1.1.1 b.1.1.2
    have he := exp_neg_mul_infLayerDist_cellSites_le hgeom hc hσ.le b.1.1.1
    have hv' : ‖euclideanField
        (fun z ↦ (K⁻¹ *ᵥ (Dᴴ *ᵥ J)) ⟨z, Or.inl (mem_univ _)⟩) b.1.1‖ ≤ B * ‖f‖ := by
      refine hv.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
      dsimp only [B, H]
      ring
    have heq : row ⬝ᵥ f = (K⁻¹ *ᵥ (Dᴴ *ᵥ J)) b := by
      rw [mulVec_mulVec]
      apply sum_congr rfl
      intro r _
      dsimp only [row, J]
      split_ifs <;> simp
    change ‖fun _ : Unit ↦ row ⬝ᵥ f‖ ≤ B * ‖f‖
    rw [pi_norm_const, heq]
    simpa only [euclideanField, EuclideanSpace.norm_eq, Fintype.univ_unit,
      sum_singleton, Real.sqrt_sq (norm_nonneg _)] using hv'
  have hr : (∑ r ∈ univ.filter (fun r : ι × (((ι → ZMod n) × ι) × Unit) ↦
      layerCorner L k Ω r.2.1.1 = c), ‖(K⁻¹ * Dᴴ) b r‖) ≤ B := by
    simpa only [row, apply_ite norm, norm_zero, sum_filter] using hrow
  refine (le_of_eq ?_).trans hr
  apply sum_congr rfl
  intro r _
  rw [← hT, conjTranspose_apply, norm_star]

/-- Global absolute gradient columns with the physical `2 ← 3` scale ratio at one colour.
All one-form components and derivative directions are summed. The positive exponential
rate and bound are chosen before the volume, depth and domain sequence. -/
theorem exists_sum_norm_componentwise_mul_inv_multiscaleOneFormOperator_one_uniform_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B w ϱ : ℝ, 0 < B ∧ 0 < w ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      let K := multiscaleOneFormOperator (κ := Unit) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let D : Matrix (ι × (((ι → ZMod n) × ι) × Unit)) (BondOn univ Unit) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ b : BondOn univ Unit,
      (∑ r, layerScale L k Ω r.2.1.1 ^ 2 / layerScale L k Ω b.1.1.1 ^ 3 *
        Real.exp (w * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω b.1.1.1) (layerCorner L k Ω r.2.1.1)) *
          ‖(D * K⁻¹) r b‖) ≤ B := by
  obtain ⟨H, σ, ϱ₀, hH, hσ, hϱ₀, HP⟩ :=
    exists_sum_norm_componentwise_mul_inv_multiscaleOneFormOperator_one_cell_le (ι := ι) hL ha
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hLr
  let ϱ := max ϱ₀ (2 + 8 * (Fintype.card ι + 1) * Real.log L / σ)
  have hϱ₀' : ϱ₀ ≤ ϱ := le_max_left _ _
  have hϱ : 1 < ϱ := hϱ₀.trans_le hϱ₀'
  have hnum : 8 * (Fintype.card ι + 1) * Real.log L ≤ σ * (ϱ - 1) := by
    have hρ : 2 + 8 * (Fintype.card ι + 1) * Real.log L / σ ≤ ϱ := le_max_right _ _
    exact ((div_le_iff₀ hσ).1 (show
      8 * (Fintype.card ι + 1) * Real.log L / σ ≤ ϱ - 1 by linarith only [hρ])).trans_eq
        (mul_comm _ _)
  let θ := Real.log L / (ϱ - 1)
  have hθ : 8 * θ ≤ σ := by
    have h8 : 8 * Real.log L ≤ σ * (ϱ - 1) := by
      nlinarith only [hnum, hlog, Nat.cast_nonneg (Fintype.card ι) (α := ℝ)]
    rw [show 8 * θ = (8 * Real.log L) / (ϱ - 1) by dsimp only [θ]; ring]
    exact (div_le_iff₀ (sub_pos.2 hϱ)).2 h8
  have hcount : 2 * Fintype.card ι * Real.log L ≤ σ / 2 / 2 * (ϱ - 1) := by
    nlinarith only [hnum, hlog]
  let B := H * (L : ℝ) ^ 2 * layerSumConst (Fintype.card ι) L (σ / 2)
  have hB : 0 < B := mul_pos (by positivity)
    (layerSumConst_pos _ _ (by omega) (half_pos hσ))
  refine ⟨B, σ / 4, ϱ, hB, by positivity, hϱ,
    fun n _ k Ω o hgeom ho ho' hsep ↦ ?_⟩
  intro K D b
  classical
  let s := layerScale L k Ω
  let δ := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
  let q := fun r : ι × (((ι → ZMod n) × ι) × Unit) ↦ layerCorner L k Ω r.2.1.1
  let C := univ.filter fun c : ι → ZMod n ↦ layerCorner L k Ω c = c
  let z := layerCorner L k Ω b.1.1.1
  have hs (y : ι → ZMod n) : 0 < s y := layerScale_pos hgeom.one_le y
  have hsb : 0 < s b.1.1.1 := hs _
  have hsz : s z = s b.1.1.1 := layerScale_layerCorner hgeom _
  have hδ (y : ι → ZMod n) : 0 ≤ δ z y := layerDist_nonneg (Nat.cast_nonneg L) _ _
  have hq (r : ι × (((ι → ZMod n) × ι) × Unit)) : q r ∈ C :=
    mem_filter.2 ⟨mem_univ _, layerCorner_layerCorner hgeom.one_le
      hgeom.nested hgeom.block _⟩
  have hP := HP n k Ω o hgeom ho ho' (fun j hj hk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱ₀' (by positivity)).trans_lt (hsep j hj hk x hx y hy))
  have hratio (c : ι → ZMod n) : s c / s b.1.1.1 ≤
      L * Real.exp (θ * δ z c) := by
    apply (div_le_iff₀ (hs _)).2
    have hh := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep z c
    change s c ≤ L * s z * Real.exp (θ * δ z c) at hh
    rw [hsz] at hh
    exact hh.trans_eq (by ring)
  have hW (c : ι → ZMod n) : s c ^ 2 / s b.1.1.1 ^ 3 ≤
      ((L : ℝ) ^ 2 / s b.1.1.1) * Real.exp (σ / 4 * δ z c) := by
    have hsc := hs c
    calc
      _ = (s c / s b.1.1.1) ^ 2 / s b.1.1.1 := by ring
      _ ≤ (L * Real.exp (θ * δ z c)) ^ 2 / s b.1.1.1 := by gcongr; exact hratio c
      _ = ((L : ℝ) ^ 2 / s b.1.1.1) * Real.exp ((2 * θ) * δ z c) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right (by linarith only [hθ]) (hδ c))) (by positivity)
  have hsum := Finset.sum_weight_mul_exp_le_of_sum_fiber_le C q hq
    (fun r ↦ ‖(D * K⁻¹) r b‖) (δ z) (fun c ↦ s c ^ 2 / s b.1.1.1 ^ 3)
    (C := H * s b.1.1.1) (A := (L : ℝ) ^ 2 / s b.1.1.1)
    (σ := σ) (w := σ / 4) (t := σ / 4) (by positivity)
    (fun c _ ↦ div_nonneg (sq_nonneg _) (by positivity)) (fun c _ ↦ hW c)
    (fun c hc ↦ hP c (mem_filter.1 hc).2 b)
  have hc := sum_exp_neg_layerDist_corner_le hgeom hϱ hsep (half_pos hσ) le_rfl hcount z
  have hc' : (∑ c ∈ C, Real.exp (-((σ - σ / 4 - σ / 4) * δ z c))) ≤
      layerSumConst (Fintype.card ι) L (σ / 2) := by
    simpa only [show σ - σ / 4 - σ / 4 = σ / 2 by ring] using hc
  calc
    _ = ∑ r, s (q r) ^ 2 / s b.1.1.1 ^ 3 * Real.exp (σ / 4 * δ z (q r)) *
        ‖(D * K⁻¹) r b‖ := by
      apply sum_congr rfl
      intro r _
      rw [show s (q r) = s r.2.1.1 from layerScale_layerCorner hgeom _]
    _ ≤ _ := hsum
    _ ≤ H * s b.1.1.1 * ((L : ℝ) ^ 2 / s b.1.1.1) *
        layerSumConst (Fintype.card ι) L (σ / 2) := by gcongr
    _ = B := by dsimp only [B]; field_simp [(hs b.1.1.1).ne']

omit [Nonempty ι] in
/-- Every colour block of the flat full gradient inverse has the corresponding one-colour
block norm. Derivative directions remain in the output block, without a colour factor. -/
theorem blockNorm_componentwise_mul_inv_multiscaleOneFormOperator_one_eq
    {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] (o : List ι) (a : ℝ)
    (b c : (ι → ZMod n) × ι) :
    let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
      (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
    let K₁ := multiscaleOneFormOperator (κ := Unit) univ L k Ω 1
      (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
    let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
      of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        r.2 (i.1.1.1, i.1.2) else 0
    let D₁ : Matrix (ι × (((ι → ZMod n) × ι) × Unit)) (BondOn univ Unit) ℂ :=
      of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
        r.2 (i.1.1.1, i.1.2) else 0
    let pD : ι × (((ι → ZMod n) × ι) × κ) → (ι → ZMod n) × ι :=
      fun r ↦ (r.2.1.1, r.1)
    let pD₁ : ι × (((ι → ZMod n) × ι) × Unit) → (ι → ZMod n) × ι :=
      fun r ↦ (r.2.1.1, r.1)
    blockNorm pD (fun z : BondOn univ κ ↦ z.1.1) (D * K⁻¹) b c =
      blockNorm pD₁ (fun z : BondOn univ Unit ↦ z.1.1) (D₁ * K₁⁻¹) b c := by
  intro K K₁ D D₁ pD pD₁
  have hG := exists_kronecker_one_submatrix_inv
    (exists_multiscaleOneFormOperator_one_kronecker (L := L) (k := k) (Ω := Ω)
      (κ := κ) (κ' := Unit) univ o o a)
  have hD := exists_kronecker_one_of_eq
    (gradMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := κ))
    (gradMatrix_one_submatrix_eq_kronecker_one (ι := ι) (n := n) (κ := Unit))
  obtain ⟨X, hX, hX₁⟩ := exists_kronecker_one_submatrix_mul hD hG
  have h₁ := blockNorm_eq_of_submatrix_eq_kronecker_one hX
    (P := pD) (Q := fun z : BondOn univ κ ↦ z.1.1)
    (p := fun r : ι × ((ι → ZMod n) × ι) ↦ (r.2.1, r.1))
    (q := fun z ↦ z.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) b c
  have h₂ := blockNorm_eq_of_submatrix_eq_kronecker_one hX₁
    (P := pD₁) (Q := fun z : BondOn univ Unit ↦ z.1.1)
    (p := fun r : ι × ((ι → ZMod n) × ι) ↦ (r.2.1, r.1))
    (q := fun z ↦ z.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) b c
  exact h₁.trans h₂.symm

/-- Uniform absolute colour-block rows of the full flat periodic gradient inverse.
The derivative directions are grouped inside each output block. Their number contributes
only the fixed spatial dimension; the bound is independent of the colour space. -/
theorem exists_sum_blockNorm_componentwise_mul_inv_multiscaleOneFormOperator_one_row_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B w ϱ : ℝ, 0 < B ∧ 0 < w ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type*) [Fintype κ] [DecidableEq κ],
      let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      let pD : ι × (((ι → ZMod n) × ι) × κ) → (ι → ZMod n) × ι :=
        fun r ↦ (r.2.1.1, r.1)
      let p : BondOn univ κ → (ι → ZMod n) × ι := fun b ↦ b.1.1
      ∀ b : (ι → ZMod n) × ι,
      (∑ c, layerScale L k Ω b.1 ^ 2 / layerScale L k Ω c.1 ^ 3 *
        Real.exp (w * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω b.1) (layerCorner L k Ω c.1)) *
          blockNorm pD p (D * K⁻¹) b c) ≤ B := by
  obtain ⟨B, w, ϱ, hB, hw, hϱ, HP⟩ :=
    exists_sum_norm_componentwise_mul_inv_multiscaleOneFormOperator_one_row_uniform_le
      (ι := ι) hL ha
  refine ⟨Fintype.card ι * B, w, ϱ, by positivity, hw, hϱ,
    fun n _ k Ω o hgeom ho ho' hsep κ _ _ ↦ ?_⟩
  intro K D pD p b
  classical
  let W := fun c : (ι → ZMod n) × ι ↦ layerScale L k Ω b.1 ^ 2 /
    layerScale L k Ω c.1 ^ 3 * Real.exp (w * layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω b.1) (layerCorner L k Ω c.1))
  have hW (c : (ι → ZMod n) × ι) : 0 ≤ W c := by
    dsimp only [W]
    exact mul_nonneg (div_nonneg (sq_nonneg _)
      (pow_nonneg (layerScale_pos hgeom.one_le c.1).le _)) (Real.exp_pos _).le
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hz (c : (ι → ZMod n) × ι) : blockNorm pD p (D * K⁻¹) b c = 0 :=
      l2_blockNorm_eq_zero_of_apply_eq_zero (fun i _ _ _ ↦ isEmptyElim i.2.2)
    simp only [hz, mul_zero, sum_const_zero]
    positivity
  let K₁ := multiscaleOneFormOperator (κ := Unit) univ L k Ω 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
  let D₁ : Matrix (ι × (((ι → ZMod n) × ι) × Unit)) (BondOn univ Unit) ℂ :=
    of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
      (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      r.2 (i.1.1.1, i.1.2) else 0
  let pD₁ := fun r : ι × (((ι → ZMod n) × ι) × Unit) ↦ (r.2.1.1, r.1)
  let p₁ := fun j : BondOn (univ : Finset (ι → ZMod n)) Unit ↦ j.1.1
  let r₀ := fun μ : ι ↦ (b.2, ((b.1, μ), ()))
  have hblock (c : (ι → ZMod n) × ι) : blockNorm pD p (D * K⁻¹) b c ≤
      ∑ r ∈ univ.filter (fun r ↦ pD₁ r = b),
        ∑ j ∈ univ.filter (fun j ↦ p₁ j = c), ‖(D₁ * K₁⁻¹) r j‖ := by
    rw [blockNorm_componentwise_mul_inv_multiscaleOneFormOperator_one_eq o a]
    exact l2_blockNorm_le_sum_norm (D₁ * K₁⁻¹) pD₁ p₁ b c
  calc
    _ ≤ ∑ c, W c * ∑ r ∈ univ.filter (fun r ↦ pD₁ r = b),
        ∑ j ∈ univ.filter (fun j ↦ p₁ j = c), ‖(D₁ * K₁⁻¹) r j‖ :=
      sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hblock c) (hW c)
    _ = ∑ r ∈ univ.filter (fun r ↦ pD₁ r = b),
        ∑ j, W (p₁ j) * ‖(D₁ * K₁⁻¹) r j‖ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [← Finset.sum_fiberwise univ p₁]
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.1 hj).2]
    _ = ∑ μ : ι, ∑ j, W (p₁ j) * ‖(D₁ * K₁⁻¹) (r₀ μ) j‖ := by
      apply sum_bij (fun r _ ↦ r.2.1.2) (fun _ _ ↦ mem_univ _)
      · intro r hr t ht hμ
        have hr' : r.2.1.1 = b.1 ∧ r.1 = b.2 := Prod.mk.inj (mem_filter.1 hr).2
        have ht' : t.2.1.1 = b.1 ∧ t.1 = b.2 := Prod.mk.inj (mem_filter.1 ht).2
        exact Prod.ext (hr'.2.trans ht'.2.symm)
          (Prod.ext (Prod.ext (hr'.1.trans ht'.1.symm) hμ) (Subsingleton.elim _ _))
      · intro μ _
        exact ⟨r₀ μ, mem_filter.2 ⟨mem_univ _, Prod.eta b⟩, rfl⟩
      · intro r hr
        have hr' : r.2.1.1 = b.1 ∧ r.1 = b.2 := Prod.mk.inj (mem_filter.1 hr).2
        have heq : r₀ r.2.1.2 = r := Prod.ext hr'.2.symm
          (Prod.ext (Prod.ext hr'.1.symm rfl) (Subsingleton.elim _ _))
        rw [heq]
    _ ≤ ∑ _ : ι, B := sum_le_sum fun μ _ ↦ HP n k Ω o hgeom ho ho' hsep (r₀ μ)
    _ = Fintype.card ι * B := by simp [nsmul_eq_mul]

/-- Uniform absolute colour-block columns of the actual full periodic gradient inverse.
The output colour block contains every derivative direction. The `2 ← 3` scale weight,
positive decay rate and bound are independent of the colour dimension and geometry. -/
theorem exists_sum_blockNorm_componentwise_mul_inv_multiscaleOneFormOperator_one_column_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B w ϱ : ℝ, 0 < B ∧ 0 < w ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type*) [Fintype κ] [DecidableEq κ],
      let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      let pD : ι × (((ι → ZMod n) × ι) × κ) → (ι → ZMod n) × ι :=
        fun r ↦ (r.2.1.1, r.1)
      let p : BondOn univ κ → (ι → ZMod n) × ι := fun b ↦ b.1.1
      ∀ b : (ι → ZMod n) × ι,
      (∑ c, layerScale L k Ω c.1 ^ 2 / layerScale L k Ω b.1 ^ 3 *
        Real.exp (w * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω b.1) (layerCorner L k Ω c.1)) *
          blockNorm pD p (D * K⁻¹) c b) ≤ B := by
  obtain ⟨B, w, ϱ, hB, hw, hϱ, HP⟩ :=
    exists_sum_norm_componentwise_mul_inv_multiscaleOneFormOperator_one_uniform_le (ι := ι) hL ha
  refine ⟨B, w, ϱ, hB, hw, hϱ, fun n _ k Ω o hgeom ho ho' hsep κ _ _ ↦ ?_⟩
  intro K D pD p b
  classical
  let W := fun c : (ι → ZMod n) × ι ↦ layerScale L k Ω c.1 ^ 2 /
    layerScale L k Ω b.1 ^ 3 * Real.exp (w * layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω b.1) (layerCorner L k Ω c.1))
  have hW (c : (ι → ZMod n) × ι) : 0 ≤ W c := by
    dsimp only [W]
    exact mul_nonneg (div_nonneg (sq_nonneg _)
      (pow_nonneg (layerScale_pos hgeom.one_le b.1).le _)) (Real.exp_pos _).le
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hz (c : (ι → ZMod n) × ι) : blockNorm pD p (D * K⁻¹) c b = 0 :=
      l2_blockNorm_eq_zero_of_apply_eq_zero (fun i _ _ _ ↦ isEmptyElim i.2.2)
    simp only [hz, mul_zero, sum_const_zero]
    exact hB.le
  let K₁ := multiscaleOneFormOperator (κ := Unit) univ L k Ω 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
  let D₁ : Matrix (ι × (((ι → ZMod n) × ι) × Unit)) (BondOn univ Unit) ℂ :=
    of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
      (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
      r.2 (i.1.1.1, i.1.2) else 0
  let pD₁ := fun r : ι × (((ι → ZMod n) × ι) × Unit) ↦ (r.2.1.1, r.1)
  let b₀ : BondOn (univ : Finset (ι → ZMod n)) Unit := ⟨(b, ()), Or.inl (mem_univ _)⟩
  have hfilter : univ.filter (fun j : BondOn (univ : Finset (ι → ZMod n)) Unit ↦
      j.1.1 = b) = {b₀} := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hj
      apply Subtype.ext
      exact Prod.ext hj (Subsingleton.elim _ _)
    · intro hj
      subst j
      rfl
  have hblock (c : (ι → ZMod n) × ι) : blockNorm pD p (D * K⁻¹) c b ≤
      ∑ r ∈ univ.filter (fun r ↦ pD₁ r = c), ‖(D₁ * K₁⁻¹) r b₀‖ := by
    rw [blockNorm_componentwise_mul_inv_multiscaleOneFormOperator_one_eq o a]
    exact (l2_blockNorm_le_sum_norm (D₁ * K₁⁻¹) pD₁
      (fun j : BondOn univ Unit ↦ j.1.1) c b).trans_eq
        (by rw [hfilter]; simp only [sum_singleton])
  calc
    _ ≤ ∑ c, ∑ r ∈ univ.filter (fun r ↦ pD₁ r = c),
        W c * ‖(D₁ * K₁⁻¹) r b₀‖ := by
      refine sum_le_sum fun c _ ↦ ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hblock c) (hW c)
    _ = ∑ r, W (pD₁ r) * ‖(D₁ * K₁⁻¹) r b₀‖ := by
      rw [← Finset.sum_fiberwise univ pD₁]
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro r hr
      rw [(mem_filter.1 hr).2]
    _ ≤ B := HP n k Ω o hgeom ho ho' hsep b₀

/-- The full weighted block Schur norm of the actual flat periodic gradient inverse.
One positive rate, separation threshold and bound precede every geometry and colour space.
The output blocks contain all derivative directions. -/
theorem exists_blockSchurNorm_componentwise_mul_inv_multiscaleOneFormOperator_one_uniform_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B w ϱ : ℝ, 0 < B ∧ 0 < w ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type*) [Fintype κ] [DecidableEq κ],
      let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      let pD : ι × (((ι → ZMod n) × ι) × κ) → (ι → ZMod n) × ι :=
        fun r ↦ (r.2.1.1, r.1)
      let p : BondOn univ κ → (ι → ZMod n) × ι := fun b ↦ b.1.1
      (blockSchurNorm (fun b c ↦ Real.toNNReal
        (layerScale L k Ω b.1 ^ 2 / layerScale L k Ω c.1 ^ 3 * Real.exp (w * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω b.1) (layerCorner L k Ω c.1))))
          pD p (D * K⁻¹) : ℝ) ≤ B := by
  obtain ⟨B_R, u, ϱR, hBR, hu, hϱR, HR⟩ :=
    exists_sum_blockNorm_componentwise_mul_inv_multiscaleOneFormOperator_one_row_le
      (ι := ι) hL ha
  obtain ⟨B_C, v, ϱC, hBC, hv, hϱC, HC⟩ :=
    exists_sum_blockNorm_componentwise_mul_inv_multiscaleOneFormOperator_one_column_le
      (ι := ι) hL ha
  refine ⟨max B_R B_C, min u v, max ϱR ϱC, hBR.trans_le (le_max_left _ _),
    lt_min hu hv, hϱR.trans_le (le_max_left _ _),
    fun n _ k Ω o hgeom ho ho' hsep κ _ _ ↦ ?_⟩
  intro K D pD p
  classical
  let δ := fun b c : (ι → ZMod n) × ι ↦ layerDist
    (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
    (L : ℝ) k Ω (layerCorner L k Ω b.1) (layerCorner L k Ω c.1)
  let W := fun t b c ↦ layerScale L k Ω b.1 ^ 2 / layerScale L k Ω c.1 ^ 3 *
    Real.exp (t * δ b c)
  have hs (b : (ι → ZMod n) × ι) : 0 < layerScale L k Ω b.1 :=
    layerScale_pos hgeom.one_le _
  have hW (t : ℝ) (b c : (ι → ZMod n) × ι) : 0 ≤ W t b c := by
    dsimp only [W]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg (hs c).le _))
      (Real.exp_pos _).le
  have hm {t : ℝ} (ht : min u v ≤ t) (b c : (ι → ZMod n) × ι) :
      W (min u v) b c ≤ W t b c :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ht
      (layerDist_nonneg (Nat.cast_nonneg L) _ _)))
      (div_nonneg (sq_nonneg _) (pow_nonneg (hs c).le _))
  have hsep' (ρ : ℝ) (hρ : ρ ≤ max ϱR ϱC) :
      ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ρ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ) :=
    fun j hj hk x hx y hy ↦ (mul_le_mul_of_nonneg_right hρ (by positivity)).trans_lt
      (hsep j hj hk x hx y hy)
  refine l2_blockSchurNorm_le_of_sum_mul_le (le_trans hBR.le (le_max_left _ _)) ?_ ?_
  · intro b
    calc
      _ = ∑ c, W (min u v) b c * blockNorm pD p (D * K⁻¹) b c := by
        change (∑ c, (Real.toNNReal (W (min u v) b c) : ℝ) *
          blockNorm pD p (D * K⁻¹) b c) = _
        simp only [Real.coe_toNNReal _ (hW (min u v) _ _)]
      _ ≤ ∑ c, W u b c * blockNorm pD p (D * K⁻¹) b c :=
        sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hm (min_le_left _ _) b c)
          (norm_nonneg _)
      _ ≤ B_R := HR n k Ω o hgeom ho ho' (hsep' _ (le_max_left _ _)) κ b
      _ ≤ _ := le_max_left _ _
  · intro b
    calc
      _ = ∑ c, W (min u v) c b * blockNorm pD p (D * K⁻¹) c b := by
        change (∑ c, (Real.toNNReal (W (min u v) c b) : ℝ) *
          blockNorm pD p (D * K⁻¹) c b) = _
        simp only [Real.coe_toNNReal _ (hW (min u v) _ _)]
      _ ≤ ∑ c, W v c b * blockNorm pD p (D * K⁻¹) c b :=
        sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hm (min_le_right _ _) c b)
          (norm_nonneg _)
      _ ≤ B_C := by
        have hh := HC n k Ω o hgeom ho ho' (hsep' _ (le_max_right _ _)) κ b
        refine le_of_eq ?_ |>.trans hh
        refine sum_congr rfl fun c _ ↦ ?_
        exact congrArg (fun d ↦ layerScale L k Ω c.1 ^ 2 / layerScale L k Ω b.1 ^ 3 *
          Real.exp (v * d) * blockNorm pD p (D * K⁻¹) c b)
            (layerDist_comm (Nat.cast_nonneg L) (layerCorner L k Ω c.1)
              (layerCorner L k Ω b.1))
      _ ≤ _ := le_max_right _ _

/-- Physical absolute gradient columns at every positive mesh size. The measure factor,
gradient density and actual layer scales cancel exactly, leaving the uniform periodic
column estimate. No continuum limit or Dirichlet extension is asserted. -/
theorem exists_sum_blockNorm_componentwise_mul_inv_multiscaleOneFormOperator_one_physical_column_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B w ϱ : ℝ, 0 < B ∧ 0 < w ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type*) [Fintype κ] [DecidableEq κ] (η : ℝ), 0 < η →
      let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      let pD : ι × (((ι → ZMod n) × ι) × κ) → (ι → ZMod n) × ι :=
        fun r ↦ (r.2.1.1, r.1)
      let p : BondOn univ κ → (ι → ZMod n) × ι := fun b ↦ b.1.1
      let s := fun b : (ι → ZMod n) × ι ↦ η * layerScale L k Ω b.1
      let G := (η ^ 2 / (η ^ Fintype.card ι * η)) • (D * K⁻¹)
      ∀ b : (ι → ZMod n) × ι,
      (∑ c, η ^ Fintype.card ι * (s c ^ 2 / s b ^ 3) *
        Real.exp (w * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω c.1) (layerCorner L k Ω b.1)) *
          blockNorm pD p G c b) ≤ B := by
  obtain ⟨B, w, ϱ, hB, hw, hϱ, HP⟩ :=
    exists_sum_blockNorm_componentwise_mul_inv_multiscaleOneFormOperator_one_column_le
      (ι := ι) hL ha
  refine ⟨B, w, ϱ, hB, hw, hϱ, fun n _ k Ω o hgeom ho ho' hsep κ _ _ η hη ↦ ?_⟩
  intro K D pD p s G b
  have hscale : 0 < layerScale L k Ω b.1 := layerScale_pos hgeom.one_le _
  have heq (c : (ι → ZMod n) × ι) :
      η ^ Fintype.card ι * (s c ^ 2 / s b ^ 3) *
        blockNorm pD p G c b =
      layerScale L k Ω c.1 ^ 2 / layerScale L k Ω b.1 ^ 3 *
        blockNorm pD p (D * K⁻¹) c b := by
    dsimp only [s, G]
    rw [blockNorm_smul (fun c X ↦ norm_smul c X), Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    field_simp [hη.ne', hscale.ne']
  calc
    _ = ∑ c, layerScale L k Ω c.1 ^ 2 / layerScale L k Ω b.1 ^ 3 *
        Real.exp (w * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω b.1) (layerCorner L k Ω c.1)) *
          blockNorm pD p (D * K⁻¹) c b := by
      apply sum_congr rfl
      intro c _
      rw [layerDist_comm (Nat.cast_nonneg L) (layerCorner L k Ω c.1)
        (layerCorner L k Ω b.1)]
      rw [mul_assoc, mul_comm (Real.exp _) (blockNorm pD p G c b),
        ← mul_assoc, heq c]
      ring
    _ ≤ B := HP n k Ω o hgeom ho ho' hsep κ b

end LatticeGauge.Multiscale
