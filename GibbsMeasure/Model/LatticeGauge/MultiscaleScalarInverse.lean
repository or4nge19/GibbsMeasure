/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleScalarWeighted
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandau
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageKernel
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGlobal
public import GibbsMeasure.Model.LatticeGauge.MultiscaleFlat
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette

/-!
# Scalar Dirichlet inverses on the existing constrained Green operator

Cell coercivity proves positive definiteness of the actual principal compression.
Its inverse is the existing Submodule Green operator, extended by zero on omitted
sites. Weighted comparisons retain the full site mean and every incoming link.
The uniform scalar bootstrap includes flat and covariant output-gradient column
comparisons on every ambient link. REG-X still owes the normalized Gram, physical
assembly, exact source constants and original-domain common-read instance.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

local notation "𝔼" => EuclideanSpace ℂ κ

/-- Cell coercivity makes the scalar principal compression positive definite on every
Dirichlet support, including the empty support. No positivity assumption is added. -/
theorem posDef_multiscaleOperatorOn_of_isCellAverage
    (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n)) :
    (multiscaleOperatorOn S L k Ω U Q a).PosDef := by
  exact (isHermitian_multiscaleOperatorOn S).posDef_of_sum_mul_norm_sq_le
    (Γ := fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
      γ / layerScale L k Ω x.1.1 ^ 2)
    (fun x ↦ div_pos hγ (sq_pos_of_pos (layerScale_pos hgeom.one_le x.1.1)))
    (sum_mul_norm_sq_le_re_submatrix Subtype.val_injective
      (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec hgeom.one_le
        hgeom.nested hgeom.block ha hQ.cell))

/-- The actual zero-extended Dirichlet inverse is the canonical constrained Green
operator on the compressed Euclidean space. The extension retains all exterior zeros. -/
theorem dirichletSolution_eq_extend_constrainedGreen
    (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n))
    (f : (ι → ZMod n) × κ → ℂ) :
    dirichletSolution S L k Ω U Q a f = Function.extend Subtype.val
      ((⊤ : Submodule ℝ (EuclideanSpace ℂ {x : (ι → ZMod n) × κ // x.1 ∈ S})).constrainedGreen
        ((multiscaleOperatorOn S L k Ω U Q a).toEuclideanLin.restrictScalars ℝ)
        (posDef_multiscaleOperatorOn_of_isCellAverage hgeom ha hγ hQ S).isPosOn_top_toEuclideanLin
        (WithLp.toLp 2 (fun p ↦ f p.1)) :
          EuclideanSpace ℂ {x : (ι → ZMod n) × κ // x.1 ∈ S}) 0 := by
  have hpos := posDef_multiscaleOperatorOn_of_isCellAverage hgeom ha hγ hQ S
  rw [hpos.constrainedGreen_top_eq_inv_mulVec]
  rfl

omit [NeZero n] in
/-- The mass defect for the actual represented gauge-function mean. Contraction of
both coefficients is proved from the contour construction. The nearness premise is
the common-gauge analytic input; its original-boundary source instance is owed in REG-X. -/
theorem norm_euclideanField_gaugeAverage_mass_sub_flat_le
    [LinearOrder ι] [NeZero L] {B : Type*} [CStarAlgebra B] (N K : ℕ) [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B)
    (ρ : unitary B → unitary (𝔼 →L[ℂ] 𝔼))
    (W : (ι → ZMod (towerSize L N K)) → ℝ)
    (v : (ι → ZMod (towerSize L N K)) × κ → ℂ)
    (x : ι → ZMod (towerSize L N K)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hnear : ∀ y, layerCorner L k Ω y = layerCorner L k Ω x →
      ‖gaugeAverageKernel L N K F k Ω U (layerCorner L k Ω x) y ρ - 1‖ ≤ δ) :
    let Q := cellKernelMatrix L k Ω (fun c y ↦ gaugeAverageKernel L N K F k Ω U c y ρ)
    let Q₀ := cellKernelMatrix L k Ω (fun _ _ ↦ (1 : 𝔼 →L[ℂ] 𝔼))
    ‖euclideanField ((Qᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q) *ᵥ v) x -
      euclideanField ((Q₀ᴴ * diagonal (fun b ↦ (W b.1 : ℂ)) * Q₀) *ᵥ v) x‖ ≤
      2 * δ * |W (layerCorner L k Ω x)| *
        ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
          ‖euclideanField v y‖ := by
  exact norm_euclideanField_cellKernelMatrix_mass_sub_le
    (fun c y ↦ norm_gaugeAverageKernel_le_one F k Ω U c y ρ)
    (fun _ _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp)
    W v x hδ hnear

end LatticeGauge.Multiscale


namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ} [NeZero L]

omit [NeZero L] in
/-- Flat scalar cell-source bounds with every analytic premise discharged. Constants
precede the volume, depth, domains and support. Both values and all first differences
are read on the whole zero-extended field, including incoming boundary links. -/
theorem exists_norm_dirichletSolution_one_cell_le (hL : 2 ≤ L) :
    ∃ B δ ϱ : ℝ, 0 ≤ B ∧ 0 < δ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ S : Finset (ι → ZMod n),
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (f : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ M) →
    ∀ x : ι → ZMod n,
      let u := dirichletSolution S L k Ω 1
        (cellKernelMatrix L k Ω (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
        1 f
      ‖euclideanField u x‖ ≤ B * layerScale L k Ω x ^ 2 *
        Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) x)) * M ∧
      ∀ μ, ‖euclideanField (torusDiffMatrix 1 *ᵥ u) (x, μ)‖ ≤
        B * layerScale L k Ω x * Real.exp (-(δ * infLayerDist L k Ω
          (cellSites L k Ω c) (cellSites_nonempty hc) x)) * M := by
  have : NeZero L := ⟨by omega⟩
  have hγ : 0 < cellBound (Fintype.card ι) (1 / 2) 1 0 := cellBound_one_pos one_pos
  obtain ⟨B, δ, ϱ, α, hB, hδ, hα, H⟩ :=
    exists_norm_dirichletSolution_cellKernel_le ι κ hL one_pos hγ
  refine ⟨B, δ, ϱ, hB, hδ, fun n _ k Ω hgeom hsep S hS o ho ho' ↦ ?_⟩
  have hM : IsAveragingKernel o L k Ω
      (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (fun _ _ ↦ 1) 0 := by
    simpa only [layerTransport_one, Submonoid.coe_one] using
      (isAveragingKernel_layerTransport (o := o) (L := L) (k := k) (Ω := Ω)
        (U := (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))))
  have hQeq : cellKernelMatrix L k Ω (fun _ _ ↦
      (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) =
      layerCellSumMatrix o L k Ω 1 := by
    rw [← cellKernelMatrix_layerTransport]
    simp only [layerTransport_one, Submonoid.coe_one]
  have hQ := isCellAverage_layerCellSumMatrix (κ := κ) hgeom ho ho' le_rfl
    (U := 1) (fun c _ p _ ↦ by
      rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) zero_le_one
  rw [← hQeq] at hQ
  have hmain := H n k Ω hgeom hsep S hS o ho ho' 1 (fun _ _ ↦ 1) 0 hM le_rfl hQ
    0 le_rfl (by simpa using hα.le) (fun x _ ↦ ⟨1,
      fun l _ ↦ by simp [gaugeLink],
      fun z _ ↦ by simp [linkDivergence, divergence_apply, gaugeLink]⟩)
  intro c hc f M hfc hf x
  let f' : (ι → ZMod n) × κ → ℂ := fun y ↦ if y.1 ∈ S then f y else 0
  have hfc' : ∀ y, f' y ≠ 0 → layerCorner L k Ω y.1 = c := by
    intro y hy
    apply hfc y
    intro hz
    exact hy (by simp [f', hz])
  have hfs' : ∀ y, f' y ≠ 0 → y.1 ∈ S := by
    intro y hy
    by_contra hz
    exact hy (by simp [f', hz])
  have hf' : ∀ y, ‖euclideanField f' y‖ ≤ M := by
    intro y
    by_cases hy : y ∈ S
    · have heq : euclideanField f' y = euclideanField f y := by
        ext i
        simp [euclideanField, f', hy]
      rw [heq]
      exact hf y
    · have heq : euclideanField f' y = 0 := by
        ext i
        simp [euclideanField, f', hy]
      rw [heq, _root_.norm_zero]
      exact (norm_nonneg _).trans (hf y)
  have heq : dirichletSolution S L k Ω 1 (cellKernelMatrix L k Ω
      (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) 1 f' =
      dirichletSolution S L k Ω 1 (cellKernelMatrix L k Ω (fun _ _ ↦ 1)) 1 f := by
    simp only [dirichletSolution]
    congr 2
    funext p
    simp [f', p.2]
  simpa only [heq] using hmain c hc f' M hfc' hfs' hf' x

omit [Nonempty ι] [NeZero L] [DecidableEq κ] in
/-- Normalizing the output cell scale before exponential summation avoids a scale-ratio
loss. This is the zero source-scale specialization of the existing local-to-global
theorem; its output may be any normed complex space. -/
theorem norm_apply_le_layerScale_pow_mul_of_forall_cell_of_weight
    {n : ℕ} [NeZero n] {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hϱ : 1 < ϱ) {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] (Z → E)) (pos : Z → ι → ZMod n)
    {p : ℕ} {B δ : ℝ} (hB : 0 ≤ B)
    (hT : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (g : (ι → ZMod n) × κ → ℂ) (A : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ A) → ∀ z,
      ‖T g z‖ ≤ B * layerScale L k Ω (pos z) ^ p *
        Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) (pos z))) * A)
    {t δ' : ℝ} (ht : 0 ≤ t) (hδ' : 0 < δ') (htδ : t + δ' ≤ δ)
    (w : (ι → ZMod n) → ℝ)
    (hw : ∀ x y, w x ≤ layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x y + w y)
    (hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 2 / 2 * (ϱ - 1))
    (f : (ι → ZMod n) × κ → ℂ) {M : ℝ}
    (hf : ∀ y, ‖euclideanField f y‖ ≤ M * Real.exp (-(t * w y))) (z : Z) :
    ‖T f z‖ ≤ ((B * Real.exp (2 * t * Fintype.card ι)) *
      (Real.exp (δ' / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ' / 2))) *
      layerScale L k Ω (pos z) ^ p * M * Real.exp (-(t * w (pos z))) := by
  let T' : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] (Z → E) :=
    LinearMap.pi fun z ↦ (((layerScale L k Ω (pos z) ^ p : ℝ) : ℂ)⁻¹) •
      (LinearMap.proj z ∘ₗ T)
  have hT' : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (g : (ι → ZMod n) × κ → ℂ) (A : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ A) → ∀ z,
      ‖T' g z‖ ≤ B * layerScale L k Ω (pos z) ^ 0 *
        Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) (pos z))) * A := by
    intro c hc g A hgc hg z
    have hscale := pow_pos (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le (pos z)) p
    change ‖(((layerScale L k Ω (pos z) ^ p : ℝ) : ℂ)⁻¹) • T g z‖ ≤ _
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hscale.le]
    exact (mul_le_mul_of_nonneg_left (hT c hc g A hgc hg z) (inv_nonneg.2 hscale.le)).trans_eq
      (by simp only [pow_zero, mul_one]; field_simp)
  have hh := norm_apply_le_of_forall_cell_of_weight hgeom hsep hϱ T' pos hB hT'
    ht hδ' htδ w hw 0 (by simp only [Nat.add_zero, Nat.cast_zero, zero_mul]; positivity)
    hsum f (by simpa only [Nat.add_zero, pow_zero, one_mul] using hf) z
  have hscale := pow_pos (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le (pos z)) p
  change 1 * ‖(((layerScale L k Ω (pos z) ^ p : ℝ) : ℂ)⁻¹) • T f z‖ ≤ _ at hh
  rw [one_mul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hscale.le] at hh
  simp only [Nat.add_zero, pow_zero, mul_one] at hh
  rw [inv_mul_le_iff₀ hscale] at hh
  convert hh using 1; ring

omit [NeZero L] in
/-- The flat scalar inverse in exponential weighted value and full-gradient norms.
All flat analytic inputs are discharged by the preceding cell theorem, and summation
uses `layerSumConst`. Constants precede every torus and support. The logarithmic weight
may be any layer-Lipschitz function. This is an analytic baseline, not rs60 (9.1). -/
theorem exists_norm_exp_weight_dirichletSolution_one_le (hL : 2 ≤ L) :
    ∃ C τ ϱ : ℝ, 0 ≤ C ∧ 0 < τ ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ S : Finset (ι → ZMod n),
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ w : (ι → ZMod n) → ℝ,
      (∀ x y, w x ≤ layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x y + w y) →
    ∀ (f : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, ‖euclideanField f y‖ ≤ M * Real.exp (-(τ * w y))) →
    ∀ x : ι → ZMod n,
      let u := dirichletSolution S L k Ω 1
        (cellKernelMatrix L k Ω (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
        1 f
      ‖euclideanField u x‖ ≤ C * layerScale L k Ω x ^ 2 * M *
        Real.exp (-(τ * w x)) ∧
      ∀ μ, ‖euclideanField (torusDiffMatrix 1 *ᵥ u) (x, μ)‖ ≤
        C * layerScale L k Ω x * M * Real.exp (-(τ * w x)) := by
  classical
  obtain ⟨B, δ, ϱ₀, hB, hδ, H⟩ :=
    exists_norm_dirichletSolution_one_cell_le (ι := ι) (κ := κ) hL
  let ϱ := max ϱ₀ (2 + 16 * Fintype.card ι * Real.log L / δ)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hlarge : 2 + 16 * Fintype.card ι * Real.log L / δ ≤ ϱ := le_max_right _ _
  have hϱ : 1 < ϱ := by
    have : 0 ≤ 16 * Fintype.card ι * Real.log L / δ := by positivity
    linarith only [hlarge, this]
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ / 2 / 2 / 2 * (ϱ - 1) := by
    have hh := mul_le_mul_of_nonneg_left hlarge hδ.le
    have heq : δ * (2 + 16 * Fintype.card ι * Real.log L / δ) =
        2 * δ + 16 * Fintype.card ι * Real.log L := by field_simp
    rw [heq] at hh
    linarith only [hh, hδ]
  let C := (B * Real.exp (2 * (δ / 2) * Fintype.card ι)) *
    (Real.exp (δ / 2 / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ / 2 / 2))
  have hC : 0 ≤ C := by
    have := layerSumConst_nonneg (Fintype.card ι) L (δ / 2 / 2)
    dsimp only [C]
    positivity
  refine ⟨C, δ / 2, ϱ, hC, half_pos hδ, hϱ,
    fun n _ k Ω hgeom hsep S hS o ho ho' w hw f M hf x ↦ ?_⟩
  have hsep₀ := fun j hj hjk y hy z hz ↦
    (mul_le_mul_of_nonneg_right (le_max_left ϱ₀ _)
      (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt (hsep j hj hjk y hy z hz)
  have hS₀ := fun y hy z hz ↦ (le_max_left ϱ₀ _).trans_lt (hS y hy z hz)
  have hcell := H n k Ω hgeom hsep₀ S hS₀ o ho ho'
  let Tsol : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] ((ι → ZMod n) × κ → ℂ) :=
    Function.ExtendByZero.linearMap ℂ ℂ
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) ∘ₗ
      (multiscaleOperatorOn S L k Ω 1 (cellKernelMatrix L k Ω (fun _ _ ↦
        (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) 1)⁻¹.mulVecLin ∘ₗ
      LinearMap.funLeft ℂ ℂ Subtype.val
  have hTsol (g : (ι → ZMod n) × κ → ℂ) : Tsol g =
      dirichletSolution S L k Ω 1 (cellKernelMatrix L k Ω
        (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) 1 g := rfl
  let D₀ : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ := torusDiffMatrix 1
  dsimp only
  rw [← hTsol f]
  constructor
  · refine norm_apply_le_layerScale_pow_mul_of_forall_cell_of_weight (p := 2)
      hgeom hsep hϱ (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ Tsol) id hB
      (fun c hc g A hgc hg z ↦ by
        change ‖euclideanField (Tsol g) z‖ ≤ _
        rw [hTsol]
        exact (hcell c hc g A hgc hg z).1)
      (by positivity : 0 ≤ δ / 2) (half_pos hδ) (by linarith) w hw hsum f hf x
  · intro μ
    have hh := norm_apply_le_layerScale_pow_mul_of_forall_cell_of_weight (p := 1)
      hgeom hsep hϱ
      (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ D₀.mulVecLin ∘ₗ Tsol) Prod.fst hB
      (fun c hc g A hgc hg z ↦ by
        change ‖euclideanField (D₀ *ᵥ Tsol g) z‖ ≤ _
        rw [hTsol]
        simpa only [pow_one] using (hcell c hc g A hgc hg z.1).2 z.2)
      (by positivity : 0 ≤ δ / 2) (half_pos hδ) (by linarith) w hw hsum f hf (x, μ)
    change ‖euclideanField (D₀ *ᵥ Tsol f) (x, μ)‖ ≤
      C * layerScale L k Ω x ^ 1 * M * Real.exp (-(δ / 2 * w x)) at hh
    rw [pow_one] at hh
    exact hh

omit [NeZero L] in
/-- Uniform flat inverse bound for cell-corner exponential weights. Each of the input
and output weight conversions retains its own `exp (τ * card ι)` factor. The gradient
is taken after zero extension, on every link, including those entering the support. -/
theorem exists_norm_exp_layerCorner_weight_dirichletSolution_one_le (hL : 2 ≤ L) :
    ∃ C τ ϱ : ℝ, 0 ≤ C ∧ 0 < τ ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ S : Finset (ι → ZMod n),
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ (c : ι → ZMod n) (f : (ι → ZMod n) × κ → ℂ),
      let w := fun x ↦ Real.exp (τ * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω x) c)
      let u := dirichletSolution S L k Ω 1
        (cellKernelMatrix L k Ω (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
        1 f
      max ‖fun x ↦ (w x / layerScale L k Ω x ^ 2) • euclideanField u x‖
        ‖fun b : (ι → ZMod n) × ι ↦ (w b.1 / layerScale L k Ω b.1) •
          euclideanField (torusDiffMatrix 1 *ᵥ u) b‖ ≤
        Real.exp (τ * Fintype.card ι) * C * Real.exp (τ * Fintype.card ι) *
          ‖fun y ↦ w y • euclideanField f y‖ := by
  obtain ⟨C, τ, ϱ, hC, hτ, hϱ, H⟩ :=
    exists_norm_exp_weight_dirichletSolution_one_le (ι := ι) (κ := κ) hL
  refine ⟨C, τ, ϱ, hC, hτ, hϱ, fun n _ k Ω hgeom hsep S hS o ho ho' c f ↦ ?_⟩
  let D := layerDist
    (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
    (L : ℝ) k Ω
  let w := fun x ↦ Real.exp (τ * D (layerCorner L k Ω x) c)
  let E := Real.exp (τ * Fintype.card ι)
  let M := ‖fun y ↦ w y • euclideanField f y‖
  have hM : 0 ≤ M := norm_nonneg _
  have hE : 0 < E := Real.exp_pos _
  have hf (y : ι → ZMod n) :
      ‖euclideanField f y‖ ≤ (M * E) * Real.exp (-(τ * D y c)) := by
    have hh := norm_le_pi_norm (fun y ↦ w y • euclideanField f y) y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hh
    have hc := (exp_layerDist_layerCorner_le_mul hgeom (-τ) c y).1
    simp only [abs_neg, abs_of_pos hτ, neg_mul] at hc
    calc
      _ ≤ M / w y := (le_div_iff₀ (Real.exp_pos _)).2 (by
        change w y * ‖euclideanField f y‖ ≤ M at hh
        simpa only [mul_comm] using hh)
      _ = M * Real.exp (-(τ * D (layerCorner L k Ω y) c)) := by
        rw [div_eq_mul_inv, Real.exp_neg]
      _ ≤ M * (E * Real.exp (-(τ * D y c))) :=
        mul_le_mul_of_nonneg_left hc hM
      _ = _ := by ring
  have hbase := H n k Ω hgeom hsep S hS o ho ho' (fun x ↦ D x c)
    (fun x y ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) x y c) f (M * E) hf
  have hweight (x : ι → ZMod n) : w x * Real.exp (-(τ * D x c)) ≤ E := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    simpa only [abs_of_pos hτ] using (exp_layerDist_layerCorner_le_mul hgeom τ c x).1
  have hbound (x : ι → ZMod n) (p : ℕ) {a : ℝ}
      (ha : a ≤ C * layerScale L k Ω x ^ p * (M * E) *
        Real.exp (-(τ * D x c))) :
      w x / layerScale L k Ω x ^ p * a ≤ E * C * E * M := by
    have hp := pow_pos (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x) p
    calc
      _ ≤ w x / layerScale L k Ω x ^ p *
          (C * layerScale L k Ω x ^ p * (M * E) * Real.exp (-(τ * D x c))) :=
        mul_le_mul_of_nonneg_left ha (div_nonneg (Real.exp_pos _).le hp.le)
      _ = (C * (M * E)) * (w x * Real.exp (-(τ * D x c))) := by field_simp
      _ ≤ (C * (M * E)) * E := mul_le_mul_of_nonneg_left (hweight x) (by positivity)
      _ = _ := by ring
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ E * C * E * M)).2
    intro x
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos (Real.exp_pos _) (sq_pos_of_pos
        (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x)))]
    exact hbound x 2 (hbase x).1
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ E * C * E * M)).2
    intro b
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _)
      (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le b.1))]
    simpa only [pow_one] using hbound b.1 1 (by
      simpa only [pow_one] using (hbase b.1).2 b.2)

end LatticeGauge.Multiscale

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

local notation "𝔼" => EuclideanSpace ℂ κ

/-- The actual principal-compression Neumann estimate in weighted value and full-gradient
seminorms. Positivity follows from the cell bounds. This is the analytic reduction with
an arbitrary flat inverse bound; the uniform flat bound is proved above. REG-X owes
its original-boundary source instance. No incoming link or complete-cell read is removed. -/
theorem norm_weight_dirichletSolution_le_and_sub
    (hgeom : IsMultiscaleGeometry L k Ω) (S : Finset (ι → ZMod n))
    (w : (ι → ZMod n) → ℝ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    {γ γ₀ C ε : ℝ} (hγ : 0 < γ) (hγ₀ : 0 < γ₀) (hC : 0 ≤ C)
    (hQ : IsCellAverage L k Ω U Q 1 γ)
    (hQ₀ : IsCellAverage L k Ω 1
      (cellKernelMatrix L k Ω (fun _ _ ↦ (1 : 𝔼 →L[ℂ] 𝔼))) 1 γ₀)
    (hG : ∀ f : (ι → ZMod n) × κ → ℂ,
      let u := dirichletSolution S L k Ω 1
        (cellKernelMatrix L k Ω (fun _ _ ↦ (1 : 𝔼 →L[ℂ] 𝔼))) 1 f
      max ‖fun x ↦ (w x / layerScale L k Ω x ^ 2) • euclideanField u x‖
        ‖fun b : (ι → ZMod n) × ι ↦ (w b.1 / layerScale L k Ω b.1) •
          euclideanField (torusDiffMatrix 1 *ᵥ u) b‖ ≤
        C * ‖fun x ↦ w x • euclideanField f x‖)
    (hdef : ∀ v : (ι → ZMod n) × κ → ℂ,
      ‖fun x ↦ w x • euclideanField
        ((multiscaleOperator L k Ω U Q 1 -
          multiscaleOperator L k Ω 1
            (cellKernelMatrix L k Ω (fun _ _ ↦ (1 : 𝔼 →L[ℂ] 𝔼))) 1) *ᵥ v) x‖ ≤
      ε * max ‖fun x ↦ (w x / layerScale L k Ω x ^ 2) • euclideanField v x‖
        ‖fun b : (ι → ZMod n) × ι ↦ (w b.1 / layerScale L k Ω b.1) •
          euclideanField (torusDiffMatrix 1 *ᵥ v) b‖)
    (hCε : C * ε ≤ 1 / 2) (f g : (ι → ZMod n) × κ → ℂ) :
    let P := fun v : (ι → ZMod n) × κ → ℂ ↦ max
      ‖fun x ↦ (w x / layerScale L k Ω x ^ 2) • euclideanField v x‖
      ‖fun b : (ι → ZMod n) × ι ↦ (w b.1 / layerScale L k Ω b.1) •
        euclideanField (torusDiffMatrix 1 *ᵥ v) b‖
    let u := dirichletSolution S L k Ω U Q 1 g
    let u₀ := dirichletSolution S L k Ω 1
      (cellKernelMatrix L k Ω (fun _ _ ↦ (1 : 𝔼 →L[ℂ] 𝔼))) 1 f
    P u ≤ 2 * C * ‖fun x ↦ w x • euclideanField g x‖ ∧
      P (u - u₀) ≤ 2 * C * (‖fun x ↦ w x • euclideanField (g - f) x‖ + ε * P u₀) := by
  let I := {x : (ι → ZMod n) × κ // x.1 ∈ S}
  let Ext : EuclideanSpace ℂ I →ₗ[ℝ] ((ι → ZMod n) × κ → ℂ) :=
    (Function.ExtendByZero.linearMap ℂ ℂ (Subtype.val : I → (ι → ZMod n) × κ) ∘ₗ
      (WithLp.linearEquiv 2 ℂ (I → ℂ)).toLinearMap).restrictScalars ℝ
  let Y : ((ι → ZMod n) × κ → ℂ) →ₗ[ℝ] ((ι → ZMod n) → 𝔼) :=
    LinearMap.pi fun x ↦ w x •
      ((LinearMap.proj x).comp ((euclideanFieldLinearMap _ κ).restrictScalars ℝ))
  let V : ((ι → ZMod n) × κ → ℂ) →ₗ[ℝ] ((ι → ZMod n) → 𝔼) :=
    LinearMap.pi fun x ↦ (w x / layerScale L k Ω x ^ 2) •
      ((LinearMap.proj x).comp ((euclideanFieldLinearMap _ κ).restrictScalars ℝ))
  let D : ((ι → ZMod n) × κ → ℂ) →ₗ[ℝ] (((ι → ZMod n) × ι) → 𝔼) :=
    LinearMap.pi fun b ↦ (w b.1 / layerScale L k Ω b.1) •
      ((LinearMap.proj b).comp
        ((euclideanFieldLinearMap _ κ ∘ₗ (torusDiffMatrix 1).mulVecLin).restrictScalars ℝ))
  let p : Seminorm ℝ (EuclideanSpace ℂ I) :=
    ((normSeminorm ℝ _).comp (V ∘ₗ Ext)) ⊔ ((normSeminorm ℝ _).comp (D ∘ₗ Ext))
  let q : Seminorm ℝ (EuclideanSpace ℂ I) := (normSeminorm ℝ _).comp (Y ∘ₗ Ext)
  let A := multiscaleOperatorOn S L k Ω 1
    (cellKernelMatrix L k Ω (fun _ _ ↦ (1 : 𝔼 →L[ℂ] 𝔼))) 1
  let T := multiscaleOperatorOn S L k Ω U Q 1
  have hA : A.PosDef := posDef_multiscaleOperatorOn_of_isCellAverage hgeom
    zero_le_one hγ₀ hQ₀ S
  have hTA : A + (T - A) = T := by abel
  have hT : (A + (T - A)).PosDef := by
    rw [hTA]
    exact posDef_multiscaleOperatorOn_of_isCellAverage hgeom zero_le_one hγ hQ S
  have hres (v : EuclideanSpace ℂ I) : (fun z : I ↦ Ext v z.1) = v.ofLp := by
    funext z
    exact Subtype.val_injective.extend_apply v.ofLp 0 z
  have hsol (B : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
      (Z : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      (v : EuclideanSpace ℂ I) :
      dirichletSolution S L k Ω Z B 1 (Ext v) =
        Ext ((multiscaleOperatorOn S L k Ω Z B 1)⁻¹.toEuclideanLin v) := by
    unfold dirichletSolution
    rw [hres]
    rfl
  have hflat (v : EuclideanSpace ℂ I) : p (A⁻¹.toEuclideanLin v) ≤ C * q v := by
    have hh := hG (Ext v)
    rw [hsol] at hh
    exact hh
  have hcut (v : (ι → ZMod n) × κ → ℂ) :
      q (WithLp.toLp 2 (fun z : I ↦ v z.1)) ≤ ‖Y v‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg (Y v))).2
    intro x
    change ‖w x • euclideanField (Ext (WithLp.toLp 2 (fun z : I ↦ v z.1))) x‖ ≤ ‖Y v‖
    by_cases hx : x ∈ S
    · have he : euclideanField (Ext (WithLp.toLp 2 (fun z : I ↦ v z.1))) x =
          euclideanField v x := by
        ext i
        exact Subtype.val_injective.extend_apply (fun z : I ↦ v z.1) 0 ⟨(x, i), hx⟩
      rw [he]
      exact norm_le_pi_norm (Y v) x
    · have he : euclideanField (Ext (WithLp.toLp 2 (fun z : I ↦ v z.1))) x = 0 := by
        ext i
        exact Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hx (by
          have hs := z.2
          rw [hz] at hs
          exact hs)
      rw [he, smul_zero, _root_.norm_zero]
      exact norm_nonneg _
  have hB (v : EuclideanSpace ℂ I) : q ((T - A).toEuclideanLin v) ≤ ε * p v := by
    have he : (T - A).toEuclideanLin v = WithLp.toLp 2 (fun z : I ↦
        ((multiscaleOperator L k Ω U Q 1 -
          multiscaleOperator L k Ω 1 (cellKernelMatrix L k Ω (fun _ _ ↦ (1 : 𝔼 →L[ℂ] 𝔼))) 1) *ᵥ
            Ext v) z.1) := by
      apply (WithLp.linearEquiv 2 ℂ (I → ℂ)).injective
      exact submatrix_mulVec_eq_mulVec_extend Subtype.val_injective Subtype.val
        (multiscaleOperator L k Ω U Q 1 - multiscaleOperator L k Ω 1
          (cellKernelMatrix L k Ω (fun _ _ ↦ (1 : 𝔼 →L[ℂ] 𝔼))) 1) v.ofLp
    rw [he]
    exact (hcut _).trans (hdef (Ext v))
  let fS : EuclideanSpace ℂ I := WithLp.toLp 2 (fun z : I ↦ f z.1)
  let gS : EuclideanSpace ℂ I := WithLp.toLp 2 (fun z : I ↦ g z.1)
  have hinv := Matrix.seminorm_inv_add_mulVec_le_of_mul_le hA hT p q hC hflat hB hCε gS
  have hsub := Matrix.seminorm_inv_add_mulVec_sub_le hA hT p q hC hflat hB hCε fS gS
  rw [hTA] at hinv hsub
  constructor
  · exact hinv.trans (mul_le_mul_of_nonneg_left (hcut g) (by positivity))
  · have hdiff : gS - fS = WithLp.toLp 2 (fun z : I ↦ (g - f) z.1) := rfl
    rw [hdiff] at hsub
    have hh := hsub.trans (mul_le_mul_of_nonneg_left
      (add_le_add (hcut (g - f)) le_rfl) (by positivity : 0 ≤ 2 * C))
    change max ‖V (Ext (T⁻¹.toEuclideanLin gS - A⁻¹.toEuclideanLin fS))‖
      ‖D (Ext (T⁻¹.toEuclideanLin gS - A⁻¹.toEuclideanLin fS))‖ ≤ _ at hh
    rw [map_sub Ext] at hh
    exact hh

end LatticeGauge.Multiscale

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

local notation "𝔼" => EuclideanSpace ℂ κ

/-- Adjoint cell sources read the entire cell. A contracting kernel gives a bounded
source, and its nearness to the identity gives the source difference, with no volume
or colour-dimension factor. Corner weights centered at that cell are exactly one. -/
theorem norm_exp_weight_conjTranspose_cellKernelMatrix_single_le
    (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼)
    (hM : ∀ c x, ‖M c x‖ ≤ 1) (c : ι → ZMod n) (z : 𝔼) (τ : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hnear : ∀ x, layerCorner L k Ω x = c → ‖M c x - 1‖ ≤ ε) :
    let s := fun b : (ι → ZMod n) × κ ↦ if b.1 = c then z b.2 else 0
    let g := (cellKernelMatrix L k Ω M)ᴴ *ᵥ s
    let f := (cellKernelMatrix L k Ω (fun _ _ ↦ (1 : 𝔼 →L[ℂ] 𝔼)))ᴴ *ᵥ s
    let w := fun x ↦ Real.exp (τ * layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω (layerCorner L k Ω x) c)
    ‖fun x ↦ w x • euclideanField g x‖ ≤ ‖z‖ ∧
      ‖fun x ↦ w x • euclideanField (g - f) x‖ ≤ ε * ‖z‖ := by
  let s := fun b : (ι → ZMod n) × κ ↦ if b.1 = c then z b.2 else 0
  have hread (R : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼)
      (x : ι → ZMod n) :
      euclideanField ((cellKernelMatrix L k Ω R)ᴴ *ᵥ s) x =
        if layerCorner L k Ω x = c then star (R c x) z else 0 := by
    rw [euclideanField_conjTranspose_cellKernelMatrix_mulVec]
    split_ifs with hx
    · have hs : euclideanField s (layerCorner L k Ω x) = z := by
        ext i
        simp [euclideanField, s, hx]
      rw [hs, hx]
    · have hs : euclideanField s (layerCorner L k Ω x) = 0 := by
        ext i
        simp [euclideanField, s, hx]
      rw [hs, map_zero]
  dsimp only
  constructor
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2
    intro x
    rw [hread]
    split_ifs with hx
    · simp only [hx, layerDist_self (Nat.cast_nonneg L), mul_zero,
        Real.exp_zero, one_smul]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [_root_.norm_star (M c x)]
        exact (mul_le_mul_of_nonneg_right (hM c x) (norm_nonneg z)).trans_eq (one_mul _))
    · simp
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg hε (norm_nonneg z))).2
    intro x
    have he : euclideanField
        ((cellKernelMatrix L k Ω M)ᴴ *ᵥ s -
          (cellKernelMatrix L k Ω (fun _ _ ↦ (1 : 𝔼 →L[ℂ] 𝔼)))ᴴ *ᵥ s) x =
        euclideanField ((cellKernelMatrix L k Ω M)ᴴ *ᵥ s) x -
          euclideanField ((cellKernelMatrix L k Ω (fun _ _ ↦ (1 : 𝔼 →L[ℂ] 𝔼)))ᴴ *ᵥ s) x := by
      ext i
      rfl
    rw [he, hread, hread]
    split_ifs with hx
    · simp only [hx, layerDist_self (Nat.cast_nonneg L), mul_zero,
        Real.exp_zero, one_smul, _root_.star_one, one_apply_eq_self]
      have hs := _root_.star_sub (M c x) (1 : 𝔼 →L[ℂ] 𝔼)
      have heq : star (M c x) z - z = star (M c x - 1) z := by
        rw [hs, _root_.star_one, _root_.sub_apply, one_apply_eq_self]
      rw [heq]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by
        rw [_root_.norm_star (M c x - 1)]
        exact mul_le_mul_of_nonneg_right (hnear x hx) (norm_nonneg z))
    · simp only [sub_self, smul_zero, _root_.norm_zero]
      exact mul_nonneg hε (norm_nonneg z)

end LatticeGauge.Multiscale

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ} [NeZero L]

/-- Uniform weighted bootstrap for the actual represented contour mean. Flat inversion,
cell coercivity and coefficient contraction are discharged by their constructions.
The analytic common-gauge link, divergence and mean bounds remain explicit: REG-X owes
these on the original source domains. The defect coefficient is `d * (3 + J) + 2`;
the flat inverse constant retains both site-to-corner exponential factors.
The column comparison includes values, flat gradients and actual covariant output
gradients on all ambient links, including entering links. Its constants are internal
witnesses, not an identification of rs60 (3.4) or (3.8). -/
theorem exists_norm_exp_weight_dirichletSolution_gaugeAverage_le_and_sub
    {B : Type*} [CStarAlgebra B]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) (hL : 2 ≤ L) :
    ∃ C τ ϱ δ₀ : ℝ, 0 ≤ C ∧ 0 < τ ∧ 1 < ϱ ∧ 0 < δ₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ S : Finset (ι → ZMod (towerSize L N K)),
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (δ : ℝ),
      0 ≤ δ → δ ≤ δ₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
          δ / layerScale L k Ω p.site ^ 2) →
    ∀ H ε : ℝ, 0 < H → 0 ≤ ε → ε ≤ 1 →
      (∀ x, layerScale L k Ω x ≤ H) →
      (∀ l, ‖(ρ (U l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε / H) →
      (∀ x, ‖divergence (Pi.single · 1)
        (fun l ↦ (ρ (U l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) x‖ ≤
          Fintype.card ι * ε / H ^ 2) →
      (∀ x y, layerCorner L k Ω y = layerCorner L k Ω x →
        ‖gaugeAverageKernel L N K F k Ω U (layerCorner L k Ω x) y ρ - 1‖ ≤ ε) →
    ∀ (c : ι → ZMod (towerSize L N K))
      (f g : (ι → ZMod (towerSize L N K)) × κ → ℂ),
      let w := fun x ↦ Real.exp (τ * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
        (L : ℝ) k Ω (layerCorner L k Ω x) c)
      let Cw := Real.exp (τ * Fintype.card ι) * C * Real.exp (τ * Fintype.card ι)
      let J := Real.exp (τ * (2 * Fintype.card ι + 2))
      let εw := (Fintype.card ι * (3 + J) + 2) * ε
      Cw * εw ≤ 1 / 2 →
      let P := fun v : (ι → ZMod (towerSize L N K)) × κ → ℂ ↦ max
        ‖fun x ↦ (w x / layerScale L k Ω x ^ 2) • euclideanField v x‖
        ‖fun b : (ι → ZMod (towerSize L N K)) × ι ↦
          (w b.1 / layerScale L k Ω b.1) • euclideanField (torusDiffMatrix 1 *ᵥ v) b‖
      let u := dirichletSolution S L k Ω (ρ ∘ U)
        (cellKernelMatrix L k Ω (fun c y ↦ gaugeAverageKernel L N K F k Ω U c y ρ)) 1 g
      let u₀ := dirichletSolution S L k Ω 1
        (cellKernelMatrix L k Ω (fun _ _ ↦
          (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) 1 f
      (P u ≤ 2 * Cw * ‖fun x ↦ w x • euclideanField g x‖ ∧
        P (u - u₀) ≤ 2 * Cw *
          (‖fun x ↦ w x • euclideanField (g - f) x‖ + εw * P u₀)) ∧
      ∀ z : EuclideanSpace ℂ κ,
        let s := fun b : (ι → ZMod (towerSize L N K)) × κ ↦ if b.1 = c then z b.2 else 0
        let v := dirichletSolution S L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c y ↦ gaugeAverageKernel L N K F k Ω U c y ρ)) 1
          ((cellKernelMatrix L k Ω
            (fun c y ↦ gaugeAverageKernel L N K F k Ω U c y ρ))ᴴ *ᵥ s)
        let v₀ := dirichletSolution S L k Ω 1
          (cellKernelMatrix L k Ω (fun _ _ ↦
            (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) 1
          ((cellKernelMatrix L k Ω (fun _ _ ↦
            (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *ᵥ s)
        (P v ≤ 2 * Cw * ‖z‖ ∧ P (v - v₀) ≤
          2 * Cw * ε * (1 + (Fintype.card ι * (3 + J) + 2) * Cw) * ‖z‖) ∧
        ‖fun b : (ι → ZMod (towerSize L N K)) × ι ↦
          (w b.1 / layerScale L k Ω b.1) •
            euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ v) b‖ ≤
          2 * Cw * (1 + ε * (L : ℝ) ^ 2 * J) * ‖z‖ ∧
        ‖fun b : (ι → ZMod (towerSize L N K)) × ι ↦
          (w b.1 / layerScale L k Ω b.1) •
            (euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ v) b -
              euclideanField (torusDiffMatrix 1 *ᵥ v₀) b)‖ ≤
          2 * Cw * ε * (1 + (Fintype.card ι * (3 + J) + 2) * Cw +
            (L : ℝ) ^ 2 * J) * ‖z‖ := by
  obtain ⟨C, τ, ϱ₀, hC, hτ, hϱ₀, Hflat⟩ :=
    exists_norm_exp_layerCorner_weight_dirichletSolution_one_le (ι := ι) (κ := κ) hL
  obtain ⟨γ, δ₀, ϱ₁, hγ, hδ₀, Hcell⟩ :=
    exists_isCellAverage_gaugeAverageKernel_of_plaquette_map ι κ ρ hCρ hρ hL one_pos
  refine ⟨C, τ, max ϱ₀ ϱ₁, δ₀, hC, hτ, hϱ₀.trans_le (le_max_left _ _), hδ₀,
    fun N K _ k Ω hgeom hk hsep S hS F hF U δ hδ hδ₁ hpla H ε hH hε hε₁
      hscale hU hdiv hnear c f g hsmall ↦ ?_⟩
  let o : List ι := (univ : Finset ι).toList
  have ho : o.Nodup := nodup_toList _
  have ho' : ∀ μ, μ ∈ o := fun μ ↦ mem_toList.2 (mem_univ μ)
  have hsep₀ := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right (le_max_left ϱ₀ ϱ₁)
      (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt (hsep j hj hjk x hx y hy)
  have hsep₁ := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right (le_max_right ϱ₀ ϱ₁)
      (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt (hsep j hj hjk x hx y hy)
  have hS₀ := fun x hx y hy ↦ (le_max_left ϱ₀ ϱ₁).trans_lt (hS x hx y hy)
  have hQ := Hcell N K k Ω hgeom hk hsep₁ o ho ho' F hF U δ hδ hδ₁ hpla
  have hQeq : cellKernelMatrix L k Ω (fun _ _ ↦
      (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) =
      layerCellSumMatrix o L k Ω 1 := by
    rw [← cellKernelMatrix_layerTransport]
    simp only [layerTransport_one, Submonoid.coe_one]
  have hQ₀ := isCellAverage_layerCellSumMatrix (κ := κ) hgeom ho ho' le_rfl
    (U := 1) (fun c _ p _ ↦ by
      rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) zero_le_one
  rw [← hQeq] at hQ₀
  let w := fun x ↦ Real.exp (τ * layerDist
    (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K))))
    (L : ℝ) k Ω (layerCorner L k Ω x) c)
  let J := Real.exp (τ * (2 * Fintype.card ι + 2))
  have hJ : 1 ≤ J := Real.one_le_exp (by positivity)
  have hwin (x : ι → ZMod (towerSize L N K)) (μ : ι) :
      w x ≤ J * w (x - Pi.single μ 1) := by
    refine (exp_layerDist_layerCorner_le_mul_of_sub_single hgeom hτ.le c x μ).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_left _ hτ.le
    linarith
  have hboot := norm_weight_dirichletSolution_le_and_sub hgeom S w (ρ ∘ U)
    (cellKernelMatrix L k Ω (fun c y ↦ gaugeAverageKernel L N K F k Ω U c y ρ))
    hγ (cellBound_one_pos (ι := ι) one_pos) (by positivity) hQ hQ₀
    (Hflat (towerSize L N K) k Ω hgeom hsep₀ S hS₀ o ho ho' c)
    (fun v ↦ norm_weight_multiscaleOperator_sub_flat_le_sharp hgeom hH hJ hε hε₁ hscale
      w (fun _ ↦ Real.exp_pos _) (fun x y hxy ↦ by simp only [w, hxy]) hwin
      (ρ ∘ U) hU hdiv _ (fun c y ↦ norm_gaugeAverageKernel_le_one F k Ω U c y ρ) hnear v)
    hsmall
  have hwnext (x : ι → ZMod (towerSize L N K)) (μ : ι) :
      w x ≤ J * w (x + Pi.single μ 1) := by
    refine (exp_layerDist_layerCorner_le_mul_of_add_single hgeom hτ.le c x μ).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_left _ hτ.le
    linarith
  let P := fun v : (ι → ZMod (towerSize L N K)) × κ → ℂ ↦ max
    ‖fun x ↦ (w x / layerScale L k Ω x ^ 2) • euclideanField v x‖
    ‖fun b : (ι → ZMod (towerSize L N K)) × ι ↦
      (w b.1 / layerScale L k Ω b.1) • euclideanField (torusDiffMatrix 1 *ᵥ v) b‖
  have hcov (v v₀ : (ι → ZMod (towerSize L N K)) × κ → ℂ) :
      ‖fun b : (ι → ZMod (towerSize L N K)) × ι ↦
        (w b.1 / layerScale L k Ω b.1) •
          (euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ v) b -
            euclideanField (torusDiffMatrix 1 *ᵥ v₀) b)‖ ≤
      P (v - v₀) + ε * (L : ℝ) ^ 2 * J * P v := by
    have hdef := norm_weight_torusDiffMatrix_sub_one_le hgeom hsep
      (le_of_lt (hϱ₀.trans_le (le_max_left _ _))) hH (zero_le_one.trans hJ) hε hscale w
      (fun _ ↦ Real.exp_pos _) hwnext (ρ ∘ U) hU v
    have heq :
        (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
          (w b.1 / layerScale L k Ω b.1) •
            (euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ v) b -
              euclideanField (torusDiffMatrix 1 *ᵥ v₀) b)) =
        (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
          (w b.1 / layerScale L k Ω b.1) •
            euclideanField (torusDiffMatrix 1 *ᵥ (v - v₀)) b) +
        (fun b : (ι → ZMod (towerSize L N K)) × ι ↦
          (w b.1 / layerScale L k Ω b.1) •
            (euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ v) b -
              euclideanField (torusDiffMatrix 1 *ᵥ v) b)) := by
      funext b
      simp only [Pi.add_apply]
      rw [Matrix.mulVec_sub]
      have he (u t : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) :
          euclideanField (u - t) b = euclideanField u b - euclideanField t b := rfl
      rw [he, ← smul_add]
      congr 1
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (le_max_right _ _)
      (hdef.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))))
  refine ⟨hboot f g, fun z ↦ ?_⟩
  let M := fun c y ↦ gaugeAverageKernel L N K F k Ω U c y ρ
  let s := fun b : (ι → ZMod (towerSize L N K)) × κ ↦ if b.1 = c then z b.2 else 0
  let f₀ := (cellKernelMatrix L k Ω (fun _ _ ↦
    (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *ᵥ s
  let g₀ := (cellKernelMatrix L k Ω M)ᴴ *ᵥ s
  let Cw := Real.exp (τ * Fintype.card ι) * C * Real.exp (τ * Fintype.card ι)
  let εw := (Fintype.card ι * (3 + J) + 2) * ε
  have hCw : 0 ≤ Cw := by positivity
  have hεw : 0 ≤ εw := by positivity
  have hsrc := norm_exp_weight_conjTranspose_cellKernelMatrix_single_le
    (L := L) (k := k) (Ω := Ω) M
    (fun c y ↦ norm_gaugeAverageKernel_le_one F k Ω U c y ρ) c z τ hε
    (fun x hx ↦ by simpa only [hx] using hnear x x rfl)
  have hsrc₀ := (norm_exp_weight_conjTranspose_cellKernelMatrix_single_le
    (L := L) (k := k) (Ω := Ω)
    (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (fun _ _ ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)
    c z τ le_rfl (fun x _ ↦ by simp)).1
  have hflat := (Hflat (towerSize L N K) k Ω hgeom hsep₀ S hS₀ o ho ho' c f₀).trans
    (mul_le_mul_of_nonneg_left hsrc₀ hCw)
  let v := dirichletSolution S L k Ω (ρ ∘ U) (cellKernelMatrix L k Ω M) 1 g₀
  let v₀ := dirichletSolution S L k Ω 1
    (cellKernelMatrix L k Ω (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
    1 f₀
  have hb := hboot f₀ g₀
  have hvalues : P v ≤ 2 * Cw * ‖z‖ ∧ P (v - v₀) ≤
      2 * Cw * ε * (1 + (Fintype.card ι * (3 + J) + 2) * Cw) * ‖z‖ := by
    constructor
    · exact hb.1.trans (mul_le_mul_of_nonneg_left hsrc.1 (by positivity))
    · refine hb.2.trans ((mul_le_mul_of_nonneg_left
        (add_le_add hsrc.2 (mul_le_mul_of_nonneg_left hflat hεw))
        (by positivity : 0 ≤ 2 * Cw)).trans_eq ?_)
      dsimp only [εw]
      ring
  refine ⟨hvalues, ?_, ?_⟩
  · have hh := hcov v 0
    have hzero (b : (ι → ZMod (towerSize L N K)) × ι) :
        euclideanField (0 : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) b = 0 := rfl
    simp only [Matrix.mulVec_zero, hzero, sub_zero] at hh
    refine hh.trans ((add_le_add hvalues.1
      (mul_le_mul_of_nonneg_left hvalues.1 (by positivity))).trans_eq ?_)
    ring
  · exact (hcov v v₀).trans ((add_le_add hvalues.2
      (mul_le_mul_of_nonneg_left hvalues.1 (by positivity))).trans_eq (by ring))

end LatticeGauge.Multiscale
