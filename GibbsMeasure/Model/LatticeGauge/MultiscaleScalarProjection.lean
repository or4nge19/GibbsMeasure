/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleScalarGram
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageLocality
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainSequence
public import GibbsMeasure.Model.LatticeGauge.GaugeFieldCutoff
public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredKernelScaling

/-!
# Physical density assembly for the scalar Landau projection

The existing measured product composes the actual Landau complement with independent
left and right reads. Both coarse integration volumes cancel exactly. Read orders
`e` and `e'` give the fine density `η^(-d-e-e')` from the forward density factors
`η^(2-e)`, `η^(2-e')` and the middle density `η^(-d-4)`.

Pointwise comparison is reduced to the actual colour-fibre gradient columns and
normalized scalar Gram. Fine-density counting keeps the distinct row and column
scale ratios. The conservative coefficients are weaker constants, NOT rs60
(4.10) or (4.11). The actual pointwise and physical absolute-sum common-gauge specializations are
uniform in mesh, volume and depth. The actual contour means and differentiated
projection are local on the original domain of every domain sequence. REG-X still
owes simultaneous source common-gauge analytic inputs and the literal source constants.
-/

@[expose] public section

open Matrix Finset
open scoped NNReal Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}
  {U : LatticeLink (ι → ZMod n) ι →
    unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- The actual Landau complement with arbitrary independent reads is the measured
composition of its forward densities and middle density. Both coarse integration
volumes are retained. This identity holds for every Dirichlet support, with no
Gram-invertibility, boundary collar or gauge-smallness assumption. -/
theorem physical_read_one_sub_multiscaleLandauProjection
    {α β : Type*} (S : Finset (ι → ZMod n))
    (P : Matrix α {b : (ι → ZMod n) × κ // b.1 ∈ S} ℂ)
    (R : Matrix β {b : (ι → ZMod n) × κ // b.1 ∈ S} ℂ)
    {η : ℝ} (hη : η ≠ 0) (e e' : ℤ)
    (μ ν : CornerIndex L k Ω S κ → ℝ)
    (hμ : ∀ i, μ i ≠ 0) (hν : ∀ j, ν j ≠ 0) :
    let X := (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ
    let E := (η ^ (2 - e) : ℝ) • (P * X)
    let E' := (η ^ (2 - e') : ℝ) • (R * X)
    let C := (η ^ (-(Fintype.card ι : ℤ) - 4) : ℝ) •
      (cornerGreenSq S L k Ω U Q a)⁻¹
    measuredMul ν (measuredMul μ
        (E * diagonal (fun i ↦ (μ i : ℂ)⁻¹)) C)
        (E' * diagonal (fun j ↦ (ν j : ℂ)⁻¹))ᴴ =
      (η ^ (-(Fintype.card ι : ℤ) - e - e') : ℝ) •
        (P * (1 - multiscaleLandauProjection S L k Ω U Q a) * Rᴴ) := by
  dsimp only
  have hleft : diagonal (fun i ↦ (μ i : ℂ)⁻¹) * diagonal (fun i ↦ (μ i : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hμ _)), diagonal_one]
  have hright : diagonal (fun j ↦ (ν j : ℂ)) *
      (diagonal (fun j ↦ (ν j : ℂ)⁻¹))ᴴ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal]
    simp only [Pi.star_apply, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hν _)), diagonal_one]
  let X := (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ
  let E := (η ^ (2 - e) : ℝ) • (P * X)
  let E' := (η ^ (2 - e') : ℝ) • (R * X)
  let C := (η ^ (-(Fintype.card ι : ℤ) - 4) : ℝ) •
    (cornerGreenSq S L k Ω U Q a)⁻¹
  change (E * diagonal (fun i ↦ (μ i : ℂ)⁻¹)) * diagonal (fun i ↦ (μ i : ℂ)) * C *
      diagonal (fun j ↦ (ν j : ℂ)) *
        (E' * diagonal (fun j ↦ (ν j : ℂ)⁻¹))ᴴ = _
  trans E * C * E'ᴴ
  · calc
      _ = E * (diagonal (fun i ↦ (μ i : ℂ)⁻¹) * diagonal (fun i ↦ (μ i : ℂ))) * C *
          (diagonal (fun j ↦ (ν j : ℂ)) *
            (diagonal (fun j ↦ (ν j : ℂ)⁻¹))ᴴ) * E'ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hleft, hright, Matrix.mul_one, Matrix.mul_one]
  dsimp only [E, E', C, X]
  rw [one_sub_multiscaleLandauProjection]
  simp only [Matrix.smul_mul, Matrix.mul_smul, conjTranspose_smul,
    star_trivial, conjTranspose_mul, smul_smul, Matrix.mul_assoc]
  congr 1
  rw [← zpow_add₀ hη, ← zpow_add₀ hη]
  congr 1
  ring

/-- Physical coarse cell volumes are admissible in the exact density assembly.
All ambient covariant links are read, including those based outside the support. -/
theorem physical_covariant_one_sub_multiscaleLandauProjection
    (hL : 0 < L) (S : Finset (ι → ZMod n)) {η : ℝ} (hη : η ≠ 0) :
    let X := (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ
    let D := (torusDiffMatrix U).submatrix id
      (Subtype.val : {b : (ι → ZMod n) × κ // b.1 ∈ S} → (ι → ZMod n) × κ)
    let E := η • (D * X)
    let μ := fun i : CornerIndex L k Ω S κ ↦
      (η * layerScale L k Ω i.1.1) ^ Fintype.card ι
    let C := (η ^ (-(Fintype.card ι : ℤ) - 4) : ℝ) •
      (cornerGreenSq S L k Ω U Q a)⁻¹
    measuredMul μ (measuredMul μ (E * diagonal (fun i ↦ (μ i : ℂ)⁻¹)) C)
        (E * diagonal (fun i ↦ (μ i : ℂ)⁻¹))ᴴ =
      (η ^ (-(Fintype.card ι : ℤ) - 2) : ℝ) •
        (D * (1 - multiscaleLandauProjection S L k Ω U Q a) * Dᴴ) := by
  dsimp only
  have hμ (i : CornerIndex L k Ω S κ) :
      (η * layerScale L k Ω i.1.1) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero hη (layerScale_pos hL _).ne')
  have h := physical_read_one_sub_multiscaleLandauProjection (U := U) (Q := Q) (a := a)
    S ((torusDiffMatrix U).submatrix id Subtype.val)
    ((torusDiffMatrix U).submatrix id Subtype.val) hη 1 1 _ _ hμ hμ
  simpa only [sub_self, Int.reduceSub, zpow_one, sub_sub, Int.reduceAdd] using h

/-- Exact boundary reads of the differentiated scalar Landau projection on any support.
Only links whose target lies in the support and mean columns in the support are read.
No collar, complete-cell, coercivity or smallness premise is needed for this identity.
Constructing these common reads from every source family remains REG-X. -/
theorem covariant_one_sub_multiscaleLandauProjection_congr
    (S : Finset (ι → ZMod n))
    {U U' : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι, l.site + Pi.single l.dir 1 ∈ S →
      U l = U' l)
    (hQ : ∀ b y, y.1 ∈ S → Q b y = Q' b y) :
    let D := (torusDiffMatrix U).submatrix id
      (Subtype.val : {p : (ι → ZMod n) × κ // p.1 ∈ S} → (ι → ZMod n) × κ)
    let D' := (torusDiffMatrix U').submatrix id
      (Subtype.val : {p : (ι → ZMod n) × κ // p.1 ∈ S} → (ι → ZMod n) × κ)
    D * (1 - multiscaleLandauProjection S L k Ω U Q a) * Dᴴ =
      D' * (1 - multiscaleLandauProjection S L k Ω U' Q' a) * D'ᴴ := by
  have hD := (covariantDiffMatrix_submatrix_eq_iff (Pi.single · 1)
    (fun _ _ ↦ True) (S : Set (ι → ZMod n)) U U').2 (fun l _ hl ↦ hU l hl)
  have hB : multiscaleOperatorOn S L k Ω U Q a =
      multiscaleOperatorOn S L k Ω U' Q' a := by
    ext x y
    simp only [multiscaleOperatorOn, submatrix_apply, multiscaleOperator,
      multiscaleOperatorW, Matrix.add_apply]
    congr 1
    · simp only [Matrix.mul_apply, conjTranspose_apply]
      refine sum_congr rfl fun b _ ↦ ?_
      have hx := congrFun (congrFun hD b) x
      have hy := congrFun (congrFun hD b) y
      exact congrArg₂ (fun z w : ℂ ↦ star z * w) hx hy
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [mul_diagonal, mul_diagonal, conjTranspose_apply, conjTranspose_apply,
        hQ b x x.2, hQ b y y.2]
  have hR : multiscaleLandauProjection S L k Ω U Q a =
      multiscaleLandauProjection S L k Ω U' Q' a := by
    simp only [multiscaleLandauProjection, cornerGreenSq, hB, averageOn_congr hQ]
  dsimp only
  rw [hR, show (torusDiffMatrix U).submatrix id
      (Subtype.val : {p : (ι → ZMod n) × κ // p.1 ∈ S} → (ι → ZMod n) × κ) =
        (torusDiffMatrix U').submatrix id Subtype.val from hD]

/-- The actual differentiated contour-mean projection on the original domain `Ω 0`
reads only the links touching that domain, for every domain sequence and every
admissible contour family. All nonlinear mean-column reads follow from the source
geometry. Constructing a common analytic gauge for the comparison remains REG-X. -/
theorem covariant_one_sub_multiscaleLandauProjection_gaugeAverageKernel_congr
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {B : Type*} [CStarAlgebra B]
    {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B}
    (hU : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      l.site ∈ Ω 0 ∨ l.site + Pi.single l.dir 1 ∈ Ω 0 → U l = U' l) (a : ℝ) :
    let Q := cellKernelMatrix L K Ω
      (fun c x ↦ gaugeAverageKernel L N K F K Ω U c x ρ)
    let Q' := cellKernelMatrix L K Ω
      (fun c x ↦ gaugeAverageKernel L N K F K Ω U' c x ρ)
    let D := (torusDiffMatrix (ρ ∘ U)).submatrix id
      (Subtype.val : {p : (ι → ZMod (towerSize L N K)) × κ // p.1 ∈ Ω 0} →
        (ι → ZMod (towerSize L N K)) × κ)
    let D' := (torusDiffMatrix (ρ ∘ U')).submatrix id
      (Subtype.val : {p : (ι → ZMod (towerSize L N K)) × κ // p.1 ∈ Ω 0} →
        (ι → ZMod (towerSize L N K)) × κ)
    D * (1 - multiscaleLandauProjection (Ω 0) L K Ω (ρ ∘ U) Q a) * Dᴴ =
      D' * (1 - multiscaleLandauProjection (Ω 0) L K Ω (ρ ∘ U') Q' a) * D'ᴴ := by
  apply covariant_one_sub_multiscaleLandauProjection_congr (Ω 0)
    (fun l hl ↦ congrArg ρ (hU l (Or.inr hl)))
  apply cellKernelMatrix_gaugeAverageKernel_congr_of_cell
    hΩ.isMultiscaleGeometry le_rfl hF ρ (Ω 0 : Set _)
  intro l x hx hsame
  have hgeom := hΩ.isMultiscaleGeometry
  have hlayer : layer K Ω l.site = layer K Ω x := by
    rw [← layer_layerCorner hgeom.one_le hgeom.nested hgeom.block l.site, hsame,
      layer_layerCorner hgeom.one_le hgeom.nested hgeom.block]
  have hb : blockCorner L (layer K Ω x) x = blockCorner L (layer K Ω x) l.site := by
    simpa only [layerCorner, hlayer] using hsame.symm
  exact hU l (Or.inl (hΩ.mem_zero_of_blockCorner_eq (NeZero.pos L) hx hb))

/-- Extending the original field by `1` away from links touching `Ω 0` preserves
the actual differentiated contour-mean projection on `Ω 0`. Mean-column agreement
is derived for every domain sequence, depth and admissible contour family. -/
theorem covariant_one_sub_multiscaleLandauProjection_touchLinks_gaugeAverageKernel
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {B : Type*} [CStarAlgebra B]
    {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (ρ : unitary B → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (a : ℝ) :
    let P := fun W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B ↦
      let Q := cellKernelMatrix L K Ω
        (fun c x ↦ gaugeAverageKernel L N K F K Ω W c x ρ)
      let D := (torusDiffMatrix (ρ ∘ W)).submatrix id
        (Subtype.val : {p : (ι → ZMod (towerSize L N K)) × κ // p.1 ∈ Ω 0} →
          (ι → ZMod (towerSize L N K)) × κ)
      D * (1 - multiscaleLandauProjection (Ω 0) L K Ω (ρ ∘ W) Q a) * Dᴴ
    P (touchLinks (Ω 0) U) = P U := by
  exact covariant_one_sub_multiscaleLandauProjection_gaugeAverageKernel_congr
    hΩ hF ρ (fun _ hl ↦ touchLinks_of_mem hl) a

/-- A single logarithmic cutoff has simultaneous link and divergence bounds and
preserves the actual differentiated contour projection on `Ω 0`.
This reduces the analytic extension problem to a regular logarithm on the cutoff
support, equal to the source field on every touching link. REG-X still owes that
source chart, its read inclusion, and the same-tower contour-nearness bound. -/
theorem analytic_cutoff_extension_gaugeAverageKernel
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {B : Type*} [CStarAlgebra B]
    {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {C b g δ : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      C * ‖(u : B) - 1‖)
    (χ : (ι → ZMod (towerSize L N K)) → ℝ) (hχ : ∀ x, |χ x| ≤ 1)
    (hDχ : ∀ x μ, |χ (x - Pi.single μ 1) - χ x| ≤ δ)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint B)
    (hZ : ∀ l, χ l.site ≠ 0 → ‖Z l‖ ≤ b)
    (hDZ : ∀ x μ, χ (x - Pi.single μ 1) ≠ 0 → χ x ≠ 0 →
      ‖Z ⟨x - Pi.single μ 1, μ⟩ - Z ⟨x, μ⟩‖ ≤ g)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B)
    (hread : ∀ l, l.site ∈ Ω 0 ∨ l.site + Pi.single l.dir 1 ∈ Ω 0 →
      χ l.site = 1 ∧ selfAdjoint.expUnitary (Z l) = U l) (a : ℝ) :
    let V := fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      selfAdjoint.expUnitary (χ l.site • Z l)
    (∀ l, ‖(ρ (V l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ C * b) ∧
    (∀ x, ‖divergence (Pi.single · 1)
      (fun l ↦ (ρ (V l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) x‖ ≤
        Fintype.card ι * (C * (g + δ * b))) ∧
    let P := fun W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B ↦
      let Q := cellKernelMatrix L K Ω
        (fun c x ↦ gaugeAverageKernel L N K F K Ω W c x ρ)
      let D := (torusDiffMatrix (ρ ∘ W)).submatrix id
        (Subtype.val : {p : (ι → ZMod (towerSize L N K)) × κ // p.1 ∈ Ω 0} →
          (ι → ZMod (towerSize L N K)) × κ)
      D * (1 - multiscaleLandauProjection (Ω 0) L K Ω (ρ ∘ W) Q a) * Dᴴ
    P V = P U := by
  dsimp only
  refine ⟨fun l ↦ norm_expUnitary_cutoff_sub_one_le ρ hC hb (hχ _) hρ _ (hZ l),
    norm_divergence_expUnitary_cutoff_le (Pi.single · 1) ρ hC hb hg hρ χ hχ hDχ Z hZ hDZ,
    covariant_one_sub_multiscaleLandauProjection_gaugeAverageKernel_congr hΩ hF ρ
      (fun l hl ↦ ?_) a⟩
  rw [(hread l hl).1, one_smul, (hread l hl).2]

/-- A coarse colour fibre reads the actual covariant gradient of the zero-extended
Dirichlet column on every ambient bond. -/
theorem scalarGradientColumn_single_mulVec_eq_dirichletSolution
    (S : Finset (ι → ZMod n)) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c ∧ c ∈ S) (v : EuclideanSpace ℂ κ) :
    ((torusDiffMatrix U).submatrix id Subtype.val *
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ)) *ᵥ
        (fun j : CornerIndex L k Ω S κ ↦ if j.1.1 = c then v j.1.2 else 0) =
      torusDiffMatrix U *ᵥ dirichletSolution S L k Ω U Q a
        (Qᴴ *ᵥ fun b : (ι → ZMod n) × κ ↦ if b.1 = c then v b.2 else 0) := by
  rw [← Matrix.mulVec_mulVec
    (fun j : CornerIndex L k Ω S κ ↦ if j.1.1 = c then v j.1.2 else 0)
    ((torusDiffMatrix U).submatrix id Subtype.val)
    ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ)]
  rw [submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective,
    scalarColumn_single_mulVec_eq_dirichletSolution S hc]

/-- Colour-fibre gradient columns give a weighted row of normalized coarse blocks.
The output is one bond fibre, so its physical density retains the full cell-volume
factor. This conversion's analytic premise is supplied by the scalar bootstrap;
original-boundary common-gauge instances remain REG-X. -/
theorem blockSchurNorm_gradient_fiber_le_of_weight
    (hgeom : IsMultiscaleGeometry L k Ω) (S : Finset (ι → ZMod n))
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {ν τ B : ℝ} (hν : 0 < ν) (hB : 0 ≤ B)
    (hrate : 2 * ν + (Fintype.card ι + 4 : ℝ) * (Real.log L / (ϱ - 1)) ≤ τ)
    (hcount : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    (T : Matrix (((ι → ZMod n) × ι) × κ) (CornerIndex L k Ω S κ) ℂ)
    (hT : ∀ c, layerCorner L k Ω c = c ∧ c ∈ S → ∀ v : EuclideanSpace ℂ κ,
      ‖fun b : (ι → ZMod n) × ι ↦ (Real.exp (τ * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
            (layerCorner L k Ω b.1) c) / layerScale L k Ω b.1) •
        euclideanField (T *ᵥ fun j : CornerIndex L k Ω S κ ↦
          if j.1.1 = c then v j.1.2 else 0) b‖ ≤ B * ‖v‖)
    (b : (ι → ZMod n) × ι) :
    let p := fun _ : κ ↦ layerCorner L k Ω b.1
    let q := fun j : CornerIndex L k Ω S κ ↦ j.1.1
    let D := diagonal (fun j : CornerIndex L k Ω S κ ↦
      (Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
    (blockSchurNorm (expWeight ν (layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω)) p q
        (T.submatrix (fun i ↦ (b, i)) id * D) : ℝ) ≤
      ((B / (layerScale L k Ω b.1 *
        Real.sqrt (layerScale L k Ω b.1 ^ Fintype.card ι))) *
          (L : ℝ) ^ (Fintype.card ι + 4)) * layerSumConst (Fintype.card ι) L ν := by
  dsimp only
  let x := layerCorner L k Ω b.1
  let P := T.submatrix (fun i ↦ (b, i)) id
  let D := diagonal (fun j : CornerIndex L k Ω S κ ↦
    (Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
  have hx : layerCorner L k Ω x = x :=
    layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block _
  have hs : 0 < layerScale L k Ω b.1 := layerScale_pos hgeom.one_le _
  have hm : 0 < Real.sqrt (layerScale L k Ω b.1 ^ Fintype.card ι) := by positivity
  refine blockSchurNorm_le_of_sqrt_layerScale_ratio hgeom hϱ hsep hν
    (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hrate) hcount
    (by positivity) (fun _ ↦ hx) (fun j ↦ j.2.1) fun y c hy hc ↦ ?_
  by_cases hyx : y = x
  · subst y
    by_cases hcS : c ∈ S
    · have ht (v : EuclideanSpace ℂ κ) :
          ‖WithLp.toLp 2 (P *ᵥ fun j : CornerIndex L k Ω S κ ↦
            if j.1.1 = c then v j.1.2 else 0)‖ ≤
          (B * layerScale L k Ω b.1 * Real.exp (-(τ * layerDist
            (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c))) * ‖v‖ := by
        let t := τ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c
        have hh := (norm_le_pi_norm _ b).trans (hT c ⟨hc, hcS⟩ v)
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hs.le)] at hh
        change Real.exp t / layerScale L k Ω b.1 *
          ‖WithLp.toLp 2 (P *ᵥ fun j : CornerIndex L k Ω S κ ↦
            if j.1.1 = c then v j.1.2 else 0)‖ ≤ B * ‖v‖ at hh
        rw [div_mul_eq_mul_div, div_le_iff₀ hs] at hh
        have he : Real.exp t * Real.exp (-t) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        apply (mul_le_mul_iff_right₀ (Real.exp_pos t)).1
        calc
          _ ≤ B * ‖v‖ * layerScale L k Ω b.1 := by
            simpa only [mul_comm] using hh
          _ = B * layerScale L k Ω b.1 * ‖v‖ *
              (Real.exp t * Real.exp (-t)) := by rw [he]; ring
          _ = _ := by ring
      have hp := l2_blockNorm_const_row_le_of_norm_single_le Subtype.val_injective
        P x c (by positivity) ht
      have hd := l2_blockNorm_mul_diagonal_le P
        (inv_nonneg.2 (Real.sqrt_nonneg (layerScale L k Ω c ^ (Fintype.card ι + 4))))
        (p := fun _ : κ ↦ x) (q := fun j : CornerIndex L k Ω S κ ↦ j.1.1)
        (s := fun j : CornerIndex L k Ω S κ ↦
          (Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
        (y := x) (y' := c) (fun j hj ↦ by
          rw [hj, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)])
      refine hd.trans ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_)
      dsimp only [x]
      simp only [layerScale_layerCorner hgeom, sqrt_layerScale_pow_add_four]
      field_simp
    · have hz : blockNorm (fun _ : κ ↦ x)
          (fun j : CornerIndex L k Ω S κ ↦ j.1.1) (P * D) x c = 0 := by
        apply l2_blockNorm_eq_zero_of_apply_eq_zero
        intro i j _ hj
        exact (hcS (hj ▸ j.2.2)).elim
      exact hz.le.trans (by positivity)
  · have hz : blockNorm (fun _ : κ ↦ x)
        (fun j : CornerIndex L k Ω S κ ↦ j.1.1) (P * D) y c = 0 := by
      apply l2_blockNorm_eq_zero_of_apply_eq_zero
      intro i j hi _
      exact (hyx hi.symm).elim
    exact hz.le.trans (by positivity)

variable {U₀ : LatticeLink (ι → ZMod n) ι →
    unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q₀ : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a₀ : ℝ}

/-- Reduction of the pointwise REG-X comparison to the actual gradient columns and
normalized scalar Gram. The output is each colour block of the actual differentiated
Landau complement, with every ambient link retained. These are analytic premises,
not a construction of the original-boundary common gauge owed in REG-X.
The coefficient is a weaker constant, NOT rs60 (4.10). -/
theorem norm_covariant_projection_sub_le_of_weighted_columns
    (hgeom : IsMultiscaleGeometry L k Ω) (S : Finset (ι → ZMod n))
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {ν τ B C ε : ℝ} (hν : 0 < ν) (hB : 0 ≤ B) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hrate : 2 * ν + (Fintype.card ι + 4 : ℝ) * (Real.log L / (ϱ - 1)) ≤ τ)
    (hcount : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) :
    let X := (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ
    let X₀ := (multiscaleOperatorOn S L k Ω U₀ Q₀ a₀)⁻¹ * (averageOn S L k Ω Q₀)ᴴ
    let D := diagonal (fun j : CornerIndex L k Ω S κ ↦
      (Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
    let A := X * D
    let A₀ := X₀ * D
    let DU := (torusDiffMatrix U).submatrix id
      (Subtype.val : {b : (ι → ZMod n) × κ // b.1 ∈ S} → (ι → ZMod n) × κ)
    let D₀ := (torusDiffMatrix U₀).submatrix id
      (Subtype.val : {b : (ι → ZMod n) × κ // b.1 ∈ S} → (ι → ZMod n) × κ)
    let T := DU * X
    let T₀ := D₀ * X₀
    let dist := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
    let w := expWeight ν dist
    let q := fun j : CornerIndex L k Ω S κ ↦ j.1.1
    let W := fun c (b : (ι → ZMod n) × ι) ↦
      Real.exp (τ * dist (layerCorner L k Ω b.1) c) / layerScale L k Ω b.1
    (∀ c, layerCorner L k Ω c = c ∧ c ∈ S → ∀ v : EuclideanSpace ℂ κ,
      ‖fun b : (ι → ZMod n) × ι ↦ W c b • euclideanField
        (T *ᵥ fun j : CornerIndex L k Ω S κ ↦
          if j.1.1 = c then v j.1.2 else 0) b‖ ≤ B * ‖v‖) →
    (∀ c, layerCorner L k Ω c = c ∧ c ∈ S → ∀ v : EuclideanSpace ℂ κ,
      ‖fun b : (ι → ZMod n) × ι ↦ W c b • euclideanField
        (T₀ *ᵥ fun j : CornerIndex L k Ω S κ ↦
          if j.1.1 = c then v j.1.2 else 0) b‖ ≤ B * ‖v‖) →
    (∀ c, layerCorner L k Ω c = c ∧ c ∈ S → ∀ v : EuclideanSpace ℂ κ,
      ‖fun b : (ι → ZMod n) × ι ↦ W c b • euclideanField
        ((T - T₀) *ᵥ fun j : CornerIndex L k Ω S κ ↦
          if j.1.1 = c then v j.1.2 else 0) b‖ ≤ (B * ε) * ‖v‖) →
    (blockSchurNorm w q q (Aᴴ * A)⁻¹ : ℝ) ≤ C →
    (blockSchurNorm w q q (A₀ᴴ * A₀)⁻¹ : ℝ) ≤ C →
    (blockSchurNorm w q q ((Aᴴ * A)⁻¹ - (A₀ᴴ * A₀)⁻¹) : ℝ) ≤ C * ε →
    ∀ b b' : (ι → ZMod n) × ι,
      ‖(DU * (1 - multiscaleLandauProjection S L k Ω U Q a) * DUᴴ -
        D₀ * (1 - multiscaleLandauProjection S L k Ω U₀ Q₀ a₀) * D₀ᴴ).submatrix
          (fun i ↦ (b, i)) (fun j ↦ (b', j))‖ ≤
        (3 * B ^ 2 * C * ((L : ℝ) ^ (Fintype.card ι + 4) *
          layerSumConst (Fintype.card ι) L ν) ^ 2 * ε) /
          (layerScale L k Ω b.1 * Real.sqrt (layerScale L k Ω b.1 ^ Fintype.card ι) *
            layerScale L k Ω b'.1 * Real.sqrt (layerScale L k Ω b'.1 ^ Fintype.card ι)) *
              Real.exp (-(ν * dist (layerCorner L k Ω b.1) (layerCorner L k Ω b'.1))) := by
  intro X X₀ D A A₀ DU D₀ T T₀ dist w q W hT hT₀ hTd hJ hJ₀ hJd b b'
  let p := fun _ : κ ↦ layerCorner L k Ω b.1
  let p' := fun _ : κ ↦ layerCorner L k Ω b'.1
  let F := fun (V : Matrix (((ι → ZMod n) × ι) × κ) (CornerIndex L k Ω S κ) ℂ)
    (z : (ι → ZMod n) × ι) ↦ V.submatrix (fun i ↦ (z, i)) id * D
  let s := fun z : (ι → ZMod n) × ι ↦ layerScale L k Ω z.1 *
    Real.sqrt (layerScale L k Ω z.1 ^ Fintype.card ι)
  let Kc := (L : ℝ) ^ (Fintype.card ι + 4) * layerSumConst (Fintype.card ι) L ν
  have hs (z) : 0 < s z := by
    dsimp only [s]
    exact mul_pos (layerScale_pos hgeom.one_le _) (Real.sqrt_pos.2
      (pow_pos (layerScale_pos hgeom.one_le _) _))
  have hKc : 0 ≤ Kc := mul_nonneg (pow_nonneg (Nat.cast_nonneg L) _)
    (layerSumConst_nonneg _ _ _)
  have hr (V) {B' : ℝ} (hB' : 0 ≤ B')
      (hV : ∀ c, layerCorner L k Ω c = c ∧ c ∈ S → ∀ v : EuclideanSpace ℂ κ,
        ‖fun z : (ι → ZMod n) × ι ↦ W c z • euclideanField
          (V *ᵥ fun j : CornerIndex L k Ω S κ ↦
            if j.1.1 = c then v j.1.2 else 0) z‖ ≤ B' * ‖v‖) (z) :
      (blockSchurNorm w (fun _ : κ ↦ layerCorner L k Ω z.1) q (F V z) : ℝ) ≤
        B' * Kc / s z :=
    (blockSchurNorm_gradient_fiber_le_of_weight hgeom S hϱ hsep hν hB' hrate hcount
      V hV z).trans_eq (by dsimp only [Kc, s]; ring)
  have hFb := hr T hB hT b
  have hFb' := hr T hB hT b'
  have hF₀b := hr T₀ hB hT₀ b
  have hF₀b' := hr T₀ hB hT₀ b'
  have hFdb := hr (T - T₀) (mul_nonneg hB hε) hTd b
  have hFdb' := hr (T - T₀) (mul_nonneg hB hε) hTd b'
  have hFsub (z) : F (T - T₀) z = F T z - F T₀ z := by
    change (T.submatrix (fun i ↦ (z, i)) id -
      T₀.submatrix (fun i ↦ (z, i)) id) * D = _
    rw [Matrix.sub_mul]
  rw [hFsub] at hFdb hFdb'
  have htri : ∀ x y z, w x z ≤ w x y * w y z :=
    expWeight_le_mul hν.le (layerDist_triangle torus_connected (Nat.cast_nonneg L))
  have hsym : (fun x y ↦ w y x) = w := by
    funext x y
    apply NNReal.eq
    change Real.exp (ν * dist y x) = Real.exp (ν * dist x y)
    dsimp only [dist]
    rw [layerDist_comm (Nat.cast_nonneg L) y x]
  have hp := l2_blockSchurNorm_mul_mul_conjTranspose_sub_le htri htri p q p'
    (F T b) (F T₀ b) (Aᴴ * A)⁻¹ (A₀ᴴ * A₀)⁻¹ (F T b') (F T₀ b')
  rw [hsym] at hp
  have hbound : (blockSchurNorm w p p'
      (F T b * (Aᴴ * A)⁻¹ * (F T b')ᴴ -
        F T₀ b * (A₀ᴴ * A₀)⁻¹ * (F T₀ b')ᴴ) : ℝ) ≤
      3 * B ^ 2 * C * Kc ^ 2 * ε / (s b * s b') := by
    have hp' := NNReal.coe_le_coe.2 hp
    simp only [NNReal.coe_add, NNReal.coe_mul] at hp'
    refine hp'.trans ?_
    calc
      _ ≤ ((B * ε) * Kc / s b) * C * (B * Kc / s b') +
          (B * Kc / s b) * (C * ε) * (B * Kc / s b') +
          (B * Kc / s b) * C * ((B * ε) * Kc / s b') := by
        have hsb := (hs b).le
        have hsb' := (hs b').le
        gcongr
      _ = _ := by ring
  have heq (V : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a' : ℝ) :
      let Y := (multiscaleOperatorOn S L k Ω V Q' a')⁻¹ * (averageOn S L k Ω Q')ᴴ
      let E := (torusDiffMatrix V).submatrix id
        (Subtype.val : {b : (ι → ZMod n) × κ // b.1 ∈ S} → (ι → ZMod n) × κ)
      let AY := Y * D
      (E * (1 - multiscaleLandauProjection S L k Ω V Q' a') * Eᴴ).submatrix
        (fun i ↦ (b, i)) (fun j ↦ (b', j)) =
        F (E * Y) b * (AYᴴ * AY)⁻¹ * (F (E * Y) b')ᴴ := by
    intro Y E AY
    rw [one_sub_multiscaleLandauProjection_eq_normalised_scalarColumn hgeom.one_le]
    change (E * (AY * (AYᴴ * AY)⁻¹ * AYᴴ) * Eᴴ).submatrix _ _ = _
    have ha : E * (AY * (AYᴴ * AY)⁻¹ * AYᴴ) * Eᴴ =
        (E * AY) * (AYᴴ * AY)⁻¹ * (E * AY)ᴴ := by
      simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [ha, submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ _ _ id id Function.bijective_id]
    simp only [submatrix_id_id]
    have hf (z : (ι → ZMod n) × ι) :
        (E * AY).submatrix (fun i ↦ (z, i)) id = F (E * Y) z := by
      dsimp only [AY, F]
      rw [← Matrix.mul_assoc, submatrix_mul _ _ _ id id Function.bijective_id]
      simp only [submatrix_id_id]
    rw [hf]
    congr 1
    rw [← conjTranspose_submatrix, hf]
  have hpoint := (l2_norm_le_blockSchurNorm_const w
    (F T b * (Aᴴ * A)⁻¹ * (F T b')ᴴ -
      F T₀ b * (A₀ᴴ * A₀)⁻¹ * (F T₀ b')ᴴ)
      (layerCorner L k Ω b.1) (layerCorner L k Ω b'.1)).trans hbound
  rw [coe_expWeight] at hpoint
  change ‖(DU * (1 - multiscaleLandauProjection S L k Ω U Q a) * DUᴴ).submatrix
      (fun i ↦ (b, i)) (fun j ↦ (b', j)) -
    (D₀ * (1 - multiscaleLandauProjection S L k Ω U₀ Q₀ a₀) * D₀ᴴ).submatrix
      (fun i ↦ (b, i)) (fun j ↦ (b', j))‖ ≤ _
  rw [heq U Q a, heq U₀ Q₀ a₀]
  apply (mul_le_mul_iff_left₀ (Real.exp_pos
    (ν * dist (layerCorner L k Ω b.1) (layerCorner L k Ω b'.1)))).1
  rw [mul_comm (Real.exp (ν * dist (layerCorner L k Ω b.1)
    (layerCorner L k Ω b'.1)))] at hpoint
  refine hpoint.trans_eq ?_
  have hd : layerScale L k Ω b.1 *
      Real.sqrt (layerScale L k Ω b.1 ^ Fintype.card ι) * layerScale L k Ω b'.1 *
        Real.sqrt (layerScale L k Ω b'.1 ^ Fintype.card ι) = s b * s b' := by
    dsimp only [s]
    ring
  rw [hd]
  have hf (r t : ℝ) : r = r * Real.exp (-t) * Real.exp t := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  exact hf _ _

/-- Summing reciprocal complete-cell volumes counts each native corner once. -/
theorem sum_div_layerScale_pow_eq_sum_corners
    (hgeom : IsMultiscaleGeometry L k Ω) (f : (ι → ZMod n) → ℝ) :
    ∑ y, f (layerCorner L k Ω y) / layerScale L k Ω y ^ Fintype.card ι =
      ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c), f c := by
  classical
  have heq : ∑ c ∈ univ.filter (fun c ↦ layerCorner L k Ω c = c),
      ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = c),
        f (layerCorner L k Ω y) / layerScale L k Ω y ^ Fintype.card ι =
      ∑ y, f (layerCorner L k Ω y) / layerScale L k Ω y ^ Fintype.card ι := by
    exact sum_fiberwise_of_maps_to (s := univ)
      (t := univ.filter fun c ↦ layerCorner L k Ω c = c)
      (g := layerCorner L k Ω) (fun (y : ι → ZMod n) _ ↦ mem_filter.2
      ⟨mem_univ _, layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block y⟩) _
  rw [← heq]
  refine sum_congr rfl fun c hc ↦ ?_
  have hcc := (mem_filter.1 hc).2
  have hcell : ∀ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = c),
      f (layerCorner L k Ω y) / layerScale L k Ω y ^ Fintype.card ι =
        f c / layerScale L k Ω c ^ Fintype.card ι := by
    intro y hy
    have hyc := (mem_filter.1 hy).2
    have hs : layerScale L k Ω y = layerScale L k Ω c := by
      rw [← hyc, layerScale_layerCorner hgeom y]
    rw [hyc, hs]
  rw [sum_congr rfl hcell, sum_const, nsmul_eq_mul,
    card_filter_layerCorner_eq hgeom.one_le hgeom.pow_dvd hgeom.nested hgeom.block hcc]
  have hs := pow_ne_zero (Fintype.card ι) (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le c).ne'
  field_simp [hs]


omit [NeZero n] in
/-- The row and column physical scale ratios have the same conservative envelope.
Their different square-root volume factors are retained before absorption. -/
theorem layerScale_physical_row_col_ratio_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) (x y : ι → ZMod n) :
    let sx := layerScale L k Ω x
    let sy := layerScale L k Ω y
    let mx := Real.sqrt (sx ^ Fintype.card ι)
    let my := Real.sqrt (sy ^ Fintype.card ι)
    let E := (L : ℝ) ^ (Fintype.card ι + 2) * Real.exp
      ((Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x y)
    sx ^ 2 * my / (mx * sy ^ 2) ≤ E ∧
      sx ^ 2 * mx / (sy ^ 2 * my) ≤ E := by
  dsimp only
  let t := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x y
  let θ := Real.log L / (ϱ - 1)
  have hx := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hy := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y
  have hmx : 0 < Real.sqrt (layerScale L k Ω x ^ Fintype.card ι) := by positivity
  have hmy : 0 < Real.sqrt (layerScale L k Ω y ^ Fintype.card ι) := by positivity
  have hs : layerScale L k Ω x / layerScale L k Ω y ≤ L * Real.exp (θ * t) := by
    rw [div_le_iff₀ hy]
    have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep y x
    rw [layerDist_comm (Nat.cast_nonneg L) y x] at h
    exact h.trans_eq (by dsimp [θ, t]; ring_nf)
  have hm (z z' : ι → ZMod n) :
      Real.sqrt (layerScale L k Ω z ^ Fintype.card ι) /
        Real.sqrt (layerScale L k Ω z' ^ Fintype.card ι) ≤
          (L : ℝ) ^ Fintype.card ι * Real.exp
            (Fintype.card ι * θ * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
              (L : ℝ) k Ω z z') := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 (pow_pos
      (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z') _))]
    have h := sqrt_layerScale_pow_le hgeom hϱ hsep (Fintype.card ι) z' z
    rw [layerDist_comm (Nat.cast_nonneg L) z' z] at h
    exact h.trans_eq (by dsimp [θ]; ring_nf)
  have heq : ((L : ℝ) * Real.exp (θ * t)) ^ 2 *
      ((L : ℝ) ^ Fintype.card ι * Real.exp (Fintype.card ι * θ * t)) =
      (L : ℝ) ^ (Fintype.card ι + 2) *
        Real.exp ((Fintype.card ι + 2) * θ * t) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    calc
      _ = ((L : ℝ) ^ Fintype.card ι * (L : ℝ) ^ 2) *
          (Real.exp (Fintype.card ι * θ * t) * Real.exp (2 * (θ * t))) := by ring_nf
      _ = _ := by
        rw [← Real.exp_add, pow_add]
        congr 1
        congr 1
        ring_nf
  have hbound {m : ℝ} (hm₀ : 0 ≤ m)
      (hm₁ : m ≤ (L : ℝ) ^ Fintype.card ι * Real.exp (Fintype.card ι * θ * t)) :
      (layerScale L k Ω x / layerScale L k Ω y) ^ 2 * m ≤
        (L : ℝ) ^ (Fintype.card ι + 2) *
          Real.exp ((Fintype.card ι + 2) * θ * t) :=
    (mul_le_mul (pow_le_pow_left₀ (by positivity) hs 2) hm₁ hm₀ (by positivity)).trans_eq heq
  have hf (a b u v : ℝ) :
      a ^ 2 * v / (u * b ^ 2) = (a / b) ^ 2 * (v / u) ∧
      a ^ 2 * u / (b ^ 2 * v) = (a / b) ^ 2 * (u / v) := by
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    constructor <;> ring_nf
  constructor
  · rw [(hf _ _ _ _).1]
    exact hbound (div_nonneg hmy.le hmx.le) (by
      simpa only [layerDist_comm (Nat.cast_nonneg L) y x] using hm y x)
  · rw [(hf _ _ _ _).2]
    exact hbound (div_nonneg hmx.le hmy.le) (hm x y)


/-- Fine-density absolute row and column counting. The two physical scale ratios
are absorbed separately. This is a reduction to the displayed pointwise premise,
with a weaker constant, NOT rs60 (4.11). The source instance remains REG-X. -/
theorem sum_layerScale_physical_row_col_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {C τ w ν : ℝ} (hC : 0 ≤ C) (hν : 0 < ν)
    (hrate : w + ν + (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) ≤ τ)
    (hcount : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    (M : Matrix (ι → ZMod n) (ι → ZMod n) ℝ)
    (hM : ∀ x y, M x y ≤ C /
      (layerScale L k Ω x * Real.sqrt (layerScale L k Ω x ^ Fintype.card ι) *
        layerScale L k Ω y * Real.sqrt (layerScale L k Ω y ^ Fintype.card ι)) *
        Real.exp (-(τ * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
            (layerCorner L k Ω x) (layerCorner L k Ω y)))) :
    let D := fun x y ↦ layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
        (layerCorner L k Ω x) (layerCorner L k Ω y)
    (∀ x, ∑ y, Real.exp (w * D x y) *
        (layerScale L k Ω x ^ 3 / layerScale L k Ω y) * M x y ≤
      (C * (L : ℝ) ^ (Fintype.card ι + 2)) * layerSumConst (Fintype.card ι) L ν) ∧
    (∀ y, ∑ x, Real.exp (w * D x y) *
        (layerScale L k Ω x ^ 3 / layerScale L k Ω y) * M x y ≤
      (C * (L : ℝ) ^ (Fintype.card ι + 2)) * layerSumConst (Fintype.card ι) L ν) := by
  intro D
  let s := layerScale L k Ω
  let m := fun x ↦ Real.sqrt (s x ^ Fintype.card ι)
  let θ := Real.log L / (ϱ - 1)
  have hs (x) : 0 < s x := layerScale_pos hgeom.one_le x
  have hm (x) : 0 < m x := Real.sqrt_pos.2 (pow_pos (hs x) _)
  have hformula (c a b u v : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
      (hu : u ≠ 0) (hv : v ≠ 0) :
      a ^ 3 / b * (c / (a * u * b * v)) =
        c * (a ^ 2 * v / (u * b ^ 2)) / v ^ 2 ∧
      a ^ 3 / b * (c / (a * u * b * v)) =
        c * (a ^ 2 * u / (b ^ 2 * v)) / u ^ 2 := by
    constructor <;> field_simp
  have hpoint (x y) : Real.exp (w * D x y) * (s x ^ 3 / s y) * M x y ≤
        C * (L : ℝ) ^ (Fintype.card ι + 2) * Real.exp (-(ν * D x y)) /
          s y ^ Fintype.card ι ∧
      Real.exp (w * D x y) * (s x ^ 3 / s y) * M x y ≤
        C * (L : ℝ) ^ (Fintype.card ι + 2) * Real.exp (-(ν * D x y)) /
          s x ^ Fintype.card ι := by
    have hb := mul_le_mul_of_nonneg_left (hM x y)
      (mul_nonneg (Real.exp_pos (w * D x y)).le
        (div_nonneg (pow_nonneg (hs x).le 3) (hs y).le))
    have hr := layerScale_physical_row_col_ratio_le hgeom hϱ hsep
      (layerCorner L k Ω x) (layerCorner L k Ω y)
    simp only [layerScale_layerCorner hgeom] at hr
    have ht : Real.exp (((Fintype.card ι + 2) * θ + w - τ) * D x y) ≤
        Real.exp (-(ν * D x y)) := by
      apply Real.exp_le_exp.2
      have hd : 0 ≤ D x y := layerDist_nonneg (Nat.cast_nonneg L)
        (layerCorner L k Ω x) (layerCorner L k Ω y)
      dsimp only [θ] at *
      nlinarith only [hrate, hd]
    have hh (r z : ℝ) (hz : 0 < z)
        (hr : r ≤ (L : ℝ) ^ (Fintype.card ι + 2) *
          Real.exp ((Fintype.card ι + 2) * θ * D x y)) :
        Real.exp (w * D x y) * (C * r / z * Real.exp (-(τ * D x y))) ≤
          C * (L : ℝ) ^ (Fintype.card ι + 2) * Real.exp (-(ν * D x y)) / z := by
      calc
        _ ≤ Real.exp (w * D x y) *
            (C * ((L : ℝ) ^ (Fintype.card ι + 2) *
              Real.exp ((Fintype.card ι + 2) * θ * D x y)) / z *
              Real.exp (-(τ * D x y))) := by gcongr
        _ = C * (L : ℝ) ^ (Fintype.card ι + 2) *
            Real.exp (((Fintype.card ι + 2) * θ + w - τ) * D x y) / z := by
          calc
            _ = C * (L : ℝ) ^ (Fintype.card ι + 2) / z *
                (Real.exp (w * D x y) *
                  Real.exp ((Fintype.card ι + 2) * θ * D x y) *
                    Real.exp (-(τ * D x y))) := by ring_nf
            _ = _ := by
              rw [← Real.exp_add, ← Real.exp_add]
              have he : w * D x y + (Fintype.card ι + 2) * θ * D x y +
                  -(τ * D x y) = ((Fintype.card ι + 2) * θ + w - τ) * D x y := by
                ring_nf
              rw [he]
              ring_nf
        _ ≤ _ := by gcongr
    change Real.exp (w * D x y) * (s x ^ 3 / s y) * M x y ≤
      Real.exp (w * D x y) * (s x ^ 3 / s y) *
        (C / (s x * m x * s y * m y) * Real.exp (-(τ * D x y))) at hb
    have he : Real.exp (w * D x y) * (s x ^ 3 / s y) *
        (C / (s x * m x * s y * m y) * Real.exp (-(τ * D x y))) =
      Real.exp (w * D x y) *
        ((s x ^ 3 / s y * (C / (s x * m x * s y * m y))) *
          Real.exp (-(τ * D x y))) := by ring_nf
    constructor
    · refine hb.trans ?_
      rw [he, (hformula C (s x) (s y) (m x) (m y) (hs x).ne' (hs y).ne'
        (hm x).ne' (hm y).ne').1]
      rw [show m y ^ 2 = s y ^ Fintype.card ι from
        Real.sq_sqrt (pow_nonneg (hs y).le _)]
      exact hh _ _ (pow_pos (hs y) _) hr.1
    · refine hb.trans ?_
      rw [he, (hformula C (s x) (s y) (m x) (m y) (hs x).ne' (hs y).ne'
        (hm x).ne' (hm y).ne').2]
      rw [show m x ^ 2 = s x ^ Fintype.card ι from
        Real.sq_sqrt (pow_nonneg (hs x).le _)]
      exact hh _ _ (pow_pos (hs x) _) hr.2
  have hsum (x) : ∑ y, Real.exp (-(ν * D x y)) / s y ^ Fintype.card ι ≤
      layerSumConst (Fintype.card ι) L ν := by
    change ∑ y, Real.exp (-(ν * layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (layerCorner L k Ω x) (layerCorner L k Ω y))) /
            layerScale L k Ω y ^ Fintype.card ι ≤ _
    rw [sum_div_layerScale_pow_eq_sum_corners hgeom (fun c ↦ Real.exp (-(ν *
      layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)))]
    exact sum_exp_neg_layerDist_corner_le hgeom hϱ hsep hν le_rfl hcount _
  constructor
  · intro x
    refine (sum_le_sum fun y _ ↦ (hpoint x y).1).trans ?_
    simp_rw [mul_div_assoc]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum x) (by positivity)
  · intro y
    refine (sum_le_sum fun x _ ↦ (hpoint x y).2).trans ?_
    simp_rw [mul_div_assoc]
    rw [← mul_sum]
    have he (x) : D x y = D y x := layerDist_comm (Nat.cast_nonneg L) _ _
    simp_rw [he]
    exact mul_le_mul_of_nonneg_left (hsum y) (by positivity)


/-- Both physical absolute sums of a gradient density on the native bond set.
The mesh cancels separately in the forward row and the paired column. Summing
fine sites uses the two distinct cell-volume ratios; summing directions costs
exactly `card ι`, independently of the coefficient algebra or colour dimension.
This is a reduction with a weaker constant, NOT rs60 (4.11). -/
theorem sum_norm_physical_gradient_kernel_le
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {C τ w ν : ℝ} (hC : 0 ≤ C) (hν : 0 < ν)
    (hrate : w + ν + (Fintype.card ι + 2) * (Real.log L / (ϱ - 1)) ≤ τ)
    (hcount : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    (M : Matrix ((ι → ZMod n) × ι) ((ι → ZMod n) × ι) R)
    (hM : ∀ b b', ‖M b b'‖ ≤ C /
      (layerScale L k Ω b.1 * Real.sqrt (layerScale L k Ω b.1 ^ Fintype.card ι) *
        layerScale L k Ω b'.1 * Real.sqrt (layerScale L k Ω b'.1 ^ Fintype.card ι)) *
        Real.exp (-(τ * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
            (layerCorner L k Ω b.1) (layerCorner L k Ω b'.1))))
    {η : ℝ} (hη : η ≠ 0) :
    let s := fun b : (ι → ZMod n) × ι ↦ layerScale L k Ω b.1
    let D := fun b b' : (ι → ZMod n) × ι ↦ layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (layerCorner L k Ω b.1) (layerCorner L k Ω b'.1)
    let P := (η ^ (-(Fintype.card ι : ℤ) - 2) : ℝ) • M
    (∀ b, ∑ b', Real.exp (w * D b b') *
      ‖forwardKernel (fun _ ↦ η ^ Fintype.card ι) (fun b ↦ (η * s b) ^ 3)
        (fun b' ↦ η * s b') P b b'‖ ≤
      Fintype.card ι * ((C * (L : ℝ) ^ (Fintype.card ι + 2)) *
        layerSumConst (Fintype.card ι) L ν)) ∧
    (∀ b', ∑ b, Real.exp (w * D b b') *
      ‖pairedKernel (fun _ ↦ η ^ Fintype.card ι) (fun b ↦ ((η * s b) ^ 3)⁻¹)
        (fun b' ↦ (η * s b')⁻¹) P b b'‖ ≤
      Fintype.card ι * ((C * (L : ℝ) ^ (Fintype.card ι + 2)) *
        layerSumConst (Fintype.card ι) L ν)) := by
  intro s D P
  have hmesh := forwardKernel_pairedKernel_physical_gradient s s hη (Fintype.card ι) M
  change (∀ b, ∑ b', Real.exp (w * D b b') *
      ‖forwardKernel _ _ _ ((η ^ (-(Fintype.card ι : ℤ) - 2) : ℝ) • M) b b'‖ ≤ _) ∧
    (∀ b', ∑ b, Real.exp (w * D b b') *
      ‖pairedKernel _ _ _ ((η ^ (-(Fintype.card ι : ℤ) - 2) : ℝ) • M) b b'‖ ≤ _)
  rw [hmesh.1, hmesh.2]
  have hs (b : (ι → ZMod n) × ι) : 0 < s b := layerScale_pos hgeom.one_le _
  have hf (b b') : ‖forwardKernel 1 (fun b ↦ s b ^ 3) s M b b'‖ =
      (s b ^ 3 / s b') * ‖M b b'‖ := by
    simp only [forwardKernel, of_apply, Pi.one_apply, mul_one, norm_smul,
      Real.norm_of_nonneg (div_nonneg (pow_nonneg (hs b).le _) (hs b').le)]
  have hp (b b') : ‖pairedKernel 1 (fun b ↦ (s b ^ 3)⁻¹)
      (fun b' ↦ (s b')⁻¹) M b b'‖ = (s b ^ 3 / s b') * ‖M b b'‖ := by
    simp only [pairedKernel, of_apply, Pi.one_apply, one_div, inv_inv, ← div_eq_mul_inv,
      norm_smul, Real.norm_of_nonneg (div_nonneg (pow_nonneg (hs b).le _) (hs b').le)]
  have hsum (μ μ' : ι) := sum_layerScale_physical_row_col_le
    hgeom hϱ hsep hC hν hrate hcount
    (fun x y ↦ ‖M (x, μ) (y, μ')‖) (fun x y ↦ hM (x, μ) (y, μ'))
  constructor
  · intro b
    simp_rw [hf, ← mul_assoc]
    rw [Fintype.sum_prod_type, sum_comm]
    calc
      _ ≤ ∑ μ', ((C * (L : ℝ) ^ (Fintype.card ι + 2)) *
          layerSumConst (Fintype.card ι) L ν) :=
        sum_le_sum fun μ' _ ↦ (hsum b.2 μ').1 b.1
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  · intro b'
    simp_rw [hp, ← mul_assoc]
    rw [Fintype.sum_prod_type, sum_comm]
    calc
      _ ≤ ∑ μ, ((C * (L : ℝ) ^ (Fintype.card ι + 2)) *
          layerSumConst (Fintype.card ι) L ν) :=
        sum_le_sum fun μ _ ↦ (hsum μ b'.2).2 b'.1
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring


end LatticeGauge.Multiscale

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}

/-- Uniform pointwise comparison at the actual contour mean, covariant gradient and
Landau complement. The scalar-column bootstrap and inverse-Gram estimates discharge
all six analytic premises of `norm_covariant_projection_sub_le_of_weighted_columns`.
The link, divergence and mean common-gauge bounds remain explicit; constructing them
on the original source domains is owed in REG-X. Constants precede volume, depth,
domains and support. This is a weaker constant, NOT rs60 (4.10). -/
theorem exists_norm_covariant_projection_sub_le
    {B : Type*} [CStarAlgebra B]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) (hL : 2 ≤ L) :
    letI : NeZero L := ⟨by omega⟩
    ∃ C ν ϱ δ₀ ε₀ : ℝ, 0 ≤ C ∧ 0 < ν ∧ 1 < ϱ ∧ 0 < δ₀ ∧ 0 < ε₀ ∧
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
    ∀ H ε : ℝ, 0 < H → 0 ≤ ε → ε ≤ ε₀ →
      (∀ x, layerScale L k Ω x ≤ H) →
      (∀ l, ‖(ρ (U l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε / H) →
      (∀ x, ‖divergence (Pi.single · 1)
        (fun l ↦ (ρ (U l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) x‖ ≤
          Fintype.card ι * ε / H ^ 2) →
      (∀ x y, layerCorner L k Ω y = layerCorner L k Ω x →
        ‖gaugeAverageKernel L N K F k Ω U (layerCorner L k Ω x) y ρ - 1‖ ≤ ε) →
      let Q := cellKernelMatrix L k Ω
        (fun c y ↦ gaugeAverageKernel L N K F k Ω U c y ρ)
      let Q₀ := cellKernelMatrix L k Ω
        (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      let DU := (torusDiffMatrix (ρ ∘ U)).submatrix id
        (Subtype.val : {b : (ι → ZMod (towerSize L N K)) × κ // b.1 ∈ S} →
          (ι → ZMod (towerSize L N K)) × κ)
      let D₀ := (torusDiffMatrix 1).submatrix id
        (Subtype.val : {b : (ι → ZMod (towerSize L N K)) × κ // b.1 ∈ S} →
          (ι → ZMod (towerSize L N K)) × κ)
      let dist := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
      ∀ b b' : (ι → ZMod (towerSize L N K)) × ι,
        ‖(DU * (1 - multiscaleLandauProjection S L k Ω (ρ ∘ U) Q 1) * DUᴴ -
          D₀ * (1 - multiscaleLandauProjection S L k Ω 1 Q₀ 1) * D₀ᴴ).submatrix
            (fun i ↦ (b, i)) (fun j ↦ (b', j))‖ ≤
          (C * ε) / (layerScale L k Ω b.1 *
            Real.sqrt (layerScale L k Ω b.1 ^ Fintype.card ι) * layerScale L k Ω b'.1 *
              Real.sqrt (layerScale L k Ω b'.1 ^ Fintype.card ι)) *
                Real.exp (-(ν * dist (layerCorner L k Ω b.1) (layerCorner L k Ω b'.1))) := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨Cb, τ, ϱb, δb, hCb, hτ, hϱb, hδb, Hcol⟩ :=
    exists_norm_exp_weight_dirichletSolution_gaugeAverage_le_and_sub
      (ι := ι) (κ := κ) ρ hCρ hρ hL
  obtain ⟨Cg, σ, ϱg, δg, εg, hCg, hσ, hϱg, hδg, hεg, Hgram⟩ :=
    exists_blockSchurNorm_normalised_scalarGram_inv_le_and_sub
      (ι := ι) (κ := κ) ρ hCρ hρ hL
  let ν := min (τ / 4) σ
  have hν : 0 < ν := lt_min (by positivity) hσ
  let ϱ := max (max ϱb ϱg) (2 + 8 * (Fintype.card ι + 4 : ℝ) * Real.log L / ν)
  have hϱble : ϱb ≤ ϱ := (le_max_left _ _).trans (le_max_left _ _)
  have hϱgle : ϱg ≤ ϱ := (le_max_right _ _).trans (le_max_left _ _)
  have hϱ : 1 < ϱ := hϱb.trans_le hϱble
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hlarge : 8 * (Fintype.card ι + 4 : ℝ) * Real.log L ≤ ν * (ϱ - 1) := by
    have hh : 8 * (Fintype.card ι + 4 : ℝ) * Real.log L / ν ≤ ϱ - 2 := by
      linarith only [le_max_right (max ϱb ϱg)
        (2 + 8 * (Fintype.card ι + 4 : ℝ) * Real.log L / ν)]
    have hh' := (div_le_iff₀ hν).1 hh
    nlinarith only [hh', hν]
  have hrate : 2 * ν + (Fintype.card ι + 4 : ℝ) *
      (Real.log L / (ϱ - 1)) ≤ τ := by
    have hn : 0 ≤ (Fintype.card ι + 4 : ℝ) * Real.log L := by positivity
    have hs : (Fintype.card ι + 4 : ℝ) * (Real.log L / (ϱ - 1)) ≤ ν := by
      rw [← mul_div_assoc, div_le_iff₀ (sub_pos.2 hϱ)]
      nlinarith only [hlarge, hn]
    have hντ : ν ≤ τ / 4 := min_le_left _ _
    linarith only [hs, hντ, hτ]
  have hcount : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) := by
    have hdlog := mul_nonneg (Nat.cast_nonneg (Fintype.card ι) :
      (0 : ℝ) ≤ Fintype.card ι) hlog
    nlinarith only [hlarge, hdlog, hlog]
  let Cw := Real.exp (τ * Fintype.card ι) * Cb * Real.exp (τ * Fintype.card ι)
  let J := Real.exp (τ * (2 * Fintype.card ι + 2))
  let CE := Fintype.card ι * (3 + J) + 2
  let Bv := 2 * Cw * (1 + (L : ℝ) ^ 2 * J)
  let Bd := 2 * Cw * (1 + CE * Cw + (L : ℝ) ^ 2 * J)
  let Bc := Bv + Bd
  have hCw : 0 ≤ Cw := by positivity
  have hCE : 0 ≤ CE := by positivity
  have hBv : 0 ≤ Bv := by positivity
  have hBd : 0 ≤ Bd := by positivity
  have hBc : 0 ≤ Bc := add_nonneg hBv hBd
  let ε₀ := min εg (min 1 (1 / (2 * (Cw * CE + 1))))
  have hε₀ : 0 < ε₀ := by positivity
  let C := 3 * Bc ^ 2 * (2 * Cg) * ((L : ℝ) ^ (Fintype.card ι + 4) *
    layerSumConst (Fintype.card ι) L ν) ^ 2
  refine ⟨C, ν, ϱ, min δb δg, ε₀, by dsimp only [C]; positivity, hν, hϱ,
    lt_min hδb hδg, hε₀, fun N K _ k Ω hgeom hk hsep S hS F hF U δ hδ hδ₀ hpla
      H ε hH hε hε₁ hscale hU hdiv hnear ↦ ?_⟩
  have hεone : ε ≤ 1 := hε₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsmall : Cw * (CE * ε) ≤ 1 / 2 := by
    have he : ε ≤ 1 / (2 * (Cw * CE + 1)) :=
      hε₁.trans ((min_le_right _ _).trans (min_le_right _ _))
    have he' := (le_div_iff₀ (by positivity : 0 < 2 * (Cw * CE + 1))).1 he
    nlinarith only [he', hε]
  have hsepb := fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hϱble (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j))
    (hsep j hj hjk x hx y hy)
  have hsepg := fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hϱgle (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j))
    (hsep j hj hjk x hx y hy)
  have hSb := fun x hx y hy ↦ hϱble.trans_lt (hS x hx y hy)
  have hSg := fun x hx y hy ↦ hϱgle.trans_lt (hS x hx y hy)
  have hg := Hgram N K k Ω hgeom hk hsepg S hSg F hF U δ hδ
    (hδ₀.trans (min_le_right _ _)) hpla H ε hH hε (hε₁.trans (min_le_left _ _))
    hscale hU hdiv hnear
  intro Q Q₀ DU D₀ dist
  let X := (multiscaleOperatorOn S L k Ω (ρ ∘ U) Q 1)⁻¹ * (averageOn S L k Ω Q)ᴴ
  let X₀ := (multiscaleOperatorOn S L k Ω 1 Q₀ 1)⁻¹ * (averageOn S L k Ω Q₀)ᴴ
  let D := diagonal (fun i : CornerIndex L k Ω S κ ↦
    (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹)
  let A := X * D
  let A₀ := X₀ * D
  let T := DU * X
  let T₀ := D₀ * X₀
  let w := expWeight ν dist
  let q := fun j : CornerIndex L k Ω S κ ↦ j.1.1
  let W := fun c (b : (ι → ZMod (towerSize L N K)) × ι) ↦
    Real.exp (τ * dist (layerCorner L k Ω b.1) c) / layerScale L k Ω b.1
  have heq (V : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ)
        ((ι → ZMod (towerSize L N K)) × κ) ℂ) (c)
      (hc : layerCorner L k Ω c = c ∧ c ∈ S) (v : EuclideanSpace ℂ κ) :=
    scalarGradientColumn_single_mulVec_eq_dirichletSolution (U := V) (Q := Q')
      (a := 1) S hc v
  have hT (c) (hc : layerCorner L k Ω c = c ∧ c ∈ S) (v : EuclideanSpace ℂ κ) :
      ‖fun b : (ι → ZMod (towerSize L N K)) × ι ↦ W c b • euclideanField
        (T *ᵥ fun j : CornerIndex L k Ω S κ ↦
          if j.1.1 = c then v j.1.2 else 0) b‖ ≤ Bv * ‖v‖ := by
    have hh := ((Hcol N K k Ω hgeom hk hsepb S hSb F hF U δ hδ
      (hδ₀.trans (min_le_left _ _)) hpla H ε hH hε hεone hscale hU hdiv hnear
      c 0 0 hsmall).2 v).2.1
    dsimp only [T, DU, X]
    rw [heq _ _ c hc v]
    refine hh.trans ?_
    dsimp only [Bv]
    gcongr
    exact mul_le_of_le_one_left (sq_nonneg (L : ℝ)) hεone
  have hTd (c) (hc : layerCorner L k Ω c = c ∧ c ∈ S) (v : EuclideanSpace ℂ κ) :
      ‖fun b : (ι → ZMod (towerSize L N K)) × ι ↦ W c b • euclideanField
        ((T - T₀) *ᵥ fun j : CornerIndex L k Ω S κ ↦
          if j.1.1 = c then v j.1.2 else 0) b‖ ≤ (Bd * ε) * ‖v‖ := by
    have hh := ((Hcol N K k Ω hgeom hk hsepb S hSb F hF U δ hδ
      (hδ₀.trans (min_le_left _ _)) hpla H ε hH hε hεone hscale hU hdiv hnear
      c 0 0 hsmall).2 v).2.2
    rw [Matrix.sub_mulVec]
    dsimp only [T, T₀, DU, D₀, X, X₀]
    rw [heq _ _ c hc v, heq _ _ c hc v]
    simp_rw [euclideanField_sub]
    exact hh.trans_eq (by dsimp only [Bd]; ring)
  have hTc (c) (hc : layerCorner L k Ω c = c ∧ c ∈ S) (v : EuclideanSpace ℂ κ) :
      ‖fun b : (ι → ZMod (towerSize L N K)) × ι ↦ W c b • euclideanField
        (T *ᵥ fun j : CornerIndex L k Ω S κ ↦
          if j.1.1 = c then v j.1.2 else 0) b‖ ≤ Bc * ‖v‖ :=
    (hT c hc v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hBd)
      (norm_nonneg v))
  have hTdc (c) (hc : layerCorner L k Ω c = c ∧ c ∈ S) (v : EuclideanSpace ℂ κ) :
      ‖fun b : (ι → ZMod (towerSize L N K)) × ι ↦ W c b • euclideanField
        ((T - T₀) *ᵥ fun j : CornerIndex L k Ω S κ ↦
          if j.1.1 = c then v j.1.2 else 0) b‖ ≤ (Bc * ε) * ‖v‖ :=
    (hTd c hc v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hBv) hε) (norm_nonneg v))
  have hT₀ (c) (hc : layerCorner L k Ω c = c ∧ c ∈ S) (v : EuclideanSpace ℂ κ) :
      ‖fun b : (ι → ZMod (towerSize L N K)) × ι ↦ W c b • euclideanField
        (T₀ *ᵥ fun j : CornerIndex L k Ω S κ ↦
          if j.1.1 = c then v j.1.2 else 0) b‖ ≤ Bc * ‖v‖ := by
    let f := fun j : CornerIndex L k Ω S κ ↦ if j.1.1 = c then v j.1.2 else 0
    have he : (fun b : (ι → ZMod (towerSize L N K)) × ι ↦ W c b •
        euclideanField (T₀ *ᵥ f) b) =
        (fun b ↦ W c b • euclideanField (T *ᵥ f) b) -
        (fun b ↦ W c b • euclideanField ((T - T₀) *ᵥ f) b) := by
      funext b
      rw [Pi.sub_apply, Matrix.sub_mulVec, euclideanField_sub, smul_sub]
      abel
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add (hT c hc v) (hTd c hc v)).trans ?_)
    change Bv * ‖v‖ + Bd * ε * ‖v‖ ≤ (Bv + Bd) * ‖v‖
    have hh := mul_le_of_le_one_right hBd hεone
    nlinarith only [hh, norm_nonneg v]
  have hwle : ∀ x y, w x y ≤ expWeight σ dist x y := by
    intro x y
    apply NNReal.coe_le_coe.1
    change Real.exp (ν * dist x y) ≤ Real.exp (σ * dist x y)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (layerDist_nonneg (Nat.cast_nonneg L) x y))
  have hmono (M : Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ) :
      (blockSchurNorm w q q M : ℝ) ≤
        (blockSchurNorm (expWeight σ dist) q q M : ℝ) :=
    NNReal.coe_le_coe.2 (max_le_max
      (weightedRowNorm_mono hwle (fun _ _ ↦ le_rfl))
      (weightedColNorm_mono hwle (fun _ _ ↦ le_rfl)))
  have hJ : (blockSchurNorm w q q (Aᴴ * A)⁻¹ : ℝ) ≤ Cg :=
    (hmono _).trans hg.2.2.2.2.1
  have hJd : (blockSchurNorm w q q ((Aᴴ * A)⁻¹ - (A₀ᴴ * A₀)⁻¹) : ℝ) ≤ Cg * ε :=
    (hmono _).trans hg.2.2.2.2.2.1
  have hJ₀ : (blockSchurNorm w q q (A₀ᴴ * A₀)⁻¹ : ℝ) ≤ 2 * Cg := by
    have hh := l2_blockSchurNorm_sub_le (w := w) q q (Aᴴ * A)⁻¹
      ((Aᴴ * A)⁻¹ - (A₀ᴴ * A₀)⁻¹)
    rw [sub_sub_cancel] at hh
    have hh' := NNReal.coe_le_coe.2 hh
    simp only [NNReal.coe_add] at hh'
    exact hh'.trans ((add_le_add hJ hJd).trans (by
      have he := mul_le_of_le_one_right hCg hεone
      linarith only [he]))
  exact norm_covariant_projection_sub_le_of_weighted_columns hgeom S hϱ hsep
    hν hBc (by positivity : 0 ≤ 2 * Cg) hε hrate hcount hTc hT₀ hTdc
    (hJ.trans (by linarith only [hCg])) hJ₀
    (hJd.trans (mul_le_mul_of_nonneg_right (by linarith only [hCg]) hε))

/-- Both physical absolute sums of the actual differentiated Landau comparison.
All column, inverse-Gram, counting and mesh-normalization inputs are discharged.
One common rate and bound precede the mesh, volume, depth, domains and support;
every ambient bond is retained. The explicit common-gauge link, divergence and
contour-mean bounds still need construction at the original source reads in REG-X.
The coefficient is a weaker constant, NOT rs60 (4.11). -/
theorem exists_sum_norm_physical_covariant_projection_sub_le
    {B : Type*} [CStarAlgebra B]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) (hL : 2 ≤ L) :
    letI : NeZero L := ⟨by omega⟩
    ∃ C ν ϱ δ₀ ε₀ : ℝ, 0 ≤ C ∧ 0 < ν ∧ 1 < ϱ ∧ 0 < δ₀ ∧ 0 < ε₀ ∧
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
    ∀ H ε : ℝ, 0 < H → 0 ≤ ε → ε ≤ ε₀ →
      (∀ x, layerScale L k Ω x ≤ H) →
      (∀ l, ‖(ρ (U l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε / H) →
      (∀ x, ‖divergence (Pi.single · 1)
        (fun l ↦ (ρ (U l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) x‖ ≤
          Fintype.card ι * ε / H ^ 2) →
      (∀ x y, layerCorner L k Ω y = layerCorner L k Ω x →
        ‖gaugeAverageKernel L N K F k Ω U (layerCorner L k Ω x) y ρ - 1‖ ≤ ε) →
      let Q := cellKernelMatrix L k Ω
        (fun c y ↦ gaugeAverageKernel L N K F k Ω U c y ρ)
      let Q₀ := cellKernelMatrix L k Ω
        (fun _ _ ↦ (1 : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      let DU := (torusDiffMatrix (ρ ∘ U)).submatrix id
        (Subtype.val : {b : (ι → ZMod (towerSize L N K)) × κ // b.1 ∈ S} →
          (ι → ZMod (towerSize L N K)) × κ)
      let D₀ := (torusDiffMatrix 1).submatrix id
        (Subtype.val : {b : (ι → ZMod (towerSize L N K)) × κ // b.1 ∈ S} →
          (ι → ZMod (towerSize L N K)) × κ)
      let M := fun b b' : (ι → ZMod (towerSize L N K)) × ι ↦
        (DU * (1 - multiscaleLandauProjection S L k Ω (ρ ∘ U) Q 1) * DUᴴ -
          D₀ * (1 - multiscaleLandauProjection S L k Ω 1 Q₀ 1) * D₀ᴴ).submatrix
            (fun i ↦ (b, i)) (fun j ↦ (b', j))
      ∀ η : ℝ, η ≠ 0 →
    let s := fun b : (ι → ZMod (towerSize L N K)) × ι ↦ layerScale L k Ω b.1
    let D := fun b b' : (ι → ZMod (towerSize L N K)) × ι ↦ layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
          (layerCorner L k Ω b.1) (layerCorner L k Ω b'.1)
    let P := (η ^ (-(Fintype.card ι : ℤ) - 2) : ℝ) • M
    (∀ b, ∑ b', Real.exp (ν * D b b') *
      ‖forwardKernel (fun _ ↦ η ^ Fintype.card ι) (fun b ↦ (η * s b) ^ 3)
        (fun b' ↦ η * s b') P b b'‖ ≤
      C * ε) ∧
    (∀ b', ∑ b, Real.exp (ν * D b b') *
      ‖pairedKernel (fun _ ↦ η ^ Fintype.card ι) (fun b ↦ ((η * s b) ^ 3)⁻¹)
        (fun b' ↦ (η * s b')⁻¹) P b b'‖ ≤
      C * ε) := by
  have : NeZero L := ⟨by omega⟩
  obtain ⟨C, τ, ϱ₀, δ₀, ε₀, hC, hτ, hϱ₀, hδ₀, hε₀, Hpoint⟩ :=
    exists_norm_covariant_projection_sub_le (ι := ι) (κ := κ) ρ hCρ hρ hL
  let ν := τ / 4
  have hν : 0 < ν := by positivity
  let ϱ := max ϱ₀ (2 + 32 * (Fintype.card ι + 4 : ℝ) * Real.log L / τ)
  have hϱle : ϱ₀ ≤ ϱ := le_max_left _ _
  have hϱ : 1 < ϱ := hϱ₀.trans_le hϱle
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hlarge : 32 * (Fintype.card ι + 4 : ℝ) * Real.log L ≤ τ * (ϱ - 1) := by
    have hh : 32 * (Fintype.card ι + 4 : ℝ) * Real.log L / τ ≤ ϱ - 2 := by
      linarith only [le_max_right ϱ₀
        (2 + 32 * (Fintype.card ι + 4 : ℝ) * Real.log L / τ)]
    have hh' := (div_le_iff₀ hτ).1 hh
    nlinarith only [hh', hτ]
  have hrate : ν + ν + (Fintype.card ι + 2 : ℝ) *
      (Real.log L / (ϱ - 1)) ≤ τ := by
    have hs : (Fintype.card ι + 2 : ℝ) * (Real.log L / (ϱ - 1)) ≤ τ / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (sub_pos.2 hϱ)]
      nlinarith only [hlarge, hlog,
        mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι) hlog]
    dsimp only [ν]
    linarith only [hs]
  have hcount : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) := by
    dsimp only [ν]
    nlinarith only [hlarge, hlog,
      mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι) hlog]
  let Cabs := Fintype.card ι * ((C * (L : ℝ) ^ (Fintype.card ι + 2)) *
    layerSumConst (Fintype.card ι) L ν)
  have hCabs : 0 ≤ Cabs := by
    dsimp only [Cabs]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (mul_nonneg hC (pow_nonneg (Nat.cast_nonneg _) _)) (layerSumConst_nonneg _ _ _))
  refine ⟨Cabs, ν, ϱ, δ₀, ε₀, hCabs, hν, hϱ, hδ₀, hε₀,
    fun N K _ k Ω hgeom hk hsep S hS F hF U δ hδ hδ₁ hpla
      H ε hH hε hε₁ hscale hU hdiv hnear ↦ ?_⟩
  have hsep₀ := fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right hϱle (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j))
    (hsep j hj hjk x hx y hy)
  have hS₀ := fun x hx y hy ↦ hϱle.trans_lt (hS x hx y hy)
  have hp := Hpoint N K k Ω hgeom hk hsep₀ S hS₀ F hF U δ hδ hδ₁ hpla
    H ε hH hε hε₁ hscale hU hdiv hnear
  intro Q Q₀ DU D₀ M η hη s D P
  have hsums := sum_norm_physical_gradient_kernel_le hgeom hϱ hsep
    (mul_nonneg hC hε) hν hrate hcount M hp hη
  have he : Fintype.card ι * (((C * ε) * (L : ℝ) ^ (Fintype.card ι + 2)) *
      layerSumConst (Fintype.card ι) L ν) = Cabs * ε := by dsimp only [Cabs]; ring
  exact ⟨fun b ↦ (hsums.1 b).trans_eq he, fun b' ↦ (hsums.2 b').trans_eq he⟩

end LatticeGauge.Multiscale
