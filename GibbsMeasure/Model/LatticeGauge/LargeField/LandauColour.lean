/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.Matrix.MulVecExtend
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionExpansion
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementRows

/-!
# The Landau condition under inclusion of colours

A vector in the kernel of the Landau projection has coarse Laplacian. This direction
works even if the fine or coarse inverse is singular. Transporting the Laplacian and
the adjoint average suffices to transport the kernel.
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge.Multiscale

variable {ι κ η : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] {n L k : ℕ} [NeZero n] {Ω : ℕ → Finset (ι → ZMod n)}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- The coarse load is obtained by subtracting the penalty from the load for the
massive operator. A singular fine operator makes the Landau projection the identity. -/
theorem exists_conjTranspose_averageOn_mulVec_eq_laplacianOn_of_landau
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    {v : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ}
    (hv : multiscaleLandauProjection S L k Ω U Q a *ᵥ v = 0) :
    ∃ μ, (averageOn S L k Ω Q)ᴴ *ᵥ μ = laplacianOn S U *ᵥ v := by
  let B := multiscaleOperatorOn S L k Ω U Q a
  let C := averageOn S L k Ω Q
  let w := (cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ (C *ᵥ (B⁻¹ *ᵥ v))
  have he : v = B⁻¹ *ᵥ (Cᴴ *ᵥ w) := by
    rw [multiscaleLandauProjection, sub_mulVec, one_mulVec, sub_eq_zero] at hv
    simpa only [← mulVec_mulVec] using hv
  by_cases hB : IsUnit B.det
  · have hb : B *ᵥ v = Cᴴ *ᵥ w := by
      conv_lhs => rw [he, mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]
    refine ⟨w - cornerWeight S L k Ω a *ᵥ (C *ᵥ v), ?_⟩
    change Cᴴ *ᵥ _ = _
    rw [mulVec_sub, ← hb]
    unfold B
    rw [multiscaleOperatorOn_eq_add hgeom hsupp S hS, add_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, add_sub_cancel_right]
  · rw [nonsing_inv_apply_not_isUnit _ hB, zero_mulVec] at he
    exact ⟨0, by rw [he, mulVec_zero, mulVec_zero]⟩


/-- Transfer a Landau constraint through linear maps on sites, bonds and corners.
Only the adjoint of the corner average needs to commute with the inclusion. -/
theorem landau_of_intertwines (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    {V : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ η →L[ℂ] EuclideanSpace ℂ η)}
    {P : Matrix ((ι → ZMod n) × η) ((ι → ZMod n) × η) ℂ} {a' : ℝ}
    (hsupp' : ∀ b y, P b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hB : IsUnit (multiscaleOperatorOn S L k Ω V P a'))
    (hK : IsUnit (cornerGreenSq S L k Ω V P a'))
    (f : ({x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ) → {x : (ι → ZMod n) × η // x.1 ∈ S} → ℂ)
    (g : (((ι → ZMod n) × ι) × κ → ℂ) → ((ι → ZMod n) × ι) × η → ℂ)
    (h : (CornerIndex L k Ω S κ → ℂ) → CornerIndex L k Ω S η → ℂ)
    (hD : ∀ v, (torusDiffMatrix V).submatrix id Subtype.val *ᵥ f v =
      g ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ v))
    (hD' : ∀ v, ((torusDiffMatrix V).submatrix id Subtype.val)ᴴ *ᵥ g v =
      f (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ v))
    (hQ : ∀ v, (averageOn S L k Ω P)ᴴ *ᵥ h v = f ((averageOn S L k Ω Q)ᴴ *ᵥ v))
    {v : ((ι → ZMod n) × ι) × κ → ℂ}
    (hv : multiscaleLandauProjection S L k Ω U Q a *ᵥ
      (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ v) = 0) :
    multiscaleLandauProjection S L k Ω V P a' *ᵥ
      (((torusDiffMatrix V).submatrix id Subtype.val)ᴴ *ᵥ g v) = 0 := by
  obtain ⟨μ, hμ⟩ :=
    exists_conjTranspose_averageOn_mulVec_eq_laplacianOn_of_landau hgeom hsupp S hS hv
  apply multiscaleLandauProjection_mulVec_eq_zero_of_laplacianOn_mulVec_eq hgeom hsupp' S hS
    hB hK (μ := h μ)
  rw [hQ, hμ, laplacianOn_eq_conjTranspose_mul, laplacianOn_eq_conjTranspose_mul,
    ← mulVec_mulVec, ← mulVec_mulVec, hD', hD, hD']


section Inclusion

variable {V : LatticeLink (ι → ZMod n) ι →
    unitary (EuclideanSpace ℂ η →L[ℂ] EuclideanSpace ℂ η)}
  (e : κ ↪ η)
  (hU : ∀ l i j, (V l : EuclideanSpace ℂ η →L[ℂ] EuclideanSpace ℂ η)
    (EuclideanSpace.single (e j) 1) (e i) =
      (U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1) i)
  (h₁ : ∀ l i, i ∉ Set.range e → ∀ j, (V l : EuclideanSpace ℂ η →L[ℂ] EuclideanSpace ℂ η)
    (EuclideanSpace.single (e j) 1) i = 0)
  (h₂ : ∀ l j, j ∉ Set.range e → ∀ i, (V l : EuclideanSpace ℂ η →L[ℂ] EuclideanSpace ℂ η)
    (EuclideanSpace.single j 1) (e i) = 0)

include hU h₁ h₂

/-- A reducing colour space for every link reduces the Dirichlet difference and
its adjoint, with the same restriction on the sites for both colours. -/
theorem torusDiffMatrix_mulVec_extend (S : Finset (ι → ZMod n)) :
    let j := fun r : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
      (⟨(r.1.1, e r.1.2), r.2⟩ : {x : (ι → ZMod n) × η // x.1 ∈ S})
    let i := fun p : ((ι → ZMod n) × ι) × κ ↦ (p.1, e p.2)
    let D := (torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _)
    let D' := (torusDiffMatrix V).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × η // x.1 ∈ S} → _)
    (∀ v, D' *ᵥ extend j v 0 = extend i (D *ᵥ v) 0) ∧
      (∀ v, D'ᴴ *ᵥ extend i v 0 = extend j (Dᴴ *ᵥ v) 0) := by
  intro j i D D'
  have hj : Injective j := by
    rintro ⟨⟨x, a⟩, hx⟩ ⟨⟨y, b⟩, hy⟩
    simp [j]
  have hi : Injective i := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    simp [i]
  have hm : ∀ r p, D' (i r) (j p) = D r p := by
    intro r p
    simp only [D', D, i, j, submatrix_apply, id_eq, torusDiffMatrix, covariantDiffMatrix,
      of_apply, hU, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff]
  rw [Matrix.mulVec_extend_eq_extend_iff hi hj, Matrix.mulVec_extend_eq_extend_iff hj hi]
  refine ⟨⟨hm, ?_⟩, fun p r ↦ congrArg star (hm r p), ?_⟩
  · intro r hr p
    have h : r.2 ∉ Set.range e := fun ⟨a, ha⟩ ↦ hr ⟨(r.1, a), Prod.ext rfl ha⟩
    have hn : e p.1.2 ≠ r.2 := fun hh ↦ h ⟨_, hh⟩
    simp [D', j, torusDiffMatrix, covariantDiffMatrix, h₁ _ _ h, hn]
  · intro p hp r
    have h : p.1.2 ∉ Set.range e := fun ⟨a, ha⟩ ↦
      hp ⟨⟨(p.1.1, a), p.2⟩, Subtype.ext (Prod.ext rfl ha)⟩
    have hn : p.1.2 ≠ e r.2 := fun hh ↦ h ⟨_, hh.symm⟩
    simp [D', i, torusDiffMatrix, covariantDiffMatrix, h₂ _ _ h, Prod.ext_iff, hn]


/-- The two orientations of the curl and its adjoint preserve the same colour
coordinates. In particular compression commutes with the half curl square. -/
theorem half_curl_mulVec_extend :
    let i := fun p : ((ι → ZMod n) × ι) × κ ↦ (p.1, e p.2)
    let C := covariantCurlMatrix (Pi.single · 1) U
    let C' := covariantCurlMatrix (Pi.single · 1) V
    ∀ v, (((1 / 2 : ℝ) : ℂ) • (C'ᴴ * C')) *ᵥ extend i v 0 =
      extend i ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ v) 0 := by
  intro i C C' v
  let j := fun r : ((ι → ZMod n) × (ι × ι)) × κ ↦ (r.1, e r.2)
  have hj : Injective j := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    simp [j]
  have hi : Injective i := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    simp [i]
  have hm : ∀ r p, C' (j r) (i p) = C r p := by
    intro r p
    simp [C', C, i, j, covariantCurlMatrix, covariantStep, transportShift, Matrix.one_apply, hU]
  have hC : ∀ w, C' *ᵥ extend i w 0 = extend j (C *ᵥ w) 0 := by
    refine (Matrix.mulVec_extend_eq_extend_iff hj hi).2 ⟨hm, ?_⟩
    intro r hr p
    have h : r.2 ∉ Set.range e := fun ⟨a, ha⟩ ↦ hr ⟨(r.1, a), Prod.ext rfl ha⟩
    have hn : r.2 ≠ e p.2 := fun hh ↦ h ⟨_, hh.symm⟩
    simp [C', i, covariantCurlMatrix, covariantStep, transportShift, Matrix.one_apply,
      h₁ _ _ h, hn]
  have hC' : ∀ w, C'ᴴ *ᵥ extend j w 0 = extend i (Cᴴ *ᵥ w) 0 := by
    refine (Matrix.mulVec_extend_eq_extend_iff hi hj).2 ⟨fun p r ↦ congrArg star (hm r p), ?_⟩
    intro p hp r
    have h : p.2 ∉ Set.range e := fun ⟨a, ha⟩ ↦ hp ⟨(p.1, a), Prod.ext rfl ha⟩
    have hn : e r.2 ≠ p.2 := fun hh ↦ h ⟨_, hh⟩
    simp [C', j, covariantCurlMatrix, covariantStep, transportShift, Matrix.one_apply,
      h₂ _ _ h, hn]
  rw [smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hC, hC']
  funext p
  by_cases hp : p ∈ Set.range i
  · obtain ⟨p, rfl⟩ := hp
    rw [Pi.smul_apply, hi.extend_apply, hi.extend_apply, Pi.smul_apply]
  · simp only [Pi.smul_apply, extend_apply' _ _ _ hp, Pi.zero_apply, smul_zero]

end Inclusion

omit [Fintype ι] [LinearOrder ι] [DecidableEq κ] [DecidableEq η] in
/-- Extension in the colour factor is a fibrewise isometry. -/
theorem norm_euclideanField_extend {X : Type*} (e : κ ↪ η) (v : X × κ → ℂ) (x : X) :
    ‖euclideanField (extend (fun p : X × κ ↦ (p.1, e p.2)) v 0) x‖ =
      ‖euclideanField v x‖ := by
  have he : Injective (fun p : X × κ ↦ (p.1, e p.2)) := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    simp
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine (Fintype.sum_of_injective e e.injective _ _ ?_ ?_).symm
  · intro j hj
    have hj' : (x, j) ∉ Set.range (fun p : X × κ ↦ (p.1, e p.2)) :=
      fun ⟨p, hp⟩ ↦ hj ⟨p.2, congrArg Prod.snd hp⟩
    simp [euclideanField, extend_apply' _ _ _ hj']
  · intro j
    exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (he.extend_apply v 0 (x, j)).symm

end LatticeGauge.Multiscale
