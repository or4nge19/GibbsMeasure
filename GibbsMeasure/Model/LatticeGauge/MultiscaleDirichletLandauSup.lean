/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameLandauSup
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauDirichlet

/-!
# The complement of the Landau projection with Dirichlet conditions, in weighted sup norms

T. Bałaban, CMP 99 (1985), 389, (3.25) and p. 417: on a domain `S = Ω₀` with Dirichlet conditions
on `Sᶜ`, `P_S = 1 - R_S = G′_S Q_Sᴴ (Q_S G′_S² Q_Sᴴ)⁻¹ Q_S G′_S`. Fields on `S` are read on the
torus through their extension by zero, `G′_S` through `dirichletSolution`. This file proves the
Dirichlet forms of the torus results of `MultiscaleAveragingFrameLandauSup` and of the plaquette
form of the cell bound of `G′`.

## Main statements

* `Multiscale.norm_euclideanField_extend_one_sub_multiscaleLandauProjection_zpow_le`:
  `P_S : Y_p → Y_p` and `D_U P_S : Y_p → X_{p-1}` from the Dirichlet cell bounds of `G′_S`
  and the entry decay of `(Q_S G′_S² Q_Sᴴ)⁻¹`;
* `Multiscale.exists_norm_dirichletSolution_cellKernel_le_of_plaquette`: the cell bounds of
  `G′_S` under plaquette smallness, for every `S` whose complement is far from `Ω₁`;
* `IsUniformAveragingFrame.exists_norm_extend_one_sub_multiscaleLandauProjection_zpow_le`: the
  bounds of `P_S` with uniform constants for every uniformly averaging frame family.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **`P_S = G′_S F`**: the extension by zero of `(1 - R_S) f|_S` is the Dirichlet solution of
the coarse source `F = Q_Sᴴ K_S⁻¹ Q_S G′_S f|_S`, `K_S = Q_S G′_S² Q_Sᴴ`, extended by zero. -/
theorem extend_one_sub_multiscaleLandauProjection_mulVec_eq_dirichletSolution
    (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) (f : (ι → ZMod n) × κ → ℂ) :
    Function.extend (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
        ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ fun y ↦ f y.1) 0 =
      dirichletSolution S L k Ω U Q a (Function.extend Subtype.val
        ((averageOn S L k Ω Q)ᴴ *ᵥ ((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ
          (averageOn S L k Ω Q *ᵥ ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
            fun q ↦ f q.1)))) 0) := by
  have hFS : (fun p : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ Function.extend Subtype.val
      ((averageOn S L k Ω Q)ᴴ *ᵥ ((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ
        (averageOn S L k Ω Q *ᵥ ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          fun q ↦ f q.1)))) 0 p.1) =
      (averageOn S L k Ω Q)ᴴ *ᵥ ((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ
        (averageOn S L k Ω Q *ᵥ ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          fun q ↦ f q.1))) :=
    funext fun p ↦ Subtype.val_injective.extend_apply _ _ _
  rw [dirichletSolution, hFS, multiscaleLandauProjection, sub_sub_cancel]
  simp only [← mulVec_mulVec]

/-- **`P_S = 1 - R_S` and `D_U P_S` on a cell source, with Dirichlet conditions** (the form of
`norm_one_sub_multiscaleLandauProjection_cell_le` on `S`). Inputs: the cell bounds of the
Dirichlet solution `G′_S f` and of `D_U G′_S f` (CMP 99 (3.42) on `S`) and the entry decay of
`K_S⁻¹`, `K_S = Q_S G′_S² Q_Sᴴ` (CMP 99 (3.48) on `S`). A source on the cell of `c₀` with colour
vectors of norm at most `m₀` has `‖(P_S f)(x)‖ ≤ C m₀ e^{-(δ₄/2) D(x, c₀)}` and
`‖(D_U P_S f)(x, μ)‖ ≤ C m₀ ℓ(x)^{-1} e^{-(δ₄/2) D(x, c₀)}` (extension by zero, every site),
with the constant `C` of the torus. -/
theorem norm_euclideanField_extend_one_sub_multiscaleLandauProjection_cell_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (S : Finset (ι → ZMod n)) {B₁ δ' B₃ δ₃ δ₄ : ℝ} (hB₁ : 0 ≤ B₁) (hδ' : 0 < δ') (hB₃ : 0 ≤ B₃)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField (dirichletSolution S L k Ω U Q a f) x‖ ≤
          B₁ * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ dirichletSolution S L k Ω U Q a f)
          (x, μ)‖ ≤
        B₁ * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀)
    (hK : ∀ i j : CornerIndex L k Ω S κ, ‖(cornerGreenSq S L k Ω U Q a)⁻¹ i j‖ *
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
          B₃ * Real.exp (-(δ₃ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)))
    (hδ₄ : 0 < δ₄) (hδ₄a : δ₄ ≤ δ₃ - Fintype.card ι * (Real.log L / (ϱ - 1)))
    (hδ₄b : δ₄ ≤ δ') (hq : 2 * Real.log L ≤ (δ' - δ₄) * (ϱ - 1))
    (hcond : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 2 / 2 * (ϱ - 1))
    {c₀ : ι → ZMod n} (hc₀ : layerCorner L k Ω c₀ = c₀) (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ)
    (hfc : ∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c₀) (hm : ∀ y, ‖euclideanField f y‖ ≤ m₀)
    (x : ι → ZMod n) :
    ‖euclideanField (Function.extend Subtype.val
        ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ fun y ↦ f y.1) 0) x‖ ≤
      B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 * (L : ℝ) ^ (Fintype.card ι + 2) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
          Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) * m₀ *
            Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
    ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ Function.extend Subtype.val
        ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ fun y ↦ f y.1) 0) (x, μ)‖ ≤
      B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 * (L : ℝ) ^ (Fintype.card ι + 2) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
          Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) * m₀ * layerScale L k Ω x ^ (-1 : ℤ) *
            Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  classical
  have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm c₀)
  have hS₂ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2) := layerSumConst_nonneg _ _ _
  obtain ⟨T, hT⟩ : ∃ T : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] ((ι → ZMod n) × κ → ℂ),
      ∀ g, T g = dirichletSolution S L k Ω U Q a g :=
    ⟨Function.ExtendByZero.linearMap ℂ ℂ
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) ∘ₗ
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹).mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ),
      fun g ↦ rfl⟩
  have hF := norm_euclideanField_landauSource_le hgeom hsep hϱ1 hsupp hent S hB₁ hδ' hB₃
    (fun c hc g m hgc hgm z ↦ (hG c hc g m hgc hgm z).1) hK hδ₄ hδ₄a hδ₄b hcond hc₀ f m₀ hfc hm
  have hA : 0 ≤ (Fintype.card κ : ℝ) ^ 4 * B₁ * B₃ * Real.exp (2 * δ' * Fintype.card ι) *
      (L : ℝ) ^ Fintype.card ι * layerSumConst (Fintype.card ι) L (δ₄ / 2) *
        Real.exp (δ₄ / 2 * Fintype.card ι) * m₀ := by positivity
  have hrate : (((-2 : ℤ).natAbs : ℕ) : ℝ) * Real.log L ≤ (δ' - δ₄ / 2 - δ₄ / 2) * (ϱ - 1) := by
    have h2 : (((-2 : ℤ).natAbs : ℕ) : ℝ) = 2 := by norm_num
    rw [h2]
    linarith
  have hb : 0 < δ₄ / 2 := half_pos hδ₄
  have hTv : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ z : ι → ZMod n,
        ‖(euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ T) g z‖ ≤
          B₁ * layerScale L k Ω z ^ (2 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m := fun c hc g m hgc hgm z ↦ by
    have h := (hG c hc g m hgc hgm z).1
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply, hT,
      zpow_ofNat] using h
  have hTd : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ z : (ι → ZMod n) × ι,
        ‖(euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ T) g
            z‖ ≤
          B₁ * layerScale L k Ω z.1 ^ (1 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              z.1)) * m := fun c hc g m hgc hgm z ↦ by
    have h := (hG c hc g m hgc hgm z.1).2 z.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, hT, _root_.zpow_one, Prod.mk.eta] using h
  have hv := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1
    (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ T) (fun z ↦ z) hB₁ hTv (-2) hb.le hb hrate hcond
    c₀ (Function.extend Subtype.val ((averageOn S L k Ω Q)ᴴ *ᵥ
      ((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ (averageOn S L k Ω Q *ᵥ
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ fun q ↦ f q.1)))) 0) hA hF x
  have hd := fun μ : ι ↦ norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1
    (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ T)
    Prod.fst hB₁ hTd (-2) hb.le hb hrate hcond c₀ (Function.extend Subtype.val
      ((averageOn S L k Ω Q)ᴴ *ᵥ ((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ
        (averageOn S L k Ω Q *ᵥ ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          fun q ↦ f q.1)))) 0) hA hF (x, μ)
  have e : Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) =
      Real.exp ((2 * (δ₄ / 2) + δ₄ / 2) * Fintype.card ι) *
        Real.exp (2 * δ' * Fintype.card ι) * Real.exp (δ₄ / 2 * Fintype.card ι) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hn2 : (-2 : ℤ).natAbs = 2 := rfl
  have hz0 : (-2 : ℤ) + 2 = 0 := by norm_num
  have hz1 : (-2 : ℤ) + 1 = -1 := by norm_num
  rw [extend_one_sub_multiscaleLandauProjection_mulVec_eq_dirichletSolution, ← hT]
  refine ⟨hv.trans_eq ?_, fun μ ↦ (hd μ).trans_eq ?_⟩
  · rw [hn2, hz0, _root_.zpow_zero, e]
    ring
  · dsimp only
    rw [hn2, hz1, e]
    ring

/-- **`P_S = 1 - R_S` in weighted sup norms with Dirichlet conditions** (the form of
`norm_one_sub_multiscaleLandauProjection_zpow_le` on `S`, CMP 99 (3.25) on `Ω₀ = S`, p. 417):
under the Dirichlet cell bounds of `G′_S` and `D_U G′_S` and the entry decay of `K_S⁻¹` of
`norm_euclideanField_extend_one_sub_multiscaleLandauProjection_cell_le`, for every integer `p`
with `|p| log L ≤ (δ₄/4)(ϱ - 1)`, every rate `0 ≤ λ ≤ δ₄/8` and every source with
`‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}`: `‖(P_S s)(x)‖ ≤ C A ℓ(x)^p e^{-λ D(x, c₀)}` and
`‖(D_U P_S s)(x, μ)‖ ≤ C A ℓ(x)^{p-1} e^{-λ D(x, c₀)}`, `P_S s` extended by zero, with the
constant `C` of the torus. -/
theorem norm_euclideanField_extend_one_sub_multiscaleLandauProjection_zpow_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (S : Finset (ι → ZMod n)) {B₁ δ' B₃ δ₃ δ₄ : ℝ} (hB₁ : 0 ≤ B₁) (hδ' : 0 < δ') (hB₃ : 0 ≤ B₃)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField (dirichletSolution S L k Ω U Q a f) x‖ ≤
          B₁ * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ dirichletSolution S L k Ω U Q a f)
          (x, μ)‖ ≤
        B₁ * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀)
    (hK : ∀ i j : CornerIndex L k Ω S κ, ‖(cornerGreenSq S L k Ω U Q a)⁻¹ i j‖ *
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
          B₃ * Real.exp (-(δ₃ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)))
    (hδ₄ : 0 < δ₄) (hδ₄a : δ₄ ≤ δ₃ - Fintype.card ι * (Real.log L / (ϱ - 1)))
    (hδ₄b : δ₄ ≤ δ') (hq : 2 * Real.log L ≤ (δ' - δ₄) * (ϱ - 1))
    (hcond : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 2 / 2 * (ϱ - 1))
    (p : ℤ) (hpX : (p.natAbs : ℝ) * Real.log L ≤ δ₄ / 4 * (ϱ - 1))
    (hsumF : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 8 / 2 * (ϱ - 1))
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ δ₄ / 8) (c₀ : ι → ZMod n)
    (s : (ι → ZMod n) × κ → ℂ) {A : ℝ}
    (hs : ∀ y, ‖euclideanField s y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (x : ι → ZMod n) :
    ‖euclideanField (Function.extend Subtype.val
        ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ fun y ↦ s y.1) 0) x‖ ≤
      B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 * (L : ℝ) ^ (Fintype.card ι + 2) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
          Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
            Real.exp ((2 * (δ₄ / 8) + δ₄ / 8) * Fintype.card ι) *
              layerSumConst (Fintype.card ι) L (δ₄ / 8) * A * layerScale L k Ω x ^ p *
                Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
    ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ Function.extend Subtype.val
        ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ fun y ↦ s y.1) 0) (x, μ)‖ ≤
      B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 * (L : ℝ) ^ (Fintype.card ι + 2) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
          Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
            Real.exp ((2 * (δ₄ / 8) + δ₄ / 8) * Fintype.card ι) *
              layerSumConst (Fintype.card ι) L (δ₄ / 8) * A * layerScale L k Ω x ^ (p - 1) *
                Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hS₂ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2) := layerSumConst_nonneg _ _ _
  have hS₈ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 8) := layerSumConst_nonneg _ _ _
  have hCP : 0 ≤ B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 * (L : ℝ) ^ (Fintype.card ι + 2) *
      layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
        Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) := by positivity
  have hD := fun (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ) (hgc : ∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c)
      (hgm : ∀ y, ‖euclideanField g y‖ ≤ m) (y : ι → ZMod n) ↦
    norm_euclideanField_extend_one_sub_multiscaleLandauProjection_cell_le hgeom hsep hϱ1 hsupp
      hent S hB₁ hδ' hB₃ hG hK hδ₄ hδ₄a hδ₄b hq hcond hc g m hgc hgm y
  obtain ⟨T, hT⟩ : ∃ T : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] ((ι → ZMod n) × κ → ℂ),
      ∀ g, T g = Function.extend
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ)
        ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ fun y ↦ g y.1) 0 :=
    ⟨Function.ExtendByZero.linearMap ℂ ℂ
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) ∘ₗ
      (1 - multiscaleLandauProjection S L k Ω U Q a).mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ),
      fun g ↦ rfl⟩
  have hδ₄2 : 0 ≤ δ₄ / 2 := by positivity
  have hTP : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField g y‖ ≤ m) →
      ∀ z, ‖(euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ T) g z‖ ≤
        B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 *
          (L : ℝ) ^ (Fintype.card ι + 2) * layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
            Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) * layerScale L k Ω z ^ (0 : ℤ) *
              Real.exp (-(δ₄ / 2 * infLayerDist L k Ω (cellSites L k Ω c)
                (cellSites_nonempty hc) z)) * m := fun c hc g m hgc hgm z ↦ by
    have h := (hD c hc g m hgc hgm z).1
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hgm z)
    have hexp : Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω z c)) ≤
        Real.exp (-(δ₄ / 2 * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
        (infLayerDist_cellSites_le hc z) hδ₄2))
    simp only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply, hT]
    rw [_root_.zpow_zero, mul_one]
    exact h.trans ((mul_le_mul_of_nonneg_left hexp (mul_nonneg hCP hm0)).trans_eq (by ring))
  have hTD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField g y‖ ≤ m) →
      ∀ z : (ι → ZMod n) × ι, ‖(euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ
          (torusDiffMatrix U).mulVecLin ∘ₗ T) g z‖ ≤ B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 *
        (L : ℝ) ^ (Fintype.card ι + 2) * layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
          Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) * layerScale L k Ω z.1 ^ (-1 : ℤ) *
            Real.exp (-(δ₄ / 2 * infLayerDist L k Ω (cellSites L k Ω c)
              (cellSites_nonempty hc) z.1)) * m := fun c hc g m hgc hgm z ↦ by
    have h := (hD c hc g m hgc hgm z.1).2 z.2
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hgm z.1)
    have hℓ : 0 ≤ layerScale L k Ω z.1 ^ (-1 : ℤ) := zpow_nonneg (layerScale_pos hL0 _).le _
    have hexp : Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω z.1 c)) ≤
        Real.exp (-(δ₄ / 2 * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
          z.1)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
        (infLayerDist_cellSites_le hc z.1) hδ₄2))
    simp only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, hT]
    exact h.trans
      ((mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg hCP hm0) hℓ)).trans_eq (by ring))
  have hA : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hs c₀)
    rw [mul_assoc] at h
    exact nonneg_of_mul_nonneg_left h
      (mul_pos (_root_.zpow_pos (layerScale_pos hL0 c₀) _) (Real.exp_pos _))
  have hb8 : 0 < δ₄ / 8 := by positivity
  have hX : 0 ≤ ϱ - 1 := by linarith
  have hrateF : (p.natAbs : ℝ) * Real.log L ≤ (δ₄ / 2 - lam - δ₄ / 8) * (ϱ - 1) :=
    hpX.trans (mul_le_mul_of_nonneg_right (by linarith) hX)
  have hv := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1
    (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ T) (fun z ↦ z) hCP hTP p hlam hb8 hrateF hsumF
    c₀ s hA hs x
  have hg := fun μ : ι ↦ norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1
    (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ T)
    Prod.fst hCP hTD p hlam hb8 hrateF hsumF c₀ s hA hs (x, μ)
  have hexpl : Real.exp ((2 * lam + δ₄ / 8) * Fintype.card ι) ≤
      Real.exp ((2 * (δ₄ / 8) + δ₄ / 8) * Fintype.card ι) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hd)
  have hℓx := layerScale_pos (k := k) (Ω := Ω) hL0 x
  rw [← hT s]
  refine ⟨hv.trans ?_, fun μ ↦ (hg μ).trans ?_⟩
  · rw [add_zero]
    gcongr
  · dsimp only
    rw [← sub_eq_add_neg]
    gcongr

section Plaquette

variable (ι κ) in
/-- **The Dirichlet cell bounds of `G′_S` under plaquette smallness** (the form of
`exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette` with Dirichlet conditions on `Sᶜ`,
CMP 99 (3.42) and Corollaries 3.5–3.6 on `Ω₀ = S`): for every `L ≥ 2`, `a > 0` and `γ > 0` there
are `B`, `δ' > 0`, `ϱ₀`, `δ₀ > 0`, `ε₁ > 0` and `ν₀` such that on every torus with `n ≥ ν₀ L^k`,
geometry separated by `ϱ₀`, `S` whose complement is `ϱ₀`-far from `Ω₁`, averaging kernel within
`δ ≤ δ₀` of the axial cell sum with cell lower bound `γ` and field with `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²`,
`ε ≤ ε₁`, every source `f` on the cell of a corner `c` with `‖f‖ ≤ m₀` (not necessarily supported
in `S`: `G′_S` reads `f` on `S` only) has `‖(G′_S f)(x)‖ ≤ B ℓ(x)² e^{-δ' ρ(x)} m₀` and
`‖(D_U G′_S f)(x, μ)‖ ≤ B ℓ(x) e^{-δ' ρ(x)} m₀`. Proof:
`exists_norm_dirichletSolution_cellKernel_le` with the local gauges of
`exists_local_gauge_of_norm_plaquette_le`. -/
theorem exists_norm_dirichletSolution_cellKernel_le_of_plaquette [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B δ' ϱ₀ δ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 ≤ B ∧ 0 < δ' ∧ 0 < δ₀ ∧ 0 < ε₁ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω → ν₀ * L ^ k ≤ n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (δ : ℝ), IsAveragingKernel o L k Ω U M δ → 0 ≤ δ → δ ≤ δ₀ →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField f y‖ ≤ m₀) →
      ∀ x : ι → ZMod n,
      ‖euclideanField (dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a f) x‖ ≤
          B * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a f) (x, μ)‖ ≤
        B * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  classical
  obtain ⟨B, δ', ϱ₀, α₀, hB, hδ', hα₀, hmain⟩ :=
    exists_norm_dirichletSolution_cellKernel_le ι κ hL ha hγ
  obtain ⟨ε₂, hε₂, C, hC, ϱ₁, ν₁, hloc⟩ := exists_local_gauge_of_norm_plaquette_le ι
    (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (by omega : 1 ≤ L)
    (3 * comparisonRadius (Fintype.card ι) L)
  refine ⟨B, δ', max ϱ₀ ϱ₁, α₀ / 2, min ε₂ (α₀ / (2 * (C + 1))), ν₁, hB, hδ', by positivity,
    by positivity, fun n _ k Ω hgeom hn hsep S hS o ho ho' U M δ hM hδ hδ₀ hQ ε hε0 hε hU c hc
      f m₀ hfc hm x ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ max ϱ₀ ϱ₁) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hCε : C * ε ≤ α₀ / 2 := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (C + 1))).1
      (hε.trans (min_le_right _ _))
    nlinarith only [h1, hε0]
  have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm c)
  have hfS : dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a f =
      dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a
        (fun q ↦ if q.1 ∈ S then f q else 0) := by
    have he : (fun p : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ f p.1) =
        fun p : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
          (fun q : (ι → ZMod n) × κ ↦ if q.1 ∈ S then f q else 0) p.1 :=
      funext fun p ↦ (ite_eq_left p.2).symm
    rw [dirichletSolution, dirichletSolution, he]
  have hfc' : ∀ y, (fun q : (ι → ZMod n) × κ ↦ if q.1 ∈ S then f q else 0) y ≠ 0 →
      layerCorner L k Ω y.1 = c := fun y hy ↦ by
    by_cases h : y.1 ∈ S
    · exact hfc y (by simpa only [ite_eq_left h] using hy)
    · exact absurd (ite_eq_right h) hy
  have hfS' : ∀ y, (fun q : (ι → ZMod n) × κ ↦ if q.1 ∈ S then f q else 0) y ≠ 0 → y.1 ∈ S :=
    fun y hy ↦ by
      by_contra h
      exact hy (ite_eq_right h)
  have hm' : ∀ y, ‖euclideanField (fun q : (ι → ZMod n) × κ ↦ if q.1 ∈ S then f q else 0) y‖ ≤
      m₀ := fun y ↦ by
    by_cases h : y ∈ S
    · have he : euclideanField (fun q : (ι → ZMod n) × κ ↦ if q.1 ∈ S then f q else 0) y =
          euclideanField f y := by
        ext i
        simp [euclideanField, h]
      rw [he]
      exact hm y
    · have he : euclideanField (fun q : (ι → ZMod n) × κ ↦ if q.1 ∈ S then f q else 0) y =
          0 := by
        ext i
        simp [euclideanField, h]
      rw [he, norm_zero]
      exact hm0
  rw [hfS]
  exact hmain n k Ω hgeom (hsep' (le_max_left _ _)) S
    (fun x hx y hy ↦ (le_max_left ϱ₀ ϱ₁).trans_lt (hS x hx y hy)) o ho ho' U M δ hM hδ hQ
    (C * ε) (by positivity) (by linarith only [hCε, hδ₀])
    (fun x _ ↦ hloc n k Ω hgeom.nested (hsep' (le_max_right _ _)) hn U ε hε0
      (hε.trans (min_le_left _ _)) hU x) c hc _ m₀ hfc' hfS' hm' x

end Plaquette

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **`P_S = 1 - R_S` in weighted sup norms with Dirichlet conditions, at every uniformly averaging
frame family** (the form of
`IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le` on a domain `S`,
CMP 99 (3.25) on `Ω₀ = S` with Dirichlet conditions, p. 417): the same constants serve every `S`
whose complement is `ϱ₀`-far from `Ω₁`; `P_S s` is extended by zero. Inputs:
`Multiscale.exists_norm_dirichletSolution_cellKernel_le_of_plaquette`,
`IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq` on `S` (a union of cells,
since `Ω₁ ⊆ S`) and
`Multiscale.norm_euclideanField_extend_one_sub_multiscaleLandauProjection_zpow_le`. -/
theorem IsUniformAveragingFrame.exists_norm_extend_one_sub_multiscaleLandauProjection_zpow_le
    [NeZero L] {φ : G →* unitary B}
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField (Function.extend Subtype.val
          ((1 - multiscaleLandauProjection S L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a) *ᵥ
              fun y ↦ s y.1) 0) x‖ ≤
        C * A * layerScale L k Ω x ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          Function.extend Subtype.val
            ((1 - multiscaleLandauProjection S L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a) *ᵥ
                fun y ↦ s y.1) 0) (x, μ)‖ ≤
        C * A * layerScale L k Ω x ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  classical
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₀, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_dirichletSolution_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨B₃, β, ϱ₃, ε₃, hB₃, hβ, hε₃, hK⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨ϱ₀, hϱϱ₀, hϱ₁ϱ₀, hϱ₃ϱ₀, hϱ₀1, hδ₄a, hq, hcond, hpX, hsumF⟩ :=
    exists_separation_le_of_rates (Fintype.card ι) (by omega : 1 ≤ L) hβ hδ' p ϱ ϱ₁ ϱ₃
  have hL0 : 0 < L := by omega
  set δ₄ := min (β / 2) (δ' / 2) with hδ₄def
  have hδ₄ : 0 < δ₄ := lt_min (half_pos hβ) (half_pos hδ')
  have hδ₄b : δ₄ ≤ δ' := (min_le_right _ _).trans (half_le_self hδ'.le)
  have hS₂ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2) := layerSumConst_nonneg _ _ _
  have hS₈ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 8) := layerSumConst_nonneg _ _ _
  refine ⟨B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 * (L : ℝ) ^ (Fintype.card ι + 2) *
      layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
        Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
          Real.exp ((2 * (δ₄ / 8) + δ₄ / 8) * Fintype.card ι) *
            layerSumConst (Fintype.card ι) L (δ₄ / 8), δ₄ / 8, ϱ₀,
      min (min ε₁ ε₃) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), ν₀, by positivity,
      by positivity, by positivity, fun N K _ k Ω hgeom hkK hM₀ hν hsep S hS o ho ho' F hF U ε
        hε hεε hU lam hlam hlamle c₀ s A hs x ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hεa : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε ≤ ε₃ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : Cρ * ε ≤ ε₁' :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεd : C₀ * ε ≤ δ₀ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hMk, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀ (hsep' hϱϱ₀) o ho ho' F hF U ε hε hεa hU
  have hνk : ν₀ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc ν₀ * L ^ k ≤ N * L ^ K := Nat.mul_le_mul hν (Nat.pow_le_pow_right hL0 hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) pl =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U pl)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he]
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ := hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hU pl) hCρ
      _ = Cρ * ε / layerScale L k Ω pl.site ^ 2 := by ring
  have hΩS : Ω 1 ⊆ S := fun y hy ↦ by
    by_contra h
    have h0 := hS y h y hy
    rw [SimpleGraph.dist_self, Nat.cast_zero] at h0
    linarith
  have hSc : ∀ x, layerCorner L k Ω x ∈ S → x ∈ S := fun x hx ↦
    (mem_iff_layerCorner_mem_of_subset hgeom hΩS x).2 hx
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) S
    (fun x hx y hy ↦ hϱ₁ϱ₀.trans_lt (hS x hx y hy)) o ho ho' (fun l ↦ ρ (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  have hKS := (hK N K k Ω hgeom hkK hM₀ (hsep' hϱ₃ϱ₀) o ho ho' F hF U ε hε hεb hU S hSc).2
  exact norm_euclideanField_extend_one_sub_multiscaleLandauProjection_zpow_le hgeom hsep hϱ₀1
    hQ.supp hQ.norm_apply_le S hB₁ hδ' hB₃ hG hKS hδ₄ hδ₄a hδ₄b hq hcond p hpX hsumF hlam hlamle
    c₀ s hs x

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.extend_one_sub_multiscaleLandauProjection_mulVec_eq_dirichletSolution'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.extend_one_sub_multiscaleLandauProjection_mulVec_eq_dirichletSolution

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_one_sub_multiscaleLandauProjection_cell_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_one_sub_multiscaleLandauProjection_cell_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_one_sub_multiscaleLandauProjection_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_one_sub_multiscaleLandauProjection_zpow_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_dirichletSolution_cellKernel_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_dirichletSolution_cellKernel_le_of_plaquette

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_extend_one_sub_multiscaleLandauProjection_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_extend_one_sub_multiscaleLandauProjection_zpow_le
