/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletPointwise

/-!
# Transfer of cell bounds from the torus to a Dirichlet compression

T. Bałaban, CMP 99 (1985), 389, p. 394: the operators are taken on `Ω₀ ⊇ Ω₁` with Dirichlet
conditions on `Ω₀ᶜ`. When the operator of `Ω₀` is the compression of an operator `K` of the torus,
its inverse, extended by zero, is `K⁻¹` minus the Schur correction through the complementary
covariance `F` (`Matrix.extend_inv_submatrix_eq_sub`). A pointwise or difference bound of `K⁻¹` on
sources in one cell, with the decay of `F⁻¹`, gives the same bound for the compression.

* `norm_addMonoidHom_extend_inv_submatrix_mulVec_le_of_bounds`: the transfer for every matrix `K`
  and every additive readout (values, covariant differences).
-/

@[expose] public section

open Finset Matrix

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {L : ℕ} [NeZero L]

omit [NeZero L] in
open scoped Classical in
/-- **Transfer of the cell bounds of a torus inverse to a Dirichlet compression** (the reduction of
`norm_inv_multiscaleOneFormOperator_one_dirichlet_cell_le_of_bounds` for every matrix `K` on the
`1`-forms of the torus and every additive readout `R`): if `K_S⁻¹` satisfies the Schur identity
with the complementary covariance `F` on the bonds outside `S ⊇ Ω₁`, the blocks of `F⁻¹` decay at
the rate `r` with constant `2 C`, and the values of `K⁻¹` and the readouts `R ∘ K⁻¹` on sources in
one cell decay at the rate `σ`, then `R` of the zero extension of `K_S⁻¹ f` decays at every
`w < min σ r` with the coefficient `H₀ + H₀² B_H κ_{σ-w}`. -/
theorem norm_addMonoidHom_extend_inv_submatrix_mulVec_le_of_bounds
    {n : ℕ} [NeZero n] {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hgeom : IsMultiscaleGeometry L k Ω) (S : Finset (ι → ZMod n)) (hS : Ω 1 ⊆ S)
    {ϱ₀ H₀ C σ r w : ℝ} (hρ0 : 1 < ϱ₀) (hH₀ : 0 ≤ H₀) (hC : 0 ≤ C)
    (hw : 0 < w) (hwσ : w < σ) (hwr : w < r)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ₀ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hcountσ : 2 * Fintype.card ι * Real.log L ≤ (σ - w) / 2 * (ϱ₀ - 1))
    (hcountr : 2 * Fintype.card ι * Real.log L ≤ (r - w) / 2 * (ϱ₀ - 1))
    (K : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ)
    (K_S : Matrix (BondOn S κ) (BondOn S κ) ℂ) :
    let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
    let O := {z : BondOn (univ : Finset (ι → ZMod n)) κ // z ∉ Set.range e}
    let F := K⁻¹.submatrix (Subtype.val : O → BondOn univ κ) Subtype.val
    let p : O → (ι → ZMod n) × ι := fun z ↦ z.1.1.1
    let D := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
    let B_H := 2 * C * Fintype.card ι * layerSumConst (Fintype.card ι) L (r - w)
    let H_D := H₀ + H₀ ^ 2 * B_H * layerSumConst (Fintype.card ι) L (σ - w)
    (∀ c, layerCorner L k Ω c = c → ∀ f : BondOn univ κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
      ∀ M : ℝ, (∀ b, ‖euclideanField (fun z ↦ f ⟨z, Or.inl (mem_univ _)⟩) b‖ ≤ M) →
      ∀ x ν, ‖euclideanField (fun z ↦ (K⁻¹ *ᵥ f) ⟨z, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        H₀ * layerScale L k Ω x ^ 2 * Real.exp (-(σ * D (layerCorner L k Ω x) c)) * M) →
    (∀ b b', blockNorm p p F⁻¹ b b' ≤ 2 * C * Real.exp (-(r * D b.1 b'.1))) →
    (fun x y ↦ Function.extend e (fun z ↦ K_S⁻¹ z y) 0 x) =
      K⁻¹.submatrix id e - K⁻¹.submatrix id (Subtype.val : O → BondOn univ κ) * F⁻¹ *
        K⁻¹.submatrix (Subtype.val : O → BondOn univ κ) e →
    ∀ (R : (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) →+ EuclideanSpace ℂ κ)
      (a : ι → ZMod n) (ω : ℝ), 0 ≤ ω →
    (∀ c, layerCorner L k Ω c = c → ∀ f : BondOn univ κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
      ∀ M : ℝ, (∀ b, ‖euclideanField (fun z ↦ f ⟨z, Or.inl (mem_univ _)⟩) b‖ ≤ M) →
      ‖R (euclideanField (fun z ↦ (K⁻¹ *ᵥ f) ⟨z, Or.inl (mem_univ _)⟩))‖ ≤
        H₀ * ω * Real.exp (-(σ * D a c)) * M) →
    ∀ c, layerCorner L k Ω c = c → ∀ f : BondOn S κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
    ∀ M : ℝ, (∀ b, ‖euclideanField (fun z ↦
      Function.extend e f 0 ⟨z, Or.inl (mem_univ _)⟩) b‖ ≤ M) →
    ‖R (euclideanField (fun z ↦ Function.extend e (K_S⁻¹ *ᵥ f) 0 ⟨z, Or.inl (mem_univ _)⟩))‖ ≤
      H_D * ω * Real.exp (-(w * D a c)) * M := by
  dsimp only
  let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
  have he : Function.Injective e := by
    intro b b' h
    apply Subtype.ext
    exact congrArg (fun z : BondOn univ κ ↦ z.1) h
  let O := {z : BondOn (univ : Finset (ι → ZMod n)) κ // z ∉ Set.range e}
  let p : O → (ι → ZMod n) × ι := fun z ↦ z.1.1.1
  let j : O → (((ι → ZMod n) × ι) × κ) := fun z ↦ z.1.1
  let F : Matrix O O ℂ := K⁻¹.submatrix Subtype.val Subtype.val
  let B_H := 2 * C * Fintype.card ι * layerSumConst (Fintype.card ι) L (r - w)
  let D := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
  have hD0 (y z : ι → ZMod n) : 0 ≤ D y z := layerDist_nonneg (Nat.cast_nonneg L) y z
  intro hval hpoint hSchur R a ω hω hR c hc f hf M hM
  have hcorner (z : O) : layerCorner L k Ω (p z).1 = (p z).1 := by
    have hx : (p z).1 ∉ S := fun hz ↦
      z.2 ⟨⟨z.1.1, Or.inl hz⟩, Subtype.ext rfl⟩
    have hz : layer k Ω (p z).1 = 0 := by
      by_contra h
      exact hx (hS (mem_of_le_layer hgeom.nested (by omega) (by omega)))
    change blockCorner L (layer k Ω (p z).1) (p z).1 = (p z).1
    rw [hz]
    funext μ
    simp only [blockCorner, pow_zero, Nat.div_one, mul_one, ZMod.natCast_zmod_val]
  have hBH : 0 ≤ B_H := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hC) (Nat.cast_nonneg _))
    (layerSumConst_nonneg _ _ _)
  have hH : (blockSchurNorm (expWeight w fun b b' : (ι → ZMod n) × ι ↦
      D b.1 b'.1) p p F⁻¹ : ℝ) ≤ B_H :=
    blockSchurNorm_expWeight_bond_layerDist_le (m := O) (m' := O)
      (A := F⁻¹) (p := p) (q := p) hgeom hρ0 hsep
      (sub_pos.2 hwr) le_rfl hcountr (mul_nonneg (by norm_num) hC) hcorner hcorner
      (fun b b' _ _ ↦ hpoint b b')
  let fT := Function.extend e f 0
  have hfT : ∀ i, fT i ≠ 0 → layerCorner L k Ω i.1.1.1 = c := by
    intro i hi
    by_cases h : i ∈ Set.range e
    · obtain ⟨z, rfl⟩ := h
      exact hf z (by simpa only [fT, he.extend_apply] using hi)
    · exact (hi (Function.extend_apply' _ _ _ h)).elim
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (0, Classical.choice ‹Nonempty ι›))
  let g := fun z ↦ (K⁻¹ *ᵥ fT) ⟨z, Or.inl (mem_univ _)⟩
  have hrate (y z : ι → ZMod n) :
      Real.exp (-(σ * D y z)) ≤ Real.exp (-(w * D y z)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hwσ.le (hD0 y z)))
  have hg (b : (ι → ZMod n) × ι) : ‖euclideanField g b‖ ≤
      H₀ * layerScale L k Ω b.1 ^ 2 *
        Real.exp (-(w * D (layerCorner L k Ω b.1) c)) * M :=
    (hval c hc fT hfT M hM b.1 b.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hrate _ _) (mul_nonneg hH₀ (sq_nonneg _))) hM0)
  obtain ⟨hsupp, hv⟩ := norm_euclideanField_extend_omitted_mulVec_le hgeom hS c hw.le hH₀
    hM0 g hg F⁻¹ hH
  let v := euclideanField (Function.extend j (F⁻¹ *ᵥ (g ∘ j)) 0)
  let P : (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) →+
      (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) :=
    { toFun v := euclideanField (fun z ↦
        (K⁻¹ *ᵥ fun b ↦ v b.1.1 b.1.2) ⟨z, Or.inl (mem_univ _)⟩)
      map_zero' := by ext b i; exact congrFun (mulVec_zero K⁻¹) ⟨(b, i), Or.inl (mem_univ _)⟩
      map_add' v v' := by
        ext b i
        exact congrFun (mulVec_add K⁻¹ (fun b ↦ v b.1.1 b.1.2)
          (fun b ↦ v' b.1.1 b.1.2)) ⟨(b, i), Or.inl (mem_univ _)⟩ }
  have hact := congrArg (fun A ↦ A *ᵥ f) hSchur
  rw [extend_mulVec e he, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    submatrix_id_mulVec_eq_mulVec_extend he,
    submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective,
    submatrix_mulVec_eq_mulVec_extend he] at hact
  let hO := F⁻¹ *ᵥ (g ∘ j)
  have hj : Function.Injective j := fun z z' h ↦ Subtype.ext (Subtype.ext h)
  have hev (z : (((ι → ZMod n) × ι) × κ)) : Function.extend j hO 0 z =
      Function.extend (Subtype.val : O → BondOn univ κ) hO 0
        ⟨z, Or.inl (mem_univ _)⟩ := by
    by_cases hz : (⟨z, Or.inl (mem_univ _)⟩ : BondOn univ κ) ∈
        Set.range (Subtype.val : O → BondOn univ κ)
    · obtain ⟨u, hu⟩ := hz
      have hz' : j u = z := congrArg Subtype.val hu
      rw [← hz', hj.extend_apply]
      exact (Subtype.val_injective.extend_apply hO 0 u).symm
    · have hz' : z ∉ Set.range j := by
        rintro ⟨u, hu⟩
        exact hz ⟨u, Subtype.ext hu⟩
      rw [Function.extend_apply' _ _ _ hz, Function.extend_apply' _ _ _ hz']
      rfl
  have hvraw : (fun b : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v b.1.1 b.1.2) =
      Function.extend (Subtype.val : O → BondOn univ κ) hO 0 := by
    ext b
    exact hev b.1
  let u := euclideanField (fun z ↦
    Function.extend e (K_S⁻¹ *ᵥ f) 0 ⟨z, Or.inl (mem_univ _)⟩)
  have hu : u = euclideanField g - P v := by
    ext b i
    change Function.extend e (K_S⁻¹ *ᵥ f) 0 ⟨(b, i), Or.inl (mem_univ _)⟩ =
      (K⁻¹ *ᵥ fT) ⟨(b, i), Or.inl (mem_univ _)⟩ -
        (K⁻¹ *ᵥ (fun b ↦ v b.1.1 b.1.2)) ⟨(b, i), Or.inl (mem_univ _)⟩
    rw [hvraw]
    exact congrFun hact ⟨(b, i), Or.inl (mem_univ _)⟩
  have hbase : ‖R (euclideanField g)‖ ≤ H₀ * ω * Real.exp (-(σ * D a c)) * M :=
    hR c hc fT hfT M hM
  have hcell : ∀ z, layerCorner L k Ω z = z →
      ∀ (v' : ((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) (m : ℝ),
      (∀ b, v' b ≠ 0 → layerCorner L k Ω b.1 = z) → (∀ b, ‖v' b‖ ≤ m) →
      ‖R (P v')‖ ≤ H₀ * ω * Real.exp (-(σ * D a z)) * m :=
    fun z hz v' m hv' hm ↦ hR z hz (fun b ↦ v' b.1.1 b.1.2)
      (fun b hb ↦ hv' b.1.1 (fun h ↦ hb
        (congrArg (fun v : EuclideanSpace ℂ κ ↦ v b.1.2) h))) m hm
  have hb := hbase.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hrate _ _) (mul_nonneg hH₀ hω)) hM0)
  have hv' := norm_apply_layerZero_source_le hgeom hρ0 hsep (R.comp P)
    a c hH₀ hω (mul_nonneg hBH hH₀) hM0 hw.le (sub_pos.2 hwσ)
    hcountσ hcell v hsupp hv
  change ‖R u‖ ≤ (H₀ + H₀ ^ 2 * B_H * layerSumConst (Fintype.card ι) L (σ - w)) * ω *
    Real.exp (-(w * D a c)) * M
  rw [hu, map_sub]
  exact (norm_sub_le _ _).trans ((add_le_add hb hv').trans_eq (by ring))

open scoped ComplexOrder in
/-- `Matrix.extend_inv_submatrix_eq_sub` for a positive definite matrix: the inverse of a principal
compression, extended by zero, is the full inverse minus its complementary Schur correction. -/
theorem _root_.Matrix.extend_inv_submatrix_eq_sub_of_posDef {ι' κ' : Type*} [Fintype ι']
    [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] {K : Matrix ι' ι' ℂ} (hK : K.PosDef)
    (e : κ' → ι') [dec : DecidablePred (fun x ↦ x ∈ Set.range e)] (he : Function.Injective e) :
    (fun x y ↦ Function.extend e (fun z ↦ (K.submatrix e e)⁻¹ z y) 0 x) =
      K⁻¹.submatrix id e -
        K⁻¹.submatrix id (Subtype.val : {x // x ∉ Set.range e} → ι') *
          (K⁻¹.submatrix (Subtype.val : {x // x ∉ Set.range e} → ι')
            (Subtype.val : {x // x ∉ Set.range e} → ι'))⁻¹ *
            K⁻¹.submatrix (Subtype.val : {x // x ∉ Set.range e} → ι') e :=
  Matrix.extend_inv_submatrix_eq_sub e he hK.isUnit
    (hK.inv.submatrix (e := (Subtype.val : {x // x ∉ Set.range e} → ι'))
      Subtype.val_injective).isUnit

omit [NeZero L] in
open scoped Classical ComplexOrder in
/-- **Transfer of the cell bounds of a positive definite torus operator to a Dirichlet
compression**: if `K` is positive definite with `Re ⟨v, K v⟩ ≤ C₁ ‖v‖²` and the blocks of
`ℓ⁻¹ K⁻¹ ℓ⁻¹` decay at the rate `r` with constant `b₀`, the complementary covariance has the decay
of `blockNorm_inv_omittedCovariance_le_of_global` at the rate `t_H`, and the cell bounds of a
readout `R` of `K⁻¹` at the rate `σ` pass to the zero extension of `(K.submatrix e e)⁻¹` at every
`w < min σ t_H` with the coefficient `H₀ + H₀² B_H κ_{σ-w}`. -/
theorem norm_addMonoidHom_extend_inv_submatrix_mulVec_le_of_posDef
    {n : ℕ} [NeZero n] {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hgeom : IsMultiscaleGeometry L k Ω) (S : Finset (ι → ZMod n)) (hS : Ω 1 ⊆ S)
    {ϱ₀ H₀ C₁ b₀ σ r w : ℝ} (hρ0 : 1 < ϱ₀) (hH₀ : 0 ≤ H₀) (hC₁ : 0 < C₁) (hb₀ : 0 < b₀)
    (hr : 0 < r)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ₀ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hcount : 2 * Fintype.card ι * Real.log L ≤ r / 2 / 2 * (ϱ₀ - 1))
    (K : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ) (hK : K.PosDef)
    (hle : ∀ v, RCLike.re (star v ⬝ᵥ (K *ᵥ v)) ≤ C₁ * RCLike.re (star v ⬝ᵥ v))
    (hglobal : ∀ y z, layerCorner L k Ω y = y → layerCorner L k Ω z = z →
      blockNorm
        (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * K⁻¹ *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
        b₀ * Real.exp (-(r * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω y z))) :
    let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
    let D := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
    let t_H := min (r / 2 / 2) (Real.exp 1 * (r / 2) /
      (4 * C₁ * (b₀ * Fintype.card ι * layerSumConst (Fintype.card ι) L (r / 2))))
    let B_H := 2 * C₁ * Fintype.card ι * layerSumConst (Fintype.card ι) L (t_H - w)
    let H_D := H₀ + H₀ ^ 2 * B_H * layerSumConst (Fintype.card ι) L (σ - w)
    0 < t_H ∧ (0 < w → w < σ → w < t_H →
    2 * Fintype.card ι * Real.log L ≤ (σ - w) / 2 * (ϱ₀ - 1) →
    2 * Fintype.card ι * Real.log L ≤ (t_H - w) / 2 * (ϱ₀ - 1) →
    (∀ c, layerCorner L k Ω c = c → ∀ f : BondOn univ κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
      ∀ M : ℝ, (∀ b, ‖euclideanField (fun z ↦ f ⟨z, Or.inl (mem_univ _)⟩) b‖ ≤ M) →
      ∀ x ν, ‖euclideanField (fun z ↦ (K⁻¹ *ᵥ f) ⟨z, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        H₀ * layerScale L k Ω x ^ 2 * Real.exp (-(σ * D (layerCorner L k Ω x) c)) * M) →
    ∀ (R : (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) →+ EuclideanSpace ℂ κ)
      (a : ι → ZMod n) (ω : ℝ), 0 ≤ ω →
    (∀ c, layerCorner L k Ω c = c → ∀ f : BondOn univ κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
      ∀ M : ℝ, (∀ b, ‖euclideanField (fun z ↦ f ⟨z, Or.inl (mem_univ _)⟩) b‖ ≤ M) →
      ‖R (euclideanField (fun z ↦ (K⁻¹ *ᵥ f) ⟨z, Or.inl (mem_univ _)⟩))‖ ≤
        H₀ * ω * Real.exp (-(σ * D a c)) * M) →
    ∀ c, layerCorner L k Ω c = c → ∀ f : BondOn S κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
    ∀ M : ℝ, (∀ b, ‖euclideanField (fun z ↦
      Function.extend e f 0 ⟨z, Or.inl (mem_univ _)⟩) b‖ ≤ M) →
    ‖R (euclideanField (fun z ↦
      Function.extend e ((K.submatrix e e)⁻¹ *ᵥ f) 0 ⟨z, Or.inl (mem_univ _)⟩))‖ ≤
      H_D * ω * Real.exp (-(w * D a c)) * M) := by
  dsimp only
  let e : BondOn S κ → BondOn (univ : Finset (ι → ZMod n)) κ :=
    fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
  have he : Function.Injective e := by
    intro b b' h
    apply Subtype.ext
    exact congrArg (fun z : BondOn univ κ ↦ z.1) h
  have hlower := fun f ↦ Matrix.inv_mul_sum_norm_sq_le_re_inv_submatrix_mulVec hK hC₁ hle
    (Subtype.val : {x // x ∉ Set.range e} → BondOn univ κ) Subtype.val_injective f
  have hF := blockNorm_inv_omittedCovariance_le_of_global hgeom hS K hC₁ hb₀ hr hρ0 hsep hcount
    hlower hglobal
  refine ⟨hF.1, fun hw hwσ hwt hcσ hcr hval R a ω hω hR c hc f hf M hM ↦ ?_⟩
  have hSchur := Matrix.extend_inv_submatrix_eq_sub_of_posDef hK e (dec := Classical.decPred _) he
  exact norm_addMonoidHom_extend_inv_submatrix_mulVec_le_of_bounds hgeom S hS hρ0 hH₀ hC₁.le
    hw hwσ hwt hsep hcσ hcr K (K.submatrix e e) hval hF.2.1 (by convert hSchur) R a ω hω hR c hc
    f hf M hM

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_addMonoidHom_extend_inv_submatrix_mulVec_le_of_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_addMonoidHom_extend_inv_submatrix_mulVec_le_of_bounds

/-- info:
'LatticeGauge.Multiscale.norm_addMonoidHom_extend_inv_submatrix_mulVec_le_of_posDef'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_addMonoidHom_extend_inv_submatrix_mulVec_le_of_posDef

/-- info:
'Matrix.extend_inv_submatrix_eq_sub_of_posDef'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.extend_inv_submatrix_eq_sub_of_posDef
