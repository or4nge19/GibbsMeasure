/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleBlockGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenDual
public import GibbsMeasure.Model.LatticeGauge.LandauGauge

/-!
# Block bounds of the Landau gauge function and of its gradient

On the torus `(ℤ/n)^ι` with a multiscale geometry `Ω` and Dirichlet conditions outside a union
of cells `S` (`G' = (multiscaleOperatorOn S L k Ω U Q a)⁻¹`, the inverse of the compression to the
fields of `S`; T. Bałaban, CMP 99 (1985), 389, works on `Ω₀` with Dirichlet conditions, p. 417),
with the fields grouped into the cells of their sites and the bonds into the cells of their base
sites, this file proves block `ℓ²` bounds of

* `G' D*` and `D G' D*`, `D` the covariant differences read on the fields of `S`:
  `blockNorm_inv_multiscaleOperatorOn_conjTranspose_le`
  (`|G' D*|(y, z) ≤ c ℓ(y) e^{-ε D(y, z)}`) and
  `blockNorm_torusDiff_inv_multiscaleOperatorOn_conjTranspose_le`
  (`|D G' D*|(y, z) ≤ c₂ e^{-ε D(y, z)}`), the third and fifth inequalities of CMP 99 (3.46),
  p. 398, in block `ℓ²` norms, with the layer distance `D` and `ℓ = layerScale` in place of the
  print's `d(y, y')` and `L^j η`; they are read from the localized `L²` bounds
  `norm_star_dotProduct_inv_multiscaleOperatorOn_conjTranspose_mulVec_le` and
  `norm_star_dotProduct_torusDiff_inv_multiscaleOperatorOn_conjTranspose_mulVec_le` on fields
  supported in two cells;
* the block Schur norms at the rate `ν` of `ℓ⁻² G'`, `ℓ⁻² G' D* ℓ` and `ℓ⁻¹ D G' D* ℓ`
  (`blockSchurNorm_scale_inv_sq_inv_multiscaleOperatorOn_le`,
  `blockSchurNorm_scale_inv_sq_inv_multiscaleOperatorOn_conjTranspose_scale_le`,
  `blockSchurNorm_scale_inv_torusDiff_inv_multiscaleOperatorOn_conjTranspose_scale_le`), from the
  block bounds and the scale ratio `layerScale_mul_exp_neg_layerDist_le`;
* the Landau gauge function `V = G' R D*` (`multiscaleLandauGauge`, CMP 99 (3.21)–(3.25)) and
  its gradient `D V` in the normalised coordinates `R = 1 - Z J Z*`, `B = ℓ D Z`:
  `scale_inv_sq_multiscaleLandauGauge_scale_eq` (`ℓ⁻² V ℓ = ℓ⁻² G' D* ℓ - (ℓ⁻² G') Z J B*`) and
  `scale_inv_torusDiff_multiscaleLandauGauge_scale_eq`
  (`ℓ⁻¹ D V ℓ = ℓ⁻¹ D G' D* ℓ - (ℓ⁻¹ D G') Z J B*`);
* `exists_blockSchurNorm_scale_multiscaleLandauGauge_le`: `𝒩_ν(ℓ⁻² V ℓ) ≤ v₀` and
  `𝒩_ν(ℓ⁻¹ D V ℓ) ≤ s₀` for the covariant cell sum, with constants fixed before the rate, the
  separation, the volume, the depth, the domains, the field and `S`.

The averaging of the last statement is the covariant cell sum `layerCellSumMatrix`, another
object than the print's `Q(U)` of (3.15) and `Q'(U)` of (3.19), p. 393; the norms are block `ℓ²`
operator norms, not the norms of (3.42)–(3.45), (3.47), p. 398. The gradient `D V` is bounded as
one matrix through the second difference `D G' D*`, never as a difference times `V`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985),
  389–434, (3.21)–(3.25), p. 394, (3.46), p. 398.
-/

@[expose] public section

open Finset Matrix SimpleGraph
open scoped NNReal Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

/-- **The block Schur norm of `X - A Z J Bᴴ`**: for a symmetric submultiplicative weight,
`𝒩(X - A Z J Bᴴ) ≤ 𝒩(X) + 𝒩(A) 𝒩(Z) 𝒩(J) 𝒩(B)`. -/
theorem blockSchurNorm_sub_mul_mul_mul_conjTranspose_le {Y m₁ m₂ m₃ m₄ : Type*} [Fintype Y]
    [DecidableEq Y] [Fintype m₁] [Fintype m₂] [Fintype m₃] [Fintype m₄] [DecidableEq m₂]
    [DecidableEq m₃] [DecidableEq m₄] {w : Y → Y → ℝ≥0} (hw : ∀ i j k, w i k ≤ w i j * w j k)
    (hsymm : ∀ i j, w i j = w j i) (p₁ : m₁ → Y) (p₂ : m₂ → Y) (p₃ : m₃ → Y) (p₄ : m₄ → Y)
    (X : Matrix m₁ m₄ ℂ) (A : Matrix m₁ m₂ ℂ) (Z : Matrix m₂ m₃ ℂ) (J : Matrix m₃ m₃ ℂ)
    (B : Matrix m₄ m₃ ℂ) :
    blockSchurNorm w p₁ p₄ (X - A * Z * J * Bᴴ) ≤ blockSchurNorm w p₁ p₄ X +
      blockSchurNorm w p₁ p₂ A * blockSchurNorm w p₂ p₃ Z * blockSchurNorm w p₃ p₃ J *
        blockSchurNorm w p₄ p₃ B := by
  have hT : blockSchurNorm w p₃ p₄ Bᴴ = blockSchurNorm w p₄ p₃ B := by
    have h := l2_blockSchurNorm_conjTranspose (w := w) p₄ p₃ B
    rwa [show (fun y y' ↦ w y' y) = w from funext fun y ↦ funext fun y' ↦ hsymm y' y] at h
  refine (l2_blockSchurNorm_sub_le p₁ p₄ _ _).trans (add_le_add le_rfl ?_)
  calc blockSchurNorm w p₁ p₄ (A * Z * J * Bᴴ)
      ≤ blockSchurNorm w p₁ p₃ (A * Z * J) * blockSchurNorm w p₃ p₄ Bᴴ :=
        l2_blockSchurNorm_mul_le hw p₁ p₃ p₄ _ _
    _ ≤ blockSchurNorm w p₁ p₂ A * blockSchurNorm w p₂ p₃ Z * blockSchurNorm w p₃ p₃ J *
          blockSchurNorm w p₃ p₄ Bᴴ := by
        refine mul_le_mul_of_nonneg_right ?_ (zero_le)
        refine (l2_blockSchurNorm_mul_le hw p₁ p₃ p₃ _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (l2_blockSchurNorm_mul_le hw p₁ p₂ p₃ _ _) (zero_le)
    _ = blockSchurNorm w p₁ p₂ A * blockSchurNorm w p₂ p₃ Z * blockSchurNorm w p₃ p₃ J *
          blockSchurNorm w p₄ p₃ B := by rw [hT]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### The blocks of `G' D*` and `D G' D*` -/

/-- **The block norms of `G' D*` decay** (CMP 99 (3.46), third inequality, p. 398, in block `ℓ²`
norms): between the cells of the corners `y` (fields) and `z` (bonds),
`|G' D*|(y, z) ≤ √(2 (1 + 16 d m² ε² / γ)) (1 - s)⁻¹ e^{4 d ε} ℓ(y) γ^{-1/2} e^{-ε D(y, z)}`,
`m` the number of colours, `s = multiscaleError < 1`, `ε ≤ 1`, for every averaging of the cells
with lower bound `γ`. -/
theorem blockNorm_inv_multiscaleOperatorOn_conjTranspose_le (hgeom : IsMultiscaleGeometry L k Ω)
    (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ)
    (S : Finset (ι → ZMod n)) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {y z : ι → ZMod n} (hy : layerCorner L k Ω y = y) (hz : layerCorner L k Ω z = z) :
    blockNorm (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ) y z ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (layerScale L k Ω y / Real.sqrt γ) *
        Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  have hc0 : 0 ≤ Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
      Real.exp (4 * Fintype.card ι * ε) * (layerScale L k Ω y / Real.sqrt γ) *
      Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
    have := hℓ y
    positivity
  refine l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le hc0 fun g f hg hf ↦ ?_
  set F := univ.filter fun w ↦ layerCorner L k Ω w = y
  have hF : F.Nonempty := ⟨y, mem_filter.2 ⟨mem_univ _, hy⟩⟩
  have hg' : ∀ x, g x ≠ 0 → x.1.1 ∈ F := fun x hx ↦ mem_filter.2 ⟨mem_univ _, hg x hx⟩
  have hf' : ∀ b, f b ≠ 0 → ε * (layerDist 𝕋 (L : ℝ) k Ω y z - 4 * Fintype.card ι) ≤
      ε * infLayerDist L k Ω F hF b.1.1 := fun b hb ↦ by
    refine mul_le_mul_of_nonneg_left ?_ hε
    rw [layerDist_comm (Nat.cast_nonneg L) y z]
    exact sub_le_infLayerDist hgeom hz hy (hf b hb) hF
  rw [← mulVec_mulVec]
  refine (norm_star_dotProduct_inv_multiscaleOperatorOn_conjTranspose_mulVec_le hgeom ha hγ hQ S
    hF hε hε1 hs hg' hf').trans (le_of_eq ?_)
  rw [sum_norm_sq_div_layerScale_of_cell hgeom S hg,
    Real.sqrt_mul (show 0 ≤ layerScale L k Ω y ^ 2 / γ by positivity),
    Real.sqrt_div' _ hγ.le, Real.sqrt_sq (hℓ y).le,
    show -(ε * (layerDist 𝕋 (L : ℝ) k Ω y z - 4 * Fintype.card ι)) =
      4 * Fintype.card ι * ε + -(ε * layerDist 𝕋 (L : ℝ) k Ω y z) by ring, Real.exp_add]
  ring

/-- **The block norms of `D G' D*` decay** (CMP 99 (3.46), fifth inequality, p. 398, in block
`ℓ²` norms): with the bonds grouped by the cells of their base sites, between the cells of the
corners `y` and `z`,
`|D G' D*|(y, z) ≤ (1 + √(16 d m² ε² / γ))² (1 - s)⁻¹ e^{4 d ε} e^{-ε D(y, z)}`,
`s = multiscaleError < 1`, `ε ≤ 1`: no power of the scale. -/
theorem blockNorm_torusDiff_inv_multiscaleOperatorOn_conjTranspose_le
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {y z : ι → ZMod n} (hy : layerCorner L k Ω y = y) (hz : layerCorner L k Ω z = z) :
    blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        ((torusDiffMatrix U).submatrix id Subtype.val * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ) y z ≤
      (1 + Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) ^ 2 *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
  have hc0 : 0 ≤ (1 + Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) ^ 2 *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
      Real.exp (4 * Fintype.card ι * ε) * Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
    positivity
  refine l2_blockNorm_le_of_norm_star_dotProduct_mulVec_le hc0 fun g f hg hf ↦ ?_
  set F := univ.filter fun w ↦ layerCorner L k Ω w = z
  have hF : F.Nonempty := ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩⟩
  have hf' : ∀ b, f b ≠ 0 → b.1.1 ∈ F := fun b hb ↦ mem_filter.2 ⟨mem_univ _, hf b hb⟩
  have hg' : ∀ b, g b ≠ 0 → ε * (layerDist 𝕋 (L : ℝ) k Ω y z - 4 * Fintype.card ι) ≤
      ε * infLayerDist L k Ω F hF b.1.1 := fun b hb ↦
    mul_le_mul_of_nonneg_left (sub_le_infLayerDist hgeom hy hz (hg b hb) hF) hε
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine (norm_star_dotProduct_torusDiff_inv_multiscaleOperatorOn_conjTranspose_mulVec_le hgeom ha
    hγ hQ S hF hε hε1 hs hf' hg').trans (le_of_eq ?_)
  rw [show -(ε * (layerDist 𝕋 (L : ℝ) k Ω y z - 4 * Fintype.card ι)) =
      4 * Fintype.card ι * ε + -(ε * layerDist 𝕋 (L : ℝ) k Ω y z) by ring, Real.exp_add]
  ring

/-! ### Scaled block Schur norms at the rate `ν` -/

/-- **`𝒩_ν(ℓ⁻² G')`**, `ℓ` the scale of the site of a field: between the cells of the corners `y`
and `z` the block norm is at most `c₀ (ℓ(z) / ℓ(y)) e^{-ε D(y, z)}`,
`c₀ = (1 - s)⁻¹ e^{4 d ε} γ⁻¹` the constant of `blockNorm_inv_multiscaleOperatorOn_le`; hence
`𝒩_ν(ℓ⁻² G') ≤ c₀ L κ_ν`, `κ_ν = layerSumConst d L ν`, by the scale ratio, for `4 ν ≤ ε`,
`θ = log L / (ϱ - 1) ≤ ν` and the counting condition at `ν`. -/
theorem blockSchurNorm_scale_inv_sq_inv_multiscaleOperatorOn_le
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n)) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ν : ℝ} (hν : 0 < ν) (hνε : 4 * ν ≤ ε) (hθ : Real.log L / (ϱ - 1) ≤ ν)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) :
    (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
            ((layerScale L k Ω x.1.1 : ℂ) ^ 2)⁻¹) *
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹) : ℝ) ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) / γ * L * layerSumConst (Fintype.card ι) L ν := by
  have hL0 : 0 < L := hgeom.one_le
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
  set c₀ := (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
    Real.exp (4 * Fintype.card ι * ε) / γ with hc₀def
  have hc₀ : 0 ≤ c₀ := by positivity
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hL0 x
  refine blockSchurNorm_expWeight_layerDist_le hgeom hϱ hsep hν
    (show 2 * ν ≤ ε - Real.log L / (ϱ - 1) by linarith) hcond (by positivity)
    (fun x ↦ layerCorner_layerCorner hL0 hgeom.nested hgeom.block x.1.1)
    (fun x ↦ layerCorner_layerCorner hL0 hgeom.nested hgeom.block x.1.1) fun y z hy hz ↦ ?_
  calc blockNorm (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
            ((layerScale L k Ω x.1.1 : ℂ) ^ 2)⁻¹) *
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹) y z
      ≤ (layerScale L k Ω y ^ 2)⁻¹ *
          blockNorm (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
            (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
            (multiscaleOperatorOn S L k Ω U Q a)⁻¹ y z := by
        refine l2_blockNorm_diagonal_mul_le _ (inv_nonneg.2 (pow_nonneg (hℓ y).le 2))
          fun x hx ↦ ?_
        rw [norm_inv, norm_pow, Complex.norm_of_nonneg (hℓ _).le]
        have hx' : layerCorner L k Ω x.1.1 = y := hx
        rw [← hx', layerScale, layerScale, layer_layerCorner hL0 hgeom.nested hgeom.block]
    _ ≤ (layerScale L k Ω y ^ 2)⁻¹ *
          ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
            Real.exp (4 * Fintype.card ι * ε) *
            (layerScale L k Ω y * layerScale L k Ω z / γ) *
            Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z))) :=
        mul_le_mul_of_nonneg_left
          (blockNorm_inv_multiscaleOperatorOn_le hgeom ha hγ hQ S hε hs hy hz)
          (inv_nonneg.2 (pow_nonneg (hℓ y).le 2))
    _ = c₀ / layerScale L k Ω y *
          (layerScale L k Ω z * Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z))) := by
        rw [hc₀def]
        have := hℓ y
        field_simp
    _ ≤ c₀ / layerScale L k Ω y * (L * layerScale L k Ω y *
          Real.exp (-((ε - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω y z))) :=
        mul_le_mul_of_nonneg_left (layerScale_mul_exp_neg_layerDist_le hgeom hϱ hsep ε y z)
          (div_nonneg hc₀ (hℓ y).le)
    _ = c₀ * L * Real.exp (-((ε - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
        have := hℓ y
        field_simp

/-- **`𝒩_ν(ℓ⁻² G' D* ℓ)`**, `ℓ` the scale of the site of a field on the left and of the base site
of a bond on the right: from `|G' D*|(y, z) ≤ c_g ℓ(y) e^{-ε D(y, z)}` the block norm is at most
`c_g (ℓ(z) / ℓ(y)) e^{-ε D(y, z)}`, hence `𝒩_ν(ℓ⁻² G' D* ℓ) ≤ c_g L κ_ν`,
`c_g = √(2 (1 + 16 d m² ε² / γ)) (1 - s)⁻¹ e^{4 d ε} γ^{-1/2}` the constant of
`blockSchurNorm_scale_inv_torusDiff_inv_multiscaleOperatorOn_le`, for `ε ≤ 1`, `4 ν ≤ ε`,
`θ = log L / (ϱ - 1) ≤ ν` and the counting condition at `ν`. -/
theorem blockSchurNorm_scale_inv_sq_inv_multiscaleOperatorOn_conjTranspose_scale_le
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ν : ℝ} (hν : 0 < ν) (hνε : 4 * ν ≤ ε) (hθ : Real.log L / (ϱ - 1) ≤ ν)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) :
    (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
        (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
            ((layerScale L k Ω x.1.1 : ℂ) ^ 2)⁻¹) *
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) / Real.sqrt γ * L *
        layerSumConst (Fintype.card ι) L ν := by
  have hL0 : 0 < L := hgeom.one_le
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
  set c_g := Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
    (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
    Real.exp (4 * Fintype.card ι * ε) / Real.sqrt γ with hcg
  have hcg0 : 0 ≤ c_g := by positivity
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hL0 x
  refine blockSchurNorm_expWeight_layerDist_le hgeom hϱ hsep hν
    (show 2 * ν ≤ ε - Real.log L / (ϱ - 1) by linarith) hcond (by positivity)
    (fun x ↦ layerCorner_layerCorner hL0 hgeom.nested hgeom.block x.1.1)
    (fun b ↦ layerCorner_layerCorner hL0 hgeom.nested hgeom.block b.1.1) fun y z hy hz ↦ ?_
  have e : diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
        ((layerScale L k Ω x.1.1 : ℂ) ^ 2)⁻¹) * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
        ((torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ =
      diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
        ((layerScale L k Ω x.1.1 : ℂ) ^ 2)⁻¹) * ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
        ((torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ) := by
    simp only [Matrix.mul_assoc]
  calc blockNorm (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
            ((layerScale L k Ω x.1.1 : ℂ) ^ 2)⁻¹) *
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) y z
      ≤ layerScale L k Ω z *
          blockNorm (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
            (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
            (diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
                ((layerScale L k Ω x.1.1 : ℂ) ^ 2)⁻¹) *
              (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
              ((torusDiffMatrix U).submatrix id
                (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ) y z := by
        refine l2_blockNorm_mul_diagonal_le _ (hℓ z).le fun b hb ↦ ?_
        rw [Complex.norm_of_nonneg (hℓ _).le]
        have hb' : layerCorner L k Ω b.1.1 = z := hb
        rw [← hb', layerScale, layerScale, layer_layerCorner hL0 hgeom.nested hgeom.block]
    _ ≤ layerScale L k Ω z * ((layerScale L k Ω y ^ 2)⁻¹ *
          blockNorm (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
            (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
            ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
              ((torusDiffMatrix U).submatrix id
                (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ) y z) := by
        refine mul_le_mul_of_nonneg_left ?_ (hℓ z).le
        rw [e]
        refine l2_blockNorm_diagonal_mul_le _ (inv_nonneg.2 (pow_nonneg (hℓ y).le 2))
          fun x hx ↦ ?_
        rw [norm_inv, norm_pow, Complex.norm_of_nonneg (hℓ _).le]
        have hx' : layerCorner L k Ω x.1.1 = y := hx
        rw [← hx', layerScale, layerScale, layer_layerCorner hL0 hgeom.nested hgeom.block]
    _ ≤ layerScale L k Ω z * ((layerScale L k Ω y ^ 2)⁻¹ *
          (Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
            (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
            Real.exp (4 * Fintype.card ι * ε) * (layerScale L k Ω y / Real.sqrt γ) *
            Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (blockNorm_inv_multiscaleOperatorOn_conjTranspose_le hgeom ha hγ hQ S hε hε1 hs hy hz)
          (inv_nonneg.2 (pow_nonneg (hℓ y).le 2))) (hℓ z).le
    _ = c_g / layerScale L k Ω y *
          (layerScale L k Ω z * Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z))) := by
        rw [hcg]
        have := hℓ y
        field_simp
    _ ≤ c_g / layerScale L k Ω y * (L * layerScale L k Ω y *
          Real.exp (-((ε - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω y z))) :=
        mul_le_mul_of_nonneg_left (layerScale_mul_exp_neg_layerDist_le hgeom hϱ hsep ε y z)
          (div_nonneg hcg0 (hℓ y).le)
    _ = c_g * L * Real.exp (-((ε - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
        have := hℓ y
        field_simp

/-- **`𝒩_ν(ℓ⁻¹ D G' D* ℓ)`**, `ℓ` the scale of the base site of a bond on both sides: from
`|D G' D*|(y, z) ≤ c₂ e^{-ε D(y, z)}` the block norm is at most `c₂ (ℓ(z) / ℓ(y)) e^{-ε D(y, z)}`,
hence `𝒩_ν(ℓ⁻¹ D G' D* ℓ) ≤ c₂ L κ_ν`, `c₂ = (1 + √(16 d m² ε² / γ))² (1 - s)⁻¹ e^{4 d ε}`, for
`ε ≤ 1`, `4 ν ≤ ε`, `θ = log L / (ϱ - 1) ≤ ν` and the counting condition at `ν`. -/
theorem blockSchurNorm_scale_inv_torusDiff_inv_multiscaleOperatorOn_conjTranspose_scale_le
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n)) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ν : ℝ} (hν : 0 < ν) (hνε : 4 * ν ≤ ε) (hθ : Real.log L / (ϱ - 1) ≤ ν)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1)) :
    (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      (1 + Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) ^ 2 *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * L * layerSumConst (Fintype.card ι) L ν := by
  have hL0 : 0 < L := hgeom.one_le
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
  set c₂ := (1 + Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) ^ 2 *
    (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
    Real.exp (4 * Fintype.card ι * ε) with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hℓ (x : ι → ZMod n) : 0 < layerScale L k Ω x := layerScale_pos hL0 x
  refine blockSchurNorm_expWeight_layerDist_le hgeom hϱ hsep hν
    (show 2 * ν ≤ ε - Real.log L / (ϱ - 1) by linarith) hcond (by positivity)
    (fun b ↦ layerCorner_layerCorner hL0 hgeom.nested hgeom.block b.1.1)
    (fun b ↦ layerCorner_layerCorner hL0 hgeom.nested hgeom.block b.1.1) fun y z hy hz ↦ ?_
  have e : diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
        (torusDiffMatrix U).submatrix id Subtype.val * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
        ((torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ =
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
        ((torusDiffMatrix U).submatrix id Subtype.val * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
        ((torusDiffMatrix U).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ) := by
    simp only [Matrix.mul_assoc]
  calc blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
          (torusDiffMatrix U).submatrix id Subtype.val *
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) y z
      ≤ layerScale L k Ω z *
          blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
            (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
            (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
              (torusDiffMatrix U).submatrix id Subtype.val *
              (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
              ((torusDiffMatrix U).submatrix id
                (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ) y z := by
        refine l2_blockNorm_mul_diagonal_le _ (hℓ z).le fun b hb ↦ ?_
        rw [Complex.norm_of_nonneg (hℓ _).le]
        have hb' : layerCorner L k Ω b.1.1 = z := hb
        rw [← hb', layerScale, layerScale, layer_layerCorner hL0 hgeom.nested hgeom.block]
    _ ≤ layerScale L k Ω z * ((layerScale L k Ω y)⁻¹ *
          blockNorm (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
            (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
            ((torusDiffMatrix U).submatrix id Subtype.val *
              (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
              ((torusDiffMatrix U).submatrix id
                (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ) y z) := by
        refine mul_le_mul_of_nonneg_left ?_ (hℓ z).le
        rw [e]
        refine l2_blockNorm_diagonal_mul_le _ (inv_nonneg.2 (hℓ y).le) fun b hb ↦ ?_
        rw [norm_inv, Complex.norm_of_nonneg (hℓ _).le]
        have hb' : layerCorner L k Ω b.1.1 = y := hb
        rw [← hb', layerScale, layerScale, layer_layerCorner hL0 hgeom.nested hgeom.block]
    _ ≤ layerScale L k Ω z * ((layerScale L k Ω y)⁻¹ *
          ((1 + Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) ^ 2 *
            (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
            Real.exp (4 * Fintype.card ι * ε) *
            Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (blockNorm_torusDiff_inv_multiscaleOperatorOn_conjTranspose_le hgeom ha hγ hQ S hε hε1
            hs hy hz) (inv_nonneg.2 (hℓ y).le)) (hℓ z).le
    _ = c₂ / layerScale L k Ω y *
          (layerScale L k Ω z * Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω y z))) := by
        rw [hc₂]
        have := hℓ y
        field_simp
    _ ≤ c₂ / layerScale L k Ω y * (L * layerScale L k Ω y *
          Real.exp (-((ε - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω y z))) :=
        mul_le_mul_of_nonneg_left (layerScale_mul_exp_neg_layerDist_le hgeom hϱ hsep ε y z)
          (div_nonneg hc₂0 (hℓ y).le)
    _ = c₂ * L * Real.exp (-((ε - Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω y z)) := by
        have := hℓ y
        field_simp

/-! ### The Landau gauge function in the normalised coordinates -/

/-- **The scaled Landau gauge function** (CMP 99 (3.21)–(3.25)): with `R = 1 - Z J Z*`
(`multiscaleLandauProjection_eq_one_sub_normalised`), `Z = G' Q'* ℓ^{-(d+4)/2}`,
`J = ℓ^{(d+4)/2} K⁻¹ ℓ^{(d+4)/2}` and `B = ℓ D G' Q'* ℓ^{-(d+4)/2}`, `ℓ` the scale of the site of
a field on the left and of the base site of a bond on the right,
`ℓ⁻² V ℓ = ℓ⁻² G' D* ℓ - (ℓ⁻² G') Z J B*` for `V = G' R D*`, since `Z* D* ℓ = B*`. -/
theorem scale_inv_sq_multiscaleLandauGauge_scale_eq (hL : 0 < L) (S : Finset (ι → ZMod n)) :
    diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ ((layerScale L k Ω x.1.1 : ℂ) ^ 2)⁻¹) *
        multiscaleLandauGauge S L k Ω U Q a *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) =
      diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
          ((layerScale L k Ω x.1.1 : ℂ) ^ 2)⁻¹) *
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) -
        diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
            ((layerScale L k Ω x.1.1 : ℂ) ^ 2)⁻¹) *
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
            diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) :
            Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} (CornerIndex L k Ω S κ) ℂ) *
          (diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
            (cornerGreenSq S L k Ω U Q a)⁻¹ *
            diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) :
            Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ) *
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
            (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
            (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
            diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) :
            Matrix (((ι → ZMod n) × ι) × κ) (CornerIndex L k Ω S κ) ℂ)ᴴ := by
  have hS : (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)))ᴴ =
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun b ↦ by simp)
  rw [multiscaleLandauGauge, multiscaleLandauProjection_eq_one_sub_normalised hL S]
  simp only [conjTranspose_mul, hS, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_assoc]

/-- **The scaled gradient of the Landau gauge function** (CMP 99 (3.21)–(3.25)): in the
notation of `scale_inv_sq_multiscaleLandauGauge_scale_eq`, `ℓ` the scale of the base site of a
bond on both sides, `ℓ⁻¹ (D V) ℓ = ℓ⁻¹ D G' D* ℓ - (ℓ⁻¹ D G') Z J B*`: the gradient is the second
difference `D G' D*` minus a term through the coarse inverse, never a difference times `V`. -/
theorem scale_inv_torusDiff_multiscaleLandauGauge_scale_eq (hL : 0 < L)
    (S : Finset (ι → ZMod n)) :
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
        ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
          multiscaleLandauGauge S L k Ω U Q a) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) =
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
          (torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) -
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
          (torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
            diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) :
            Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} (CornerIndex L k Ω S κ) ℂ) *
          (diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
            (cornerGreenSq S L k Ω U Q a)⁻¹ *
            diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) :
            Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ) *
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
            (torusDiffMatrix U).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
            (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
            diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)⁻¹) :
            Matrix (((ι → ZMod n) × ι) × κ) (CornerIndex L k Ω S κ) ℂ)ᴴ := by
  have hS : (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)))ᴴ =
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun b ↦ by simp)
  rw [multiscaleLandauGauge, multiscaleLandauProjection_eq_one_sub_normalised hL S]
  simp only [conjTranspose_mul, hS, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_assoc]

/-! ### The scaled bounds with constants fixed first -/

section CornerInverse

variable [LinearOrder ι]

variable (ι κ) in
/-- **The block bounds of the Landau gauge function and of its gradient**. Let `L ≥ 1`, `a > 0`
and `2 d³ ε₀² < min (2/d) a`. There are fixed constants `c_g, c₀, c₂, c_K ≥ 0`, rates
`λ, λ_K > 0` and a separation `ϱ₀ > 1`, depending on `d`, the number of colours, `L`, `a` and
`ε₀` only, such that for every `ν > 0` with `4 ν ≤ λ`, `4 ν ≤ λ_K`, every separation `ϱ ≥ ϱ₀` with
`θ = log L / (ϱ - 1) ≤ ν` and the counting condition at `ν`, every volume, domains separated by
`ϱ`, union of cells `S` and field whose plaquettes on every cell of corner `c` are within
`ε₀ ℓ(c)^{-2}` of `1`, with `κ_ν = layerSumConst d L ν`, `V = G' R D*` the Landau gauge function
of the covariant cell sum (`multiscaleLandauGauge`, CMP 99 (3.21)–(3.25)) on the torus with
Dirichlet conditions outside `S`:

* `𝒩_ν(ℓ⁻² V ℓ) ≤ c_g L κ_ν + (c₀ L κ_ν) (c₀ L κ_ν) (c_K κ_ν) (c_g L κ_ν)`, `ℓ` the scale of the
  site of a field on the left and of the base site of a bond on the right;
* `𝒩_ν(ℓ⁻¹ (D V) ℓ) ≤ c₂ L κ_ν + (c_g L κ_ν) (c₀ L κ_ν) (c_K κ_ν) (c_g L κ_ν)`, `ℓ` the scale of
  the base site of a bond on both sides, through the second difference `D G' D*`
  (`scale_inv_torusDiff_multiscaleLandauGauge_scale_eq`).

The print bounds these operators in other norms (CMP 99 (3.42)–(3.47), p. 398); these are block
`ℓ²` bounds at the covariant cell sum, another object than the print's `Q'(U)` of (3.19). -/
theorem exists_blockSchurNorm_scale_multiscaleLandauGauge_le [Nonempty ι] [Nonempty κ] {L : ℕ}
    (hL : 1 ≤ L) {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a) :
    ∃ c_g c₀ c₂ c_K lam lamK ϱ₀ : ℝ, 0 ≤ c_g ∧ 0 ≤ c₀ ∧ 0 ≤ c₂ ∧ 0 ≤ c_K ∧ 0 < lam ∧
      0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (o : List ι), IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (S : Finset (ι → ZMod n)), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      (blockSchurNorm (expWeight ν (layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
              ((layerScale L k Ω x.1.1 : ℂ) ^ 2)⁻¹) *
            multiscaleLandauGauge S L k Ω U (layerCellSumMatrix o L k Ω U) a *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
        c_g * L * layerSumConst (Fintype.card ι) L ν +
          c₀ * L * layerSumConst (Fintype.card ι) L ν *
            (c₀ * L * layerSumConst (Fintype.card ι) L ν) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) ∧
      (blockSchurNorm (expWeight ν (layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)⁻¹) *
            ((torusDiffMatrix U).submatrix id Subtype.val *
              multiscaleLandauGauge S L k Ω U (layerCellSumMatrix o L k Ω U) a) *
            diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
        c₂ * L * layerSumConst (Fintype.card ι) L ν +
          c_g * L * layerSumConst (Fintype.card ι) L ν *
            (c₀ * L * layerSumConst (Fintype.card ι) L ν) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) := by
  obtain ⟨c_K, lamK, ϱJ, hcK, hlamK, hϱJ, hJ⟩ :=
    exists_blockNorm_scaled_inv_cornerGreenSq_le ι κ hL ha hε₀ hsmall
  have hγ := cellBound_half_pos hsmall
  obtain ⟨ε, hε, hε1, hs⟩ := exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card κ) a
    (cellBound (Fintype.card ι) (1 / 2) a ε₀)
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a
    (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε := by linarith
  refine ⟨Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 /
      cellBound (Fintype.card ι) (1 / 2) a ε₀)) *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a
        (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε)⁻¹ *
      Real.exp (4 * Fintype.card ι * ε) / Real.sqrt (cellBound (Fintype.card ι) (1 / 2) a ε₀),
    (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a
      (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε)⁻¹ * Real.exp (4 * Fintype.card ι * ε) /
      cellBound (Fintype.card ι) (1 / 2) a ε₀,
    (1 + Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 /
      cellBound (Fintype.card ι) (1 / 2) a ε₀)) ^ 2 *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a
        (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε)⁻¹ * Real.exp (4 * Fintype.card ι * ε),
    c_K, ε, lamK, ϱJ, by positivity, by positivity, by positivity, hcK, hε, hlamK, hϱJ,
    fun ν ϱ hν hνl hνK hϱ hθ hcond n _ k Ω U o hgeom ho ho' hU hsep S hS ↦ ?_⟩
  have hsepJ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱJ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hϱ (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy)
  have hϱ1 : 1 < ϱ := hϱJ.trans_le hϱ
  have hQ := isCellAverage_layerCellSumMatrix hgeom ho ho' hε₀ hU
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num) ha.le
  have hL0 : 0 < L := hgeom.one_le
  have hw : ∀ x y z, expWeight ν (layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω) x z ≤
      expWeight ν (layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω) x y *
      expWeight ν (layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω) y z :=
    expWeight_le_mul hν.le fun x y z ↦
      layerDist_triangle torus_connected (Nat.cast_nonneg L) x y z
  have hsymm : ∀ y y', expWeight ν (layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω) y y' =
      expWeight ν (layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω) y' y := fun y y' ↦
    NNReal.coe_inj.1 (by
      rw [coe_expWeight, coe_expWeight, layerDist_comm (Nat.cast_nonneg L) y y'])
  have hB := blockSchurNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le hgeom o ha.le
    hγ hQ S hε.le hε1 hs hϱ1 hsep hν hνl hθ hcond
  have hDG := blockSchurNorm_scale_inv_torusDiff_inv_multiscaleOperatorOn_le hgeom ha.le hγ hQ S
    hε.le hε1 hs hϱ1 hsep hν hνl hθ hcond
  have hZ := blockSchurNorm_inv_multiscaleOperatorOn_averageOn_le hgeom o ha.le hγ hQ S hε.le hs
    hϱ1 hsep hν hνl hθ hcond
  have hG := blockSchurNorm_scale_inv_sq_inv_multiscaleOperatorOn_le hgeom ha.le hγ hQ S hε.le hs
    hϱ1 hsep hν hνl hθ hcond
  have hGD := blockSchurNorm_scale_inv_sq_inv_multiscaleOperatorOn_conjTranspose_scale_le hgeom
    ha.le hγ hQ S hε.le hε1 hs hϱ1 hsep hν hνl hθ hcond
  have hDGD := blockSchurNorm_scale_inv_torusDiff_inv_multiscaleOperatorOn_conjTranspose_scale_le
    hgeom ha.le hγ hQ S hε.le hε1 hs hϱ1 hsep hν hνl hθ hcond
  have hJ' : (blockSchurNorm (expWeight ν (layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
          (fun i : CornerIndex L k Ω S κ ↦ i.1.1) (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
          (diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ)) *
            (cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *
            diagonal (fun i : CornerIndex L k Ω S κ ↦
              (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) : ℂ))) : ℝ) ≤
        c_K * layerSumConst (Fintype.card ι) L ν :=
    blockSchurNorm_expWeight_layerDist_le hgeom hϱ1 hsep hν (by linarith) hcond hcK
      (fun i ↦ i.2.1) (fun i ↦ i.2.1) fun c c' _ _ ↦ hJ n k Ω U o hgeom ho ho' hU hsepJ S hS c c'
  have hκ := layerSumConst_nonneg (Fintype.card ι) L ν
  constructor
  · rw [scale_inv_sq_multiscaleLandauGauge_scale_eq hL0 S]
    refine le_trans (NNReal.coe_le_coe.2 (blockSchurNorm_sub_mul_mul_mul_conjTranspose_le hw hsymm
      (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
      (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
      (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1) _ _ _ _ _)) ?_
    push_cast
    gcongr
  · rw [scale_inv_torusDiff_multiscaleLandauGauge_scale_eq hL0 S]
    refine le_trans (NNReal.coe_le_coe.2 (blockSchurNorm_sub_mul_mul_mul_conjTranspose_le hw hsymm
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
      (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1) _ _ _ _ _)) ?_
    push_cast
    gcongr

end CornerInverse

end LatticeGauge.Multiscale
