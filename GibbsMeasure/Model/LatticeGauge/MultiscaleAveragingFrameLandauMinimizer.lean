/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameLandauSup
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauSolve

/-!
# The right inverse `H′` of the averaging in weighted sup norms, at a frame kernel

T. Bałaban, CMP 99 (1985), 389, Section 3, and CMP 99 (1985), 75, (1.91)–(1.98): on the whole
torus, with the multiscale Green function `G′`, the averaging `Q′` of an averaging frame (sum
normalisation) and `K = Q′ G′² Q′*`, the right inverse `H′ = G′² Q′* K⁻¹` of `Q′`
(`multiscaleLandauMinimizer`) is bounded from coarse data of the cell-sum size to fields with
first differences at the block scale, `G′ Q′* K⁻¹` maps them into `ℓ⁻²`-weighted fields, and so
does `Δ_U H′ = G′ Q′* K⁻¹ - Q′* V` (`laplacianOn_mul_multiscaleLandauMinimizer`). Every bound is
a sup bound of colour vectors with constants uniform in the volume, the depth, the domains, the
contour choice and the small field.

The proof composes pointwise bounds only: the cell bounds of `G′` and `D_U G′` (CMP 99 (3.42)),
the entry decay of `K⁻¹` (CMP 99 (3.48)) and the corner sums of CMP 96 (1984), Lemma 2.1
(`norm_apply_le_of_forall_cell_zpow`, `norm_mulVec_le_of_cornerGreenSq_decay_of_sum`).

## Main statements

* `Multiscale.norm_inv_multiscaleOperator_mulVec_le_of_cell`: `G′ : Y_{-(m+2)} → Y_{-m}` and
  `D_U G′ : Y_{-(m+2)} → X_{-(m+1)}`, from the cell bounds;
* `Multiscale.norm_multiscaleLandauMinimizer_mulVec_le_of_cell`: `G′ Q′* K⁻¹`, `H′`, `D_U H′` and
  `Δ_U H′` on coarse data of the cell-sum size, from the cell bounds and the decay of `K⁻¹`;
* `IsUniformAveragingFrame.exists_norm_multiscaleLandauMinimizer_mulVec_le`: the same with
  uniform constants for every uniformly averaging frame family;
* `exists_norm_multiscaleLandauMinimizer_contourFrame_mulVec_le`: the contour frames of the tower.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

section Source

variable [DecidableEq κ]

/-- **`G′` and `D_U G′` on a source with a power of the scale** (T. Bałaban, CMP 99 (1985), 389,
(3.42), summed over the cells by CMP 96 (1984), Lemma 2.1). If `G′` has the cell bounds `hG` and
`ℓ(y)^{m+2} ‖f(y)‖ ≤ M` at every site, then `ℓ(x)^m ‖(G′ f)(x)‖ ≤ C M` and
`ℓ(x)^{m+1} ‖(D_U G′ f)(x, μ)‖ ≤ C M` with `C = B₁ L^{m+2} e^{(δ'/2) d} S(d, L, δ'/2)`, when
`(m + 2) log L ≤ (δ'/2)(ϱ - 1)` and `2 d log L ≤ (δ'/4)(ϱ - 1)`. -/
theorem norm_inv_multiscaleOperator_mulVec_le_of_cell (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} {B₁ δ' : ℝ} (hB₁ : 0 ≤ B₁)
    (hδ' : 0 < δ')
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f) x‖ ≤
          B₁ * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B₁ * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀)
    (m : ℕ) (hq : ((m + 2 : ℕ) : ℝ) * Real.log L ≤ δ' / 2 * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 2 / 2 * (ϱ - 1))
    (f : (ι → ZMod n) × κ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ y, layerScale L k Ω y ^ (m + 2) * ‖euclideanField f y‖ ≤ M) (x : ι → ZMod n) :
    layerScale L k Ω x ^ m * ‖euclideanField ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f) x‖ ≤
        B₁ * (L : ℝ) ^ (m + 2) * Real.exp (δ' / 2 * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ' / 2) * M ∧
      ∀ μ : ι, layerScale L k Ω x ^ (m + 1) * ‖euclideanField (torusDiffMatrix U *ᵥ
          ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B₁ * (L : ℝ) ^ (m + 2) * Real.exp (δ' / 2 * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ' / 2) * M := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hb : 0 < δ' / 2 := half_pos hδ'
  have hTv : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m₀) → ∀ z : ι → ZMod n,
        ‖(euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ
            ((multiscaleOperator L k Ω U Q a)⁻¹).mulVecLin) g z‖ ≤
          B₁ * layerScale L k Ω z ^ (2 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m₀ := fun c hc g m₀ hgc hgm z ↦ by
    have h := (hG c hc g m₀ hgc hgm z).1
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, zpow_ofNat] using h
  have hTd : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m₀) → ∀ z : (ι → ZMod n) × ι,
        ‖(euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
            ((multiscaleOperator L k Ω U Q a)⁻¹).mulVecLin) g z‖ ≤
          B₁ * layerScale L k Ω z.1 ^ (1 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              z.1)) * m₀ := fun c hc g m₀ hgc hgm z ↦ by
    have h := (hG c hc g m₀ hgc hgm z.1).2 z.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, _root_.zpow_one, Prod.mk.eta] using h
  have hfz : ∀ y, ‖euclideanField f y‖ ≤ M * layerScale L k Ω y ^ (-((m + 2 : ℕ) : ℤ)) *
      Real.exp (-(0 * layerDist 𝕋 (L : ℝ) k Ω y x)) := fun y ↦ by
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 y
    rw [zero_mul, neg_zero, Real.exp_zero, mul_one, _root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos hℓ _), mul_comm]
    exact hf y
  have hnat : ((-((m + 2 : ℕ) : ℤ)).natAbs : ℝ) = ((m + 2 : ℕ) : ℝ) := by
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  have hrate : ((-((m + 2 : ℕ) : ℤ)).natAbs : ℝ) * Real.log L ≤ (δ' - 0 - δ' / 2) * (ϱ - 1) := by
    rw [hnat, show δ' - 0 - δ' / 2 = δ' / 2 by ring]
    exact hq
  have hv := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1
    (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ ((multiscaleOperator L k Ω U Q a)⁻¹).mulVecLin)
    (fun z ↦ z) hB₁ hTv (-((m + 2 : ℕ) : ℤ)) (lam := 0) le_rfl hb hrate hsum x f hM hfz x
  have hd := fun μ : ι ↦ norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1
    (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
      ((multiscaleOperator L k Ω U Q a)⁻¹).mulVecLin)
    Prod.fst hB₁ hTd (-((m + 2 : ℕ) : ℤ)) (lam := 0) le_rfl hb hrate hsum x f hM hfz (x, μ)
  have hℓx := layerScale_pos (k := k) (Ω := Ω) hL0 x
  have he : Real.exp ((2 * 0 + δ' / 2) * Fintype.card ι) = Real.exp (δ' / 2 * Fintype.card ι) := by
    rw [mul_zero, zero_add]
  have hz2 : layerScale L k Ω x ^ m * layerScale L k Ω x ^ (-((m + 2 : ℕ) : ℤ) + 2) = 1 := by
    rw [show -((m + 2 : ℕ) : ℤ) + 2 = -(m : ℤ) by push_cast; ring, _root_.zpow_neg, zpow_natCast,
      mul_inv_cancel₀ (pow_pos hℓx m).ne']
  have hz1 : layerScale L k Ω x ^ (m + 1) * layerScale L k Ω x ^ (-((m + 2 : ℕ) : ℤ) + 1) = 1 := by
    rw [show -((m + 2 : ℕ) : ℤ) + 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring, _root_.zpow_neg,
      zpow_natCast, mul_inv_cancel₀ (pow_pos hℓx (m + 1)).ne']
  have hD : Real.exp (-(0 * layerDist 𝕋 (L : ℝ) k Ω x x)) = 1 := by
    rw [zero_mul, neg_zero, Real.exp_zero]
  have hLp : (L : ℝ) ^ (-((m + 2 : ℕ) : ℤ)).natAbs = (L : ℝ) ^ (m + 2) := by
    rw [Int.natAbs_neg, Int.natAbs_natCast]
  refine ⟨?_, fun μ ↦ ?_⟩
  · have h := mul_le_mul_of_nonneg_left (show ‖euclideanField
        ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f) x‖ ≤ _ from hv) (pow_nonneg hℓx.le m)
    refine h.trans_eq ?_
    rw [hLp, he, hD, mul_one, show ∀ A : ℝ, layerScale L k Ω x ^ m *
      (A * layerScale L k Ω x ^ (-((m + 2 : ℕ) : ℤ) + 2)) = A from fun A ↦ by
        rw [mul_left_comm, hz2, mul_one]]
  · have h := mul_le_mul_of_nonneg_left (show ‖euclideanField (torusDiffMatrix U *ᵥ
        ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f)) (x, μ)‖ ≤ _ from hd μ)
        (pow_nonneg hℓx.le (m + 1))
    refine h.trans_eq ?_
    rw [hLp, he, hD, mul_one, show ∀ A : ℝ, layerScale L k Ω x ^ (m + 1) *
      (A * layerScale L k Ω x ^ (-((m + 2 : ℕ) : ℤ) + 1)) = A from fun A ↦ by
        rw [mul_left_comm, hz1, mul_one]]

omit [DecidableEq κ] in
/-- **The coarse source `Q′* K X` of coarse data of the cell-sum size** (T. Bałaban, CMP 99 (1985),
389, (3.48), and the adjoint of the averaging). If
`‖K(i, j)‖ √(ℓ_i^{d+4}) √(ℓ_j^{d+4}) ≤ B₃ e^{-δ₃ D(i, j)}` and `‖X(j)‖ ≤ N ℓ_j^d`, then
`ℓ(y)^4 ‖(Q′* K X)(y)‖ ≤ |κ|² A N` (colour-vector norm), `A = B₃ L^{d+4} L^d |κ| S(d, L, δ₃/2)`,
when `(2 d + 4) log L ≤ (δ₃/2)(ϱ - 1)` and `2 d log L ≤ (δ₃/4)(ϱ - 1)`. -/
theorem norm_averageOn_conjTranspose_mulVec_le_of_sum (hgeom : IsMultiscaleGeometry L k Ω)
    (hϱ1 : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    {K : Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ} {B₃ δ₃ : ℝ}
    (hB₃ : 0 ≤ B₃) (hδ₃ : 0 < δ₃)
    (hK : ∀ i j, ‖K i j‖ * (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
      Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
        B₃ * Real.exp (-(δ₃ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)))
    (hrate : (2 * Fintype.card ι + 4) * Real.log L ≤ δ₃ / 2 * (ϱ - 1))
    (hcond : 2 * Fintype.card ι * Real.log L ≤ δ₃ / 2 / 2 * (ϱ - 1))
    (X : CornerIndex L k Ω univ κ → ℂ) {N : ℝ} (hN : 0 ≤ N)
    (hX : ∀ j, ‖X j‖ ≤ N * layerScale L k Ω j.1.1 ^ Fintype.card ι) (y : ι → ZMod n) :
    layerScale L k Ω y ^ 4 * ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
        ((averageOn univ L k Ω Q)ᴴ *ᵥ (K *ᵥ X)) ⟨q, mem_univ _⟩) y‖ ≤
      (Fintype.card κ : ℝ) ^ 2 * (B₃ * (L : ℝ) ^ (Fintype.card ι + 4) *
        (L : ℝ) ^ Fintype.card ι *
          (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₃ / 2))) * N := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hS : 0 ≤ layerSumConst (Fintype.card ι) L (δ₃ / 2) := layerSumConst_nonneg _ _ _
  have hA : 0 ≤ B₃ * (L : ℝ) ^ (Fintype.card ι + 4) * (L : ℝ) ^ Fintype.card ι *
      (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₃ / 2)) := by positivity
  have hKX := norm_mulVec_le_of_cornerGreenSq_decay_of_sum hgeom hϱ1 hsep univ hB₃ hδ₃ hK hrate
    hcond X hX
  have hg : ∀ p : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))},
      ‖((averageOn univ L k Ω Q)ᴴ *ᵥ (K *ᵥ X)) p‖ ≤
        Fintype.card κ * (B₃ * (L : ℝ) ^ (Fintype.card ι + 4) * (L : ℝ) ^ Fintype.card ι *
          (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₃ / 2)) * N) /
            layerScale L k Ω p.1.1 ^ 4 := fun p ↦ by
    have h := norm_averageOn_conjTranspose_mulVec_le hgeom hsupp hent univ
      (A := B₃ * (L : ℝ) ^ (Fintype.card ι + 4) * (L : ℝ) ^ Fintype.card ι *
        (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₃ / 2)) * N) (δ := 0)
      (mul_nonneg hA hN) le_rfl 4 p.1.1 (K *ᵥ X) (fun i ↦ by
        rw [zero_mul, neg_zero, Real.exp_zero, mul_one,
          le_div_iff₀ (pow_pos (layerScale_pos hL0 _) 4), mul_comm]
        exact hKX i) p
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using h
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 y
  calc layerScale L k Ω y ^ 4 * ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
        ((averageOn univ L k Ω Q)ᴴ *ᵥ (K *ᵥ X)) ⟨q, mem_univ _⟩) y‖
      ≤ layerScale L k Ω y ^ 4 * ∑ i : κ,
          ‖((averageOn univ L k Ω Q)ᴴ *ᵥ (K *ᵥ X)) ⟨(y, i), mem_univ _⟩‖ :=
        mul_le_mul_of_nonneg_left (norm_euclideanField_le_sum _ y) (by positivity)
    _ = ∑ i : κ, layerScale L k Ω y ^ 4 *
          ‖((averageOn univ L k Ω Q)ᴴ *ᵥ (K *ᵥ X)) ⟨(y, i), mem_univ _⟩‖ := mul_sum _ _ _
    _ ≤ ∑ _i : κ, Fintype.card κ * (B₃ * (L : ℝ) ^ (Fintype.card ι + 4) *
          (L : ℝ) ^ Fintype.card ι *
            (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₃ / 2)) * N) :=
        sum_le_sum fun i _ ↦ by
          have h := (le_div_iff₀ (pow_pos hℓ 4)).1 (hg ⟨(y, i), mem_univ _⟩)
          exact (mul_comm _ _).trans_le h
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **The coarse weight term `Q′* V X`** (`V = cornerWeight`, the weights `a ℓ_c^{-2-d}` of the
averaging term of `G′⁻¹`): if `‖X(j)‖ ≤ N ℓ_j^d` and `a ≥ 0`, then
`ℓ(y)² ‖(Q′* V X)(y)‖ ≤ |κ|² a N` (colour-vector norm). -/
theorem norm_averageOn_conjTranspose_cornerWeight_mulVec_le (hgeom : IsMultiscaleGeometry L k Ω)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (X : CornerIndex L k Ω univ κ → ℂ) {N : ℝ} (hN : 0 ≤ N)
    (hX : ∀ j, ‖X j‖ ≤ N * layerScale L k Ω j.1.1 ^ Fintype.card ι) (y : ι → ZMod n) :
    layerScale L k Ω y ^ 2 * ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
        ((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X)) ⟨q, mem_univ _⟩) y‖ ≤
      (Fintype.card κ : ℝ) ^ 2 * a * N := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hw : ∀ i : CornerIndex L k Ω univ κ, ‖(cornerWeight univ L k Ω a *ᵥ X) i‖ ≤
      a * N / layerScale L k Ω i.1.1 ^ 2 * Real.exp (-(0 * layerDist 𝕋 (L : ℝ) k Ω i.1.1 y)) :=
    fun i ↦ by
      have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 i.1.1
      have hc : 0 ≤ cellWeight L k Ω a i.1.1 := by unfold cellWeight; positivity
      rw [cornerWeight, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc,
        zero_mul, neg_zero, Real.exp_zero, mul_one]
      calc cellWeight L k Ω a i.1.1 * ‖X i‖
          ≤ cellWeight L k Ω a i.1.1 * (N * layerScale L k Ω i.1.1 ^ Fintype.card ι) :=
            mul_le_mul_of_nonneg_left (hX i) hc
        _ = a * N / layerScale L k Ω i.1.1 ^ 2 := by
            rw [cellWeight, pow_add, div_mul_eq_mul_div, ← mul_assoc,
              mul_div_mul_right _ _ (pow_pos hℓ _).ne']
  have hg : ∀ p : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))},
      ‖((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X)) p‖ ≤
        Fintype.card κ * (a * N) / layerScale L k Ω p.1.1 ^ 2 := fun p ↦ by
    have h := norm_averageOn_conjTranspose_mulVec_le hgeom hsupp hent univ (A := a * N) (δ := 0)
      (mul_nonneg ha hN) le_rfl 2 y (cornerWeight univ L k Ω a *ᵥ X) hw p
    simpa only [zero_mul, neg_zero, Real.exp_zero, mul_one] using h
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 y
  calc layerScale L k Ω y ^ 2 * ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
        ((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X)) ⟨q, mem_univ _⟩) y‖
      ≤ layerScale L k Ω y ^ 2 * ∑ i : κ,
          ‖((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X))
            ⟨(y, i), mem_univ _⟩‖ :=
        mul_le_mul_of_nonneg_left (norm_euclideanField_le_sum _ y) (by positivity)
    _ = ∑ i : κ, layerScale L k Ω y ^ 2 *
          ‖((averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X))
            ⟨(y, i), mem_univ _⟩‖ := mul_sum _ _ _
    _ ≤ ∑ _i : κ, Fintype.card κ * (a * N) := sum_le_sum fun i _ ↦ by
          have h := (le_div_iff₀ (pow_pos hℓ 2)).1 (hg ⟨(y, i), mem_univ _⟩)
          exact (mul_comm _ _).trans_le h
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- **`H′`, `G′ Q′* K⁻¹` and `Δ_U H′` on coarse data of the cell-sum size, on the whole torus**
(reduction of the bounds T. Bałaban, CMP 99 (1985), 75, (1.92) and after (1.98), to the cell bounds
CMP 99 (1985), 389, (3.42) and the decay (3.48); discharged at every uniformly averaging frame
family by `IsUniformAveragingFrame.exists_norm_multiscaleLandauMinimizer_mulVec_le`). Inputs as in
`norm_one_sub_multiscaleLandauProjection_cell_le`: the cell
bounds `hG` of `G′`, `D_U G′` and the entry decay `hK` of `K⁻¹ = (Q′ G′² Q′*)⁻¹`. For
`‖X(j)‖ ≤ N ℓ_j^d`: `ℓ(x)² ‖(G′ Q′* K⁻¹ X)(x)‖ ≤ C₁ N`, `‖(H′ X)(x)‖ ≤ C₂ N`,
`ℓ(x) ‖(D_U H′ X)(x, μ)‖ ≤ C₂ N` and `ℓ(x)² ‖(Δ_U H′ X)(x)‖ ≤ (C₁ + |κ|² a) N`, for every `C₁`, `C₂`
above the displayed products of the constants of the inputs. -/
theorem norm_multiscaleLandauMinimizer_mulVec_le_of_cell (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U Q a))
    (hKu : IsUnit (cornerGreenSq univ L k Ω U Q a))
    {B₁ δ' B₃ δ₃ : ℝ} (hB₁ : 0 ≤ B₁) (hδ' : 0 < δ') (hB₃ : 0 ≤ B₃) (hδ₃ : 0 < δ₃)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f) x‖ ≤
          B₁ * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B₁ * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀)
    (hK : ∀ i j : CornerIndex L k Ω univ κ, ‖(cornerGreenSq univ L k Ω U Q a)⁻¹ i j‖ *
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
          B₃ * Real.exp (-(δ₃ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)))
    (hrate : (2 * Fintype.card ι + 4) * Real.log L ≤ δ₃ / 2 * (ϱ - 1))
    (hcond : 2 * Fintype.card ι * Real.log L ≤ δ₃ / 2 / 2 * (ϱ - 1))
    (hq : 4 * Real.log L ≤ δ' / 2 * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 2 / 2 * (ϱ - 1)) {C₁ C₂ : ℝ}
    (hC₁ : B₁ * (L : ℝ) ^ (2 + 2) * Real.exp (δ' / 2 * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ' / 2) * ((Fintype.card κ : ℝ) ^ 2 *
        (B₃ * (L : ℝ) ^ (Fintype.card ι + 4) * (L : ℝ) ^ Fintype.card ι *
          (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₃ / 2)))) ≤ C₁)
    (hC₂ : B₁ * (L : ℝ) ^ (0 + 2) * Real.exp (δ' / 2 * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ' / 2) * C₁ ≤ C₂)
    (X : CornerIndex L k Ω univ κ → ℂ) {N : ℝ} (hN : 0 ≤ N)
    (hX : ∀ j, ‖X j‖ ≤ N * layerScale L k Ω j.1.1 ^ Fintype.card ι) (x : ι → ZMod n) :
    layerScale L k Ω x ^ 2 * ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
        ((multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ ((averageOn univ L k Ω Q)ᴴ *ᵥ
          ((cornerGreenSq univ L k Ω U Q a)⁻¹ *ᵥ X))) ⟨q, mem_univ _⟩) x‖ ≤ C₁ * N ∧
    ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
        (multiscaleLandauMinimizer univ L k Ω U Q a *ᵥ X) ⟨q, mem_univ _⟩) x‖ ≤ C₂ * N ∧
    (∀ μ : ι, layerScale L k Ω x * ‖euclideanField (torusDiffMatrix U *ᵥ
        fun q : (ι → ZMod n) × κ ↦ (multiscaleLandauMinimizer univ L k Ω U Q a *ᵥ X)
          ⟨q, mem_univ _⟩) (x, μ)‖ ≤ C₂ * N) ∧
    layerScale L k Ω x ^ 2 * ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
        (laplacianOn univ U *ᵥ (multiscaleLandauMinimizer univ L k Ω U Q a *ᵥ X))
          ⟨q, mem_univ _⟩) x‖ ≤ (C₁ + (Fintype.card κ : ℝ) ^ 2 * a) * N := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hgeom.one_le)
  have hS' : 0 ≤ layerSumConst (Fintype.card ι) L (δ' / 2) := layerSumConst_nonneg _ _ _
  have hS₃ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₃ / 2) := layerSumConst_nonneg _ _ _
  have hℓx := layerScale_pos (k := k) (Ω := Ω) hL0 x
  have hq2 : ((2 + 2 : ℕ) : ℝ) * Real.log L ≤ δ' / 2 * (ϱ - 1) := by push_cast; linarith
  have hq0 : ((0 + 2 : ℕ) : ℝ) * Real.log L ≤ δ' / 2 * (ϱ - 1) := by push_cast; linarith
  set F₁ : (ι → ZMod n) × κ → ℂ := fun q ↦ ((averageOn univ L k Ω Q)ᴴ *ᵥ
    ((cornerGreenSq univ L k Ω U Q a)⁻¹ *ᵥ X)) ⟨q, mem_univ _⟩
  have hF₁S : (fun y : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦ F₁ y.1) =
      (averageOn univ L k Ω Q)ᴴ *ᵥ ((cornerGreenSq univ L k Ω U Q a)⁻¹ *ᵥ X) :=
    funext fun _ ↦ rfl
  have hM₁ : 0 ≤ (Fintype.card κ : ℝ) ^ 2 * (B₃ * (L : ℝ) ^ (Fintype.card ι + 4) *
      (L : ℝ) ^ Fintype.card ι *
        (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₃ / 2))) * N := by positivity
  have hF₁ : ∀ y, layerScale L k Ω y ^ (2 + 2) * ‖euclideanField F₁ y‖ ≤
      (Fintype.card κ : ℝ) ^ 2 * (B₃ * (L : ℝ) ^ (Fintype.card ι + 4) *
        (L : ℝ) ^ Fintype.card ι *
          (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₃ / 2))) * N := fun y ↦
    norm_averageOn_conjTranspose_mulVec_le_of_sum hgeom hϱ1 hsep hsupp hent hB₃ hδ₃ hK hrate hcond
      X hN hX y
  have hv₂ := norm_inv_multiscaleOperator_mulVec_le_of_cell hgeom hsep hϱ1 hB₁ hδ' hG 2 hq2 hsum
    F₁ hM₁ hF₁
  have hM₂C : B₁ * (L : ℝ) ^ (2 + 2) * Real.exp (δ' / 2 * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ' / 2) * ((Fintype.card κ : ℝ) ^ 2 *
        (B₃ * (L : ℝ) ^ (Fintype.card ι + 4) * (L : ℝ) ^ Fintype.card ι *
          (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₃ / 2))) * N) ≤ C₁ * N :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hC₁ hN)
  have hM₂ : 0 ≤ B₁ * (L : ℝ) ^ (2 + 2) * Real.exp (δ' / 2 * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ' / 2) * ((Fintype.card κ : ℝ) ^ 2 *
        (B₃ * (L : ℝ) ^ (Fintype.card ι + 4) * (L : ℝ) ^ Fintype.card ι *
          (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₃ / 2))) * N) := by positivity
  have hv₀ := norm_inv_multiscaleOperator_mulVec_le_of_cell hgeom hsep hϱ1 hB₁ hδ' hG 0 hq0 hsum
    ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ F₁) hM₂ fun y ↦ (hv₂ y).1
  have hC₂N : B₁ * (L : ℝ) ^ (0 + 2) * Real.exp (δ' / 2 * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ' / 2) * (B₁ * (L : ℝ) ^ (2 + 2) *
        Real.exp (δ' / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ' / 2) *
          ((Fintype.card κ : ℝ) ^ 2 * (B₃ * (L : ℝ) ^ (Fintype.card ι + 4) *
            (L : ℝ) ^ Fintype.card ι *
              (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₃ / 2))) * N)) ≤ C₂ * N := by
    calc _ ≤ B₁ * (L : ℝ) ^ (0 + 2) * Real.exp (δ' / 2 * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ' / 2) * (C₁ * N) :=
          mul_le_mul_of_nonneg_left hM₂C (by positivity)
      _ = (B₁ * (L : ℝ) ^ (0 + 2) * Real.exp (δ' / 2 * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ' / 2) * C₁) * N := by ring
      _ ≤ C₂ * N := mul_le_mul_of_nonneg_right hC₂ hN
  have hS2 : (fun q : (ι → ZMod n) × κ ↦ ((multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ
      ((averageOn univ L k Ω Q)ᴴ *ᵥ ((cornerGreenSq univ L k Ω U Q a)⁻¹ *ᵥ X))) ⟨q, mem_univ _⟩) =
      (multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ F₁ := by
    funext q
    rw [← hF₁S]
    exact congrFun (inv_multiscaleOperatorOn_univ_mulVec U Q a F₁) ⟨q, mem_univ _⟩
  have hH : (fun q : (ι → ZMod n) × κ ↦
      (multiscaleLandauMinimizer univ L k Ω U Q a *ᵥ X) ⟨q, mem_univ _⟩) =
      (multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ F₁) := by
    funext q
    have e1 : (multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ ((averageOn univ L k Ω Q)ᴴ *ᵥ
        ((cornerGreenSq univ L k Ω U Q a)⁻¹ *ᵥ X)) =
        fun y ↦ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ F₁) y.1 := by
      rw [← hF₁S]
      exact inv_multiscaleOperatorOn_univ_mulVec U Q a F₁
    have e2 : multiscaleLandauMinimizer univ L k Ω U Q a *ᵥ X =
        (multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ ((multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ
          ((averageOn univ L k Ω Q)ᴴ *ᵥ ((cornerGreenSq univ L k Ω U Q a)⁻¹ *ᵥ X))) := by
      simp only [multiscaleLandauMinimizer, ← mulVec_mulVec]
    rw [e2, e1]
    exact congrFun (inv_multiscaleOperatorOn_univ_mulVec U Q a _) ⟨q, mem_univ _⟩
  have h1 : layerScale L k Ω x ^ 2 * ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
      ((multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ ((averageOn univ L k Ω Q)ᴴ *ᵥ
        ((cornerGreenSq univ L k Ω U Q a)⁻¹ *ᵥ X))) ⟨q, mem_univ _⟩) x‖ ≤ C₁ * N := by
    rw [hS2]
    exact (hv₂ x).1.trans hM₂C
  refine ⟨h1, ?_, fun μ ↦ ?_, ?_⟩
  · rw [hH]
    have h := (hv₀ x).1
    rw [pow_zero, one_mul] at h
    exact h.trans hC₂N
  · rw [hH]
    have h := (hv₀ x).2 μ
    rw [Nat.zero_add 1, pow_one] at h
    exact h.trans hC₂N
  · have hlap := laplacianOn_mul_multiscaleLandauMinimizer univ hgeom hsupp
      (fun x _ ↦ mem_univ _) hB hKu
    have e3 : laplacianOn univ U *ᵥ (multiscaleLandauMinimizer univ L k Ω U Q a *ᵥ X) =
        (multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ ((averageOn univ L k Ω Q)ᴴ *ᵥ
          ((cornerGreenSq univ L k Ω U Q a)⁻¹ *ᵥ X)) -
        (averageOn univ L k Ω Q)ᴴ *ᵥ (cornerWeight univ L k Ω a *ᵥ X) := by
      have h := congrArg (fun M ↦ M *ᵥ X) hlap
      simp only [sub_mulVec, ← mulVec_mulVec] at h
      exact h
    have e4 : (fun q : (ι → ZMod n) × κ ↦ (laplacianOn univ U *ᵥ
        (multiscaleLandauMinimizer univ L k Ω U Q a *ᵥ X)) ⟨q, mem_univ _⟩) =
        (fun q : (ι → ZMod n) × κ ↦ ((multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ
          ((averageOn univ L k Ω Q)ᴴ *ᵥ ((cornerGreenSq univ L k Ω U Q a)⁻¹ *ᵥ X)))
            ⟨q, mem_univ _⟩) -
        (fun q : (ι → ZMod n) × κ ↦ ((averageOn univ L k Ω Q)ᴴ *ᵥ
          (cornerWeight univ L k Ω a *ᵥ X)) ⟨q, mem_univ _⟩) :=
      (congrArg (fun v : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ ↦
        fun q : (ι → ZMod n) × κ ↦ v ⟨q, mem_univ _⟩) e3).trans rfl
    have e5 : ∀ f g : (ι → ZMod n) × κ → ℂ,
        euclideanField (f - g) x = euclideanField f x - euclideanField g x := fun f g ↦ by
      have h := congrFun (map_sub (euclideanFieldLinearMap (ι → ZMod n) κ) f g) x
      simpa only [euclideanFieldLinearMap_apply, Pi.sub_apply] using h
    have hC := norm_averageOn_conjTranspose_cornerWeight_mulVec_le hgeom hsupp hent ha X hN hX x
    rw [e4, e5]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hℓx.le 2)).trans ?_
    rw [mul_add]
    refine (add_le_add h1 hC).trans (le_of_eq ?_)
    ring

end Source

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The right inverse `H′` of the averaging in weighted sup norms at every uniformly averaging
frame family** (T. Bałaban, CMP 99 (1985), 389, Section 3; CMP 99 (1985), 75, (1.92) and the bound
after (1.98)). If `Φ` is uniformly averaging at `(M₀, a, γ, ε₁, ϱ, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`,
and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` there are `C ≥ 0`, `ϱ₀`, `ε₂ > 0` and `ν₀`
such that on every torus with `M₀ ≤ L N`, `ν₀ ≤ N`, for every geometry separated by `ϱ₀`, contour
choice and field whose plaquettes are within `ε ℓ(p)^{-2}` of `1` (read through `φ`), `ε ≤ ε₂`,
with `G′`, `Q′`, `K`, `H′` on the whole torus for the represented field `ρ ∘ φ ∘ U` and the kernel
of `Φ`, every coarse datum with `‖X(j)‖ ≤ r ℓ_j^d` (sum normalisation) has
`ℓ(x)² ‖(G′ Q′* K⁻¹ X)(x)‖ ≤ C r`, `‖(H′ X)(x)‖ ≤ C r`, `ℓ(x) ‖(D_U H′ X)(x, μ)‖ ≤ C r` and
`ℓ(x)² ‖(Δ_U H′ X)(x)‖ ≤ C r`, in sup norms of colour vectors. Inputs:
`Multiscale.exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette`,
`IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq`,
`Multiscale.norm_multiscaleLandauMinimizer_mulVec_le_of_cell`. -/
theorem IsUniformAveragingFrame.exists_norm_multiscaleLandauMinimizer_mulVec_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ C ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ (X : CornerIndex L k Ω univ κ → ℂ) (r : ℝ), 0 ≤ r →
      (∀ j, ‖X j‖ ≤ r * layerScale L k Ω j.1.1 ^ Fintype.card ι) →
      ∀ x : ι → ZMod (towerSize L N K),
      layerScale L k Ω x ^ 2 * ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
          ((averageOn univ L k Ω
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)))ᴴ *ᵥ
          ((cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ X)))
            ⟨q, mem_univ _⟩) x‖ ≤ C * r ∧
      ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauMinimizer univ L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ X)
              ⟨q, mem_univ _⟩) x‖ ≤ C * r ∧
      (∀ μ : ι, layerScale L k Ω x * ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauMinimizer univ L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ X)
              ⟨q, mem_univ _⟩) (x, μ)‖ ≤ C * r) ∧
      layerScale L k Ω x ^ 2 * ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          (laplacianOn univ (fun l ↦ ρ (φ (U l))) *ᵥ
            (multiscaleLandauMinimizer univ L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ X))
                ⟨q, mem_univ _⟩) x‖ ≤ C * r := by
  classical
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₀, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨B₃, βK, ϱ₃, ε₃, hB₃, hβK, hε₃, hK⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  have hL0 : 0 < L := by omega
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg hd hlog
  have hT : 0 ≤ (8 * (Fintype.card ι : ℝ) + 16) * Real.log L := by positivity
  have hTβ : 0 ≤ (8 * (Fintype.card ι : ℝ) + 16) * Real.log L / βK := div_nonneg hT hβK.le
  have hTδ : 0 ≤ (8 * (Fintype.card ι : ℝ) + 16) * Real.log L / δ' := div_nonneg hT hδ'.le
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max ϱ (max ϱ₁ ϱ₃))
      (2 + (8 * (Fintype.card ι : ℝ) + 16) * Real.log L / βK +
        (8 * (Fintype.card ι : ℝ) + 16) * Real.log L / δ') := ⟨_, rfl⟩
  have hϱϱ₀ : ϱ ≤ ϱ₀ := by rw [hϱ₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hϱ₁ϱ₀ : ϱ₁ ≤ ϱ₀ := by
    rw [hϱ₀]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hϱ₃ϱ₀ : ϱ₃ ≤ ϱ₀ := by
    rw [hϱ₀]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hϱ₀' : 2 + (8 * (Fintype.card ι : ℝ) + 16) * Real.log L / βK +
      (8 * (Fintype.card ι : ℝ) + 16) * Real.log L / δ' ≤ ϱ₀ := by
    rw [hϱ₀]; exact le_max_right _ _
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have h3 : (8 * (Fintype.card ι : ℝ) + 16) * Real.log L ≤ (ϱ₀ - 1) * βK :=
    (div_le_iff₀ hβK).1 (by linarith)
  have h' : (8 * (Fintype.card ι : ℝ) + 16) * Real.log L ≤ (ϱ₀ - 1) * δ' :=
    (div_le_iff₀ hδ').1 (by linarith)
  have hrate : (2 * Fintype.card ι + 4) * Real.log L ≤ βK / 2 * (ϱ₀ - 1) := by linarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤ βK / 2 / 2 * (ϱ₀ - 1) := by linarith
  have hq : 4 * Real.log L ≤ δ' / 2 * (ϱ₀ - 1) := by linarith
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 2 / 2 * (ϱ₀ - 1) := by linarith
  have hS' : 0 ≤ layerSumConst (Fintype.card ι) L (δ' / 2) := layerSumConst_nonneg _ _ _
  have hS₃ : 0 ≤ layerSumConst (Fintype.card ι) L (βK / 2) := layerSumConst_nonneg _ _ _
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, B₁ * (L : ℝ) ^ (2 + 2) * Real.exp (δ' / 2 * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ' / 2) * ((Fintype.card κ : ℝ) ^ 2 *
        (B₃ * (L : ℝ) ^ (Fintype.card ι + 4) * (L : ℝ) ^ Fintype.card ι *
          (Fintype.card κ * layerSumConst (Fintype.card ι) L (βK / 2)))) = C₁ := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, B₁ * (L : ℝ) ^ (0 + 2) * Real.exp (δ' / 2 * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ' / 2) * C₁ = C₂ := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [← hC₁]; positivity
  have hC₂0 : 0 ≤ C₂ := by rw [← hC₂]; positivity
  have hκa : 0 ≤ (Fintype.card κ : ℝ) ^ 2 * a := by positivity
  refine ⟨C₁ + C₂ + (Fintype.card κ : ℝ) ^ 2 * a, ϱ₀,
      min (min ε₁ ε₃) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), ν₀, by positivity,
      by positivity, fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε
        hεε hU X r hr hX x ↦ ?_⟩
  have hsep' {t : ℝ} (ht : t ≤ ϱ₀) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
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
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) o ho ho' (fun l ↦ ρ (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  have hKu := hK N K k Ω hgeom hkK hM₀ (hsep' hϱ₃ϱ₀) o ho ho' F hF U ε hε hεb hU univ
    (fun x _ ↦ mem_univ x)
  have hBu := isUnit_multiscaleOperatorOn hgeom ha.le hγ hQ univ
  have key := norm_multiscaleLandauMinimizer_mulVec_le_of_cell hgeom hsep hϱ₀1 ha.le hQ.supp
    hQ.norm_apply_le hBu hKu.1 hB₁ hδ' hB₃ hβK hG hKu.2 hrate hcond hq hsum hC₁.le hC₂.le X hr hX
    x
  have hle₁ : C₁ * r ≤ (C₁ + C₂ + (Fintype.card κ : ℝ) ^ 2 * a) * r :=
    mul_le_mul_of_nonneg_right (by linarith) hr
  have hle₂ : C₂ * r ≤ (C₁ + C₂ + (Fintype.card κ : ℝ) ^ 2 * a) * r :=
    mul_le_mul_of_nonneg_right (by linarith) hr
  have hle₃ : (C₁ + (Fintype.card κ : ℝ) ^ 2 * a) * r ≤
      (C₁ + C₂ + (Fintype.card κ : ℝ) ^ 2 * a) * r :=
    mul_le_mul_of_nonneg_right (by linarith) hr
  exact ⟨key.1.trans hle₁, key.2.1.trans hle₂, fun μ ↦ (key.2.2.1 μ).trans hle₂,
    key.2.2.2.trans hle₃⟩

/-- **The right inverse `H′` of the averaging in weighted sup norms at the contour frames of the
tower** (the (0.4) instance of
`IsUniformAveragingFrame.exists_norm_multiscaleLandauMinimizer_mulVec_le`: the kernel
`contourFrame` of `levelFieldN`, i.e. `gaugeAverageKernel … ρ`, uniformly averaging by
`exists_isUniformAveragingFrame_contourFrame`, with `M₀ = 0`). For a unitary representation `ρ`
with `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, `L ≥ 2` and `a > 0`: on every coarse datum `‖X(j)‖ ≤ r ℓ_j^d`,
`ℓ² ‖G′ Q′* K⁻¹ X‖`, `‖H′ X‖`, `ℓ ‖D_U H′ X‖` and `ℓ² ‖Δ_U H′ X‖` are at most `C r`.
Exercises: (i) premise satisfiability of the frame premises of the general theorem (all of them
come from `exists_isUniformAveragingFrame_contourFrame` here); the premise on `ρ` holds for the
colour representation of `SU(n)` (`Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm`). -/
theorem exists_norm_multiscaleLandauMinimizer_contourFrame_mulVec_le
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ (X : CornerIndex L k Ω univ κ → ℂ) (r : ℝ), 0 ≤ r →
      (∀ j, ‖X j‖ ≤ r * layerScale L k Ω j.1.1 ^ Fintype.card ι) →
      ∀ x : ι → ZMod (towerSize L N K),
      layerScale L k Ω x ^ 2 * ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ contourFrame _ L N K F U (layer k Ω c) z ρ)) a)⁻¹ *ᵥ
          ((averageOn univ L k Ω
            (cellKernelMatrix L k Ω (fun c z ↦ contourFrame _ L N K F U (layer k Ω c) z ρ)))ᴴ *ᵥ
          ((cornerGreenSq univ L k Ω (fun l ↦ ρ (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ contourFrame _ L N K F U (layer k Ω c) z ρ)) a)⁻¹ *ᵥ
              X))) ⟨q, mem_univ _⟩) x‖ ≤ C * r ∧
      ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauMinimizer univ L k Ω (fun l ↦ ρ (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ contourFrame _ L N K F U (layer k Ω c) z ρ)) a *ᵥ
              X) ⟨q, mem_univ _⟩) x‖ ≤ C * r ∧
      (∀ μ : ι, layerScale L k Ω x * ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (U l)) *ᵥ
          fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauMinimizer univ L k Ω (fun l ↦ ρ (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ contourFrame _ L N K F U (layer k Ω c) z ρ)) a *ᵥ
              X) ⟨q, mem_univ _⟩) (x, μ)‖ ≤ C * r) ∧
      layerScale L k Ω x ^ 2 * ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          (laplacianOn univ (fun l ↦ ρ (U l)) *ᵥ
            (multiscaleLandauMinimizer univ L k Ω (fun l ↦ ρ (U l))
              (cellKernelMatrix L k Ω (fun c z ↦ contourFrame _ L N K F U (layer k Ω c) z ρ))
                a *ᵥ X)) ⟨q, mem_univ _⟩) x‖ ≤ C * r := by
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ
    hL ha
  obtain ⟨C, ϱ₀, ε₂, ν₀, hC, hε₂, H⟩ :=
    hΦ.exists_norm_multiscaleLandauMinimizer_mulVec_le hγ hε₁ (by positivity) hCρ hρ hL ha
  exact ⟨C, ϱ₀, ε₂, ν₀, hC, hε₂,
    fun N K _ k Ω hgeom hkK hν hsep o ho ho' F hF U ε hε hεε hU ↦
      H N K k Ω hgeom hkK (Nat.zero_le _) hν hsep o ho ho' F hF U ε hε hεε hU⟩

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.norm_inv_multiscaleOperator_mulVec_le_of_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_inv_multiscaleOperator_mulVec_le_of_cell

/-- info:
'LatticeGauge.Multiscale.norm_averageOn_conjTranspose_mulVec_le_of_sum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_averageOn_conjTranspose_mulVec_le_of_sum

/-- info:
'LatticeGauge.Multiscale.norm_averageOn_conjTranspose_cornerWeight_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_averageOn_conjTranspose_cornerWeight_mulVec_le

/-- info:
'LatticeGauge.Multiscale.norm_multiscaleLandauMinimizer_mulVec_le_of_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_multiscaleLandauMinimizer_mulVec_le_of_cell

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_multiscaleLandauMinimizer_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsUniformAveragingFrame.exists_norm_multiscaleLandauMinimizer_mulVec_le

/-- info:
'LatticeGauge.exists_norm_multiscaleLandauMinimizer_contourFrame_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_multiscaleLandauMinimizer_contourFrame_mulVec_le
