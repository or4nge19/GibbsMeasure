/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeDefectShift
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCellAverageShift
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefect

/-!
# The line sums of the gauge directions of the kernel of a second averaging

NO PRINTED COUNTERPART as a statement: internal steps toward the coercivity of the operator
`Δ_a(U)` of T. Bałaban, CMP 99 (1985), 389, (3.26), p. 395, with the print's averages
`Q'_j(U)` of (3.18)–(3.19), p. 393. The print's (3.115), p. 418 ("the average QA are invariant
with respect to gauge transformations λ satisfying Q'λ = 0") is the statement for the print's
line sums and averages together; here the line sums are the covariant model of (3.16), p. 393,
and the averages any averaging close to the covariant cell sum on every cell, so the gauge
directions are seen up to a small defect. Said first for every statement: the print's operator
is on `Ω₀` with Dirichlet conditions on its complement; here the first domain is the torus.

* `sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_gradient_sq_le`: for every gauge field
  and every gauge function `w`, `∑_b W_b ‖(Q (D_U w))_b‖² ≤ 24 d a ∑_x ℓ_x⁻⁴ ‖w x‖²` (the line sum
  of a gradient telescopes to the two block sums, `levelLineSum_torusDiffMatrix_mulVec`);
* `sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_sq_le_of_mem_ker_averageOn`: if an
  averaging `M` is within `δ ∑_{cell} ‖v‖` of a unitary rotation of the covariant cell sum on every
  cell (as the print's `Q'_j(U)` is:
  `exists_norm_gaugeAverageKernel_mulVec_sub_layerCellSumMatrix_mulVec_le`), the gauge directions
  of the kernel of `M'` have
  `∑_b W_b ‖(Q (D_U μ))_b‖² ≤ (4 e' (1 + C δ²) + 48 d a C δ²) ∑ ℓ⁻⁴ ‖μ‖²`,
  `e' = 24 d a ((d + 1)² L² κ₀)²` the defect of the covariant cell sum
  (`sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le`), `C` the constant
  of the right inverse of the covariant cell sum (`sum_norm_rightInverse_cornerGreenSq_sq_le`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The averaging energy of the gradient of every gauge function** (NO PRINTED COUNTERPART;
said first: the print's operator, CMP 99 (1985), 389, (3.26), p. 395, is on `Ω₀` with Dirichlet
conditions, here the first domain is the torus; the line sums are the covariant model of (3.16),
p. 393): for `L ≥ 2`, every gauge field `U` and every gauge function `w`,
`∑_b W_b ‖(Q (D_U w))_b‖² ≤ 24 d a ∑_x ℓ_x⁻⁴ ‖w x‖²`. The line sum of a gradient is the
transported block sum at the far end minus the block sum (`levelLineSum_torusDiffMatrix_mulVec`),
so no condition on `w` or on `U` enters; the blocks of a level bond have layers at most its
level (`sum_ite_isLevelBond_le`). -/
theorem sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_gradient_sq_le [DecidableEq κ]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) (hL : 2 ≤ L)
    (o : List ι) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {a : ℝ} (ha : 0 ≤ a)
    (w : (ι → ZMod n) × κ → ℂ) :
    ∑ b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
        levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
          ‖(levelLineSumMatrix univ o L k Ω U *ᵥ (torusDiffMatrix U *ᵥ w)) b‖ ^ 2 ≤
      24 * Fintype.card ι * a *
        ∑ x : (ι → ZMod n) × κ, (layerScale L k Ω x.1 ^ 4)⁻¹ * ‖w x‖ ^ 2 := by
  have hL0 : 0 < L := hgeom.one_le
  have hbond : ∀ j ∈ range (k + 1), ∀ y μ, IsLevelBond univ L k Ω j y μ →
      levelBondWeight (Fintype.card ι) L j a *
          ‖levelLineSum o L j U (torusDiffMatrix U *ᵥ w) y μ‖ ^ 2 ≤
        (6 * a * (((L : ℝ) ^ j) ^ 4)⁻¹) *
          (∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ‖euclideanField w x‖ ^ 2 +
            ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x =
              y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)), ‖euclideanField w x‖ ^ 2) := by
    intro j hj y μ hb
    obtain ⟨hyc, -, -, -, -⟩ := hb
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hLn : L ^ j ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
    have hLj : (0 : ℝ) < (L : ℝ) ^ j := by positivity
    -- the telescoped line sum
    have hfar : ‖∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y),
        ((blockTransport o L j U x * lineTransport U x μ (L ^ j) : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) (euclideanField w (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)))‖ ≤
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x =
          y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)), ‖euclideanField w x‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      rw [← sum_filter_blockCorner_add_pow_smul_single hL0 hLn
        (fun x ↦ ‖euclideanField w x‖) y μ]
      exact sum_congr rfl fun x _ ↦ Unitary.norm_map _ _
    have hnear : ‖levelBlockSum o L j U w y‖ ≤
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ‖euclideanField w x‖ := by
      rw [levelBlockSum]
      exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun x _ ↦ Unitary.norm_map _ _))
    have hfar0 : 0 ≤ ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x =
        y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)), ‖euclideanField w x‖ :=
      sum_nonneg fun _ _ ↦ norm_nonneg _
    have hnorm : ‖levelLineSum o L j U (torusDiffMatrix U *ᵥ w) y μ‖ ≤
        1 * (2 * ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x =
            y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)), ‖euclideanField w x‖ +
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ‖euclideanField w x‖) := by
      rw [levelLineSum_torusDiffMatrix_mulVec]
      refine (norm_sub_le _ _).trans ?_
      linarith
    have hcard : ∀ c : ι → ZMod n, blockCorner L j c = c →
        ((univ.filter fun x ↦ blockCorner L j x = c).card : ℝ) =
          ((L : ℝ) ^ j) ^ Fintype.card ι := by
      intro c hc
      have h := card_filter_blockCorner_eq hL0 hLn c
      rw [hc] at h
      rw [h]
      push_cast
      rfl
    have hyc' : blockCorner L j (y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
        y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) := by
      rw [blockCorner_add_pow_smul_single hL0 hLn, hyc]
    have hS := sq_sum_le_card_mul_sum_sq (s := univ.filter fun x ↦ blockCorner L j x = y)
      (f := fun x ↦ ‖euclideanField w x‖)
    have hS' := sq_sum_le_card_mul_sum_sq
      (s := univ.filter fun x ↦ blockCorner L j x = y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n))
      (f := fun x ↦ ‖euclideanField w x‖)
    rw [hcard y hyc] at hS
    rw [hcard _ hyc'] at hS'
    have hW : levelBondWeight (Fintype.card ι) L j a * ((L : ℝ) ^ j) ^ Fintype.card ι =
        a * (((L : ℝ) ^ j) ^ 4)⁻¹ := by
      have hLj' : (L : ℝ) ^ j ≠ 0 := hLj.ne'
      unfold levelBondWeight
      rw [pow_add]
      field_simp
    have h := levelBond_mul_sq_le_of_norm_le (W := levelBondWeight (Fintype.card ι) L j a)
      (by unfold levelBondWeight; positivity) (norm_nonneg _) hnorm hS hS'
    refine h.trans (le_of_eq ?_)
    rw [hW]
    ring
  rw [sum_mul_norm_levelLineSumMatrix_mulVec_sq, lineAverageEnergy]
  calc _ ≤ ∑ j ∈ range (k + 1), ∑ y, ∑ μ, (if IsLevelBond univ L k Ω j y μ then
        (6 * a * (((L : ℝ) ^ j) ^ 4)⁻¹) *
          (∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ‖euclideanField w x‖ ^ 2 +
            ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x =
              y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)), ‖euclideanField w x‖ ^ 2)
        else 0) := by
        refine sum_le_sum fun j hj ↦ sum_le_sum fun y _ ↦ sum_le_sum fun μ _ ↦ ?_
        split_ifs with hb
        · exact hbond j hj y μ hb
        · exact le_rfl
    _ ≤ ∑ j ∈ range (k + 1), (6 * a * (((L : ℝ) ^ j) ^ 4)⁻¹) *
          (2 * Fintype.card ι *
            ∑ x, (if layer k Ω x ≤ j then ‖euclideanField w x‖ ^ 2 else 0)) :=
        sum_ite_isLevelBond_le univ (fun j ↦ 6 * a * (((L : ℝ) ^ j) ^ 4)⁻¹)
          (fun j ↦ by positivity) (fun x ↦ ‖euclideanField w x‖ ^ 2) (fun x ↦ by positivity)
    _ = ∑ x, (12 * Fintype.card ι * a) * ‖euclideanField w x‖ ^ 2 *
          ∑ j ∈ range (k + 1), (if layer k Ω x ≤ j then (((L : ℝ) ^ j) ^ 4)⁻¹ else 0) := by
        simp only [mul_sum]
        refine sum_comm.trans (sum_congr rfl fun x _ ↦ sum_congr rfl fun j _ ↦ ?_)
        split_ifs <;> ring
    _ ≤ ∑ x, (12 * Fintype.card ι * a) * ‖euclideanField w x‖ ^ 2 *
          (2 * (((L : ℝ) ^ layer k Ω x) ^ 4)⁻¹) :=
        sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (sum_range_ite_inv_pow_four_le hL (layer k Ω x) k) (by positivity)
    _ = _ := by
        rw [mul_sum, Fintype.sum_prod_type]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq, mul_sum, sum_mul]
        refine sum_congr rfl fun i _ ↦ ?_
        simp only [layerScale]
        rw [show (euclideanField w x) i = w (x, i) from rfl]
        ring

/-- `sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_sq_le_of_mem_ker_averageOn` from the
plaquettes within `rP ℓ(y)` of a site `y` of positive layer, `rP ≥ d + 3`. -/
theorem sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_sq_le_of_mem_ker_averageOn_of_near
    [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) (hL : 2 ≤ L) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 2 * ((Fintype.card ι : ℝ) + 3) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {rP : ℝ} (hrP : (Fintype.card ι : ℝ) + 3 ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {a : ℝ} (ha : 0 ≤ a) {a₀ CG CK δ : ℝ} (hCG : 0 ≤ CG) (hCK : 0 ≤ CK)
    (hKu : IsUnit (cornerGreenSq univ L k Ω U (layerCellSumMatrix o L k Ω U) a₀))
    (hG2 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) a₀)⁻¹ *ᵥ f)) b‖ ^ 2 /
            layerScale L k Ω b.1.1 ^ 2 ≤
        CG * ∑ x, ‖f x‖ ^ 2)
    (hG1 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) a₀)⁻¹ *ᵥ f) x‖ ^ 2 /
          layerScale L k Ω x.1.1 ^ 4 ≤
        CG * ∑ x, ‖f x‖ ^ 2)
    (hG5 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) a₀)⁻¹ *ᵥ f) x‖ ^ 2 ≤
        CG * ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2)
    (hK : ∀ f : CornerIndex L k Ω univ κ → ℂ,
      ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
          ‖((cornerGreenSq univ L k Ω U (layerCellSumMatrix o L k Ω U) a₀)⁻¹ *ᵥ f) i‖ ^ 2 ≤
        CK * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4))
    {M : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hMQ : ∀ c, layerCorner L k Ω c = c → ∃ W : unitary (𝔼 →L[ℂ] 𝔼),
      ∀ v : (ι → ZMod n) × κ → ℂ,
        ‖euclideanField (M *ᵥ v) c -
            (W : 𝔼 →L[ℂ] 𝔼) (euclideanField (layerCellSumMatrix o L k Ω U *ᵥ v) c)‖ ≤
          δ * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖)
    (μ : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (hμ : averageOn univ L k Ω M *ᵥ μ = 0) :
    ∑ b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
        levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
          ‖(levelLineSumMatrix univ o L k Ω U *ᵥ
            ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ)) b‖ ^ 2 ≤
      (4 * (24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2) *
          (1 + CG ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CK * δ ^ 2) +
        2 * (24 * Fintype.card ι * a) * (CG ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CK * δ ^ 2)) *
        ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖μ x‖ ^ 2 := by
  -- the sums on the fields of `univ` are the sums on the fields
  have hΛ : ∀ l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖l x‖ ^ 2 =
        ∑ x : (ι → ZMod n) × κ, (layerScale L k Ω x.1 ^ 4)⁻¹ * ‖l ⟨x, mem_univ x.1⟩‖ ^ 2 :=
    fun l ↦ Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
      _ _ fun _ ↦ rfl
  have hdiff : ∀ l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      (torusDiffMatrix U).submatrix id Subtype.val *ᵥ l =
        torusDiffMatrix U *ᵥ fun x ↦ l ⟨x, mem_univ x.1⟩ :=
    fun l ↦ submatrix_mulVec_univ _ l
  refine Matrix.sum_mul_norm_mulVec_mulVec_sq_le_of_shift
    ((torusDiffMatrix U).submatrix id Subtype.val) (levelLineSumMatrix univ o L k Ω U)
    (fun b ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 a)
    (fun b ↦ by unfold levelBondWeight; positivity)
    (fun x ↦ (layerScale L k Ω x.1.1 ^ 4)⁻¹) (fun x ↦ by positivity)
    {l | averageOn univ L k Ω M *ᵥ l = 0}
    {l | averageOn univ L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ l = 0}
    (by positivity) (by positivity) ?_ ?_ ?_ μ hμ
  · -- the defect of the covariant cell sum on its kernel
    intro μ' hμ'
    rw [hdiff, hΛ]
    exact sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le_of_near hgeom
      hL ho ho' hsep hϱ hκ₀ hrP hU ha
        ((averageOn_univ_layerCellSumMatrix_mulVec_eq_zero_iff o U μ').1 hμ')
  · -- every gauge direction
    intro w
    rw [hdiff, hΛ]
    exact sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_gradient_sq_le hgeom hL o U ha _
  · -- the shift into the kernel of the covariant cell sum
    intro μ' hμ'
    have hM0 : ∀ c, layerCorner L k Ω c = c →
        euclideanField (M *ᵥ fun x ↦ μ' ⟨x, mem_univ x.1⟩) c = 0 := by
      intro c hc
      ext α
      have h := averageOn_univ_mulVec (L := L) (k := k) (Ω := Ω) M μ' ⟨(c, α), hc, mem_univ c⟩
      rw [show averageOn univ L k Ω M *ᵥ μ' = 0 from hμ'] at h
      simpa [euclideanField] using h.symm
    have hcell : ∀ c, layerCorner L k Ω c = c →
        ‖euclideanField (layerCellSumMatrix o L k Ω U *ᵥ fun x ↦ μ' ⟨x, mem_univ x.1⟩) c‖ ≤
          δ * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
            ‖euclideanField (fun x ↦ μ' ⟨x, mem_univ x.1⟩) x‖ := by
      intro c hc
      obtain ⟨W, hW⟩ := hMQ c hc
      have h := hW fun x ↦ μ' ⟨x, mem_univ x.1⟩
      rwa [hM0 c hc, zero_sub, norm_neg, Unitary.norm_map] at h
    have hcmp := sum_norm_averageOn_mulVec_sq_div_le_of_cell hgeom
      (layerCellSumMatrix o L k Ω U) μ' hcell
    have h1 := (sum_norm_rightInverse_cornerGreenSq_sq_le hgeom
      (fun b y h ↦ layerCellSumMatrix_apply_ne_zero h)
      (fun b y ↦ norm_layerCellSumMatrix_apply_le b y) univ hCG hG2 hG1 hG5 hK
      (averageOn univ L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ μ')).1
    have hm : 0 ≤ CG ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CK := by positivity
    refine ⟨(multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) a₀)⁻¹ *ᵥ
        ((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) a₀)⁻¹ *ᵥ
          ((averageOn univ L k Ω (layerCellSumMatrix o L k Ω U))ᴴ *ᵥ
            ((cornerGreenSq univ L k Ω U (layerCellSumMatrix o L k Ω U) a₀)⁻¹ *ᵥ
              (averageOn univ L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ μ')))), ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, mulVec_sub,
        averageOn_mulVec_rightInverse_cornerGreenSq univ _ hKu, sub_self]
    · exact (sum_congr rfl fun x _ ↦ by rw [inv_mul_eq_div]).trans_le
        (h1.trans ((mul_le_mul_of_nonneg_left hcmp hm).trans_eq (by ring)))

/-- **The averaging energy of the gauge directions of the kernel of a second averaging** (NO
PRINTED COUNTERPART; said first: the print's operator, CMP 99 (1985), 389, (3.26), p. 395, is on
`Ω₀` with Dirichlet conditions, here the first domain is the torus; the line sums are the
covariant model of (3.16), p. 393, not the print's `Q_j(U)`). Let `M` be an averaging of the cells
within `δ ∑_{cell c} ‖v‖` of a unitary rotation of the covariant cell sum on the cell of every
corner `c` (the print's `Q'_j(U)` of (3.19), p. 393:
`exists_norm_gaugeAverageKernel_mulVec_sub_layerCellSumMatrix_mulVec_le`), and let the Green
function of the covariant cell sum at a coupling `a₀` have the scale bounds `hG1`, `hG2`, `hG5`
with `C_G`, its `K⁻¹` the weighted bound `C_K`. Under the hypotheses of
`sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_torusDiffMatrix_sq_le` (plaquettes within
`κ₀ ℓ(p)⁻²`, separation `ϱ ≥ 2 (d + 3) L`), every gauge function `μ` with `M' μ = 0` has
`∑_b W_b ‖(Q (D_U μ))_b‖² ≤ (4 e' (1 + C δ²) + 48 d a C δ²) ∑ ℓ⁻⁴ ‖μ‖²`,
`e' = 24 d a ((d + 1)² L² κ₀)²`, `C = C_G² m² C_K`: the defect `hQX` of
`Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect` on the kernel of `M'`. -/
theorem sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_sq_le_of_mem_ker_averageOn
    [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) (hL : 2 ≤ L) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 2 * ((Fintype.card ι : ℝ) + 3) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {a : ℝ} (ha : 0 ≤ a) {a₀ CG CK δ : ℝ} (hCG : 0 ≤ CG) (hCK : 0 ≤ CK)
    (hKu : IsUnit (cornerGreenSq univ L k Ω U (layerCellSumMatrix o L k Ω U) a₀))
    (hG2 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ b, ‖((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
          ((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) a₀)⁻¹ *ᵥ f)) b‖ ^ 2 /
            layerScale L k Ω b.1.1 ^ 2 ≤
        CG * ∑ x, ‖f x‖ ^ 2)
    (hG1 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) a₀)⁻¹ *ᵥ f) x‖ ^ 2 /
          layerScale L k Ω x.1.1 ^ 4 ≤
        CG * ∑ x, ‖f x‖ ^ 2)
    (hG5 : ∀ f : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      ∑ x, ‖((multiscaleOperatorOn univ L k Ω U (layerCellSumMatrix o L k Ω U) a₀)⁻¹ *ᵥ f) x‖ ^ 2 ≤
        CG * ∑ x, layerScale L k Ω x.1.1 ^ 4 * ‖f x‖ ^ 2)
    (hK : ∀ f : CornerIndex L k Ω univ κ → ℂ,
      ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
          ‖((cornerGreenSq univ L k Ω U (layerCellSumMatrix o L k Ω U) a₀)⁻¹ *ᵥ f) i‖ ^ 2 ≤
        CK * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4))
    {M : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hMQ : ∀ c, layerCorner L k Ω c = c → ∃ W : unitary (𝔼 →L[ℂ] 𝔼),
      ∀ v : (ι → ZMod n) × κ → ℂ,
        ‖euclideanField (M *ᵥ v) c -
            (W : 𝔼 →L[ℂ] 𝔼) (euclideanField (layerCellSumMatrix o L k Ω U *ᵥ v) c)‖ ≤
          δ * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖)
    (μ : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (hμ : averageOn univ L k Ω M *ᵥ μ = 0) :
    ∑ b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
        levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
          ‖(levelLineSumMatrix univ o L k Ω U *ᵥ
            ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ μ)) b‖ ^ 2 ≤
      (4 * (24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2) *
          (1 + CG ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CK * δ ^ 2) +
        2 * (24 * Fintype.card ι * a) * (CG ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CK * δ ^ 2)) *
        ∑ x, (layerScale L k Ω x.1.1 ^ 4)⁻¹ * ‖μ x‖ ^ 2 :=
  sum_levelBondWeight_mul_norm_levelLineSumMatrix_mulVec_sq_le_of_mem_ker_averageOn_of_near
    hgeom hL ho ho' hsep hϱ hκ₀ le_rfl (fun p _ ↦ hU p) ha hCG hCK hKu hG2 hG1 hG5 hK hMQ μ hμ

end LatticeGauge.Multiscale
