/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenWalk
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCover
public import GibbsMeasure.Model.LatticeGauge.MultiscaleBlockGreen
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.DirichletBound

/-!
# The bounds of the walk expansion of `G'`

T. Bałaban, CMP 99 (1985), 389, Sect. C, (3.89)–(3.90): the defects `K(h_□) G'_□ h_□` of the
parametrix of `G'` are small, `O(M⁻¹)`, and `G'` is the convergent sum of the walk terms.

* `circleDist_sub_le_of_layerCorner_eq`: two sites of one cell are within `2 L^k` in every
  direction.
* `circleDist_sub_le_of_multiscaleOperator_ne_zero`: the entries of the torus operator
  `Dᴴ D + Q'ᴴ W Q'` join sites within `2 L^k` in every direction (a bond, or a cell).
* `exists_card_le_lie_cutoffDiagonal_mul_mul_eq_zero`: **the defect count**: if the cells have
  side at most `s / 8`, every row meets at most `2^d` of the defects `⁅h_c, Δ'_a⁆ G_c h_c`.
-/

@[expose] public section

open Finset Matrix Parametrix PEquiv SimpleGraph
open scoped NNReal

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

omit [Fintype ι] [DecidableEq ι] in
/-- The distance on the circle of the class of a natural number is at most that number. -/
theorem circleDist_natCast_le (m : ℕ) : circleDist (m : ZMod n) ≤ m := by
  rw [circleDist, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast]
  exact (min_le_left _ _).trans (Nat.mod_le _ _)

omit [DecidableEq ι] in
/-- A site is within `L^k` of the corner of its cell in every direction. -/
theorem circleDist_sub_layerCorner_lt (hL : 1 ≤ L) (x : ι → ZMod n) (μ : ι) :
    circleDist (x μ - layerCorner L k Ω x μ) < L ^ k := by
  rw [layerCorner, blockCorner_apply_eq_sub, sub_sub_cancel]
  calc circleDist (((x μ).val % L ^ layer k Ω x : ℕ) : ZMod n)
      ≤ (x μ).val % L ^ layer k Ω x := circleDist_natCast_le _
    _ < L ^ layer k Ω x := Nat.mod_lt _ (pow_pos hL _)
    _ ≤ L ^ k := Nat.pow_le_pow_right hL (layer_le k Ω x)

omit [DecidableEq ι] in
/-- **Two sites of one cell are within `2 L^k` in every direction.** -/
theorem circleDist_sub_le_of_layerCorner_eq (hL : 1 ≤ L) {x y : ι → ZMod n}
    (h : layerCorner L k Ω x = layerCorner L k Ω y) (μ : ι) :
    circleDist (x μ - y μ) ≤ 2 * L ^ k := by
  have h1 := circleDist_sub_layerCorner_lt (k := k) (Ω := Ω) hL x μ
  have h2 := circleDist_sub_layerCorner_lt (k := k) (Ω := Ω) hL y μ
  have h3 := circleDist_sub_le (x μ) (layerCorner L k Ω x μ) (y μ)
  have h4 : circleDist (layerCorner L k Ω x μ - y μ) =
      circleDist (y μ - layerCorner L k Ω y μ) := by
    rw [h, ← neg_sub, circleDist_neg]
  omega

omit [Fintype ι] in
/-- A coordinate of a unit vector is within `1` of `0`. -/
theorem circleDist_single_apply_le (ν μ : ι) :
    circleDist ((Pi.single ν (1 : ZMod n) : ι → ZMod n) μ) ≤ 1 := by
  by_cases hμ : μ = ν
  · subst hμ
    rw [Pi.single_eq_same, ← Nat.cast_one]
    exact circleDist_natCast_le 1
  · rw [Pi.single_eq_of_ne hμ, ← Nat.cast_zero]
    exact (circleDist_natCast_le 0).trans (Nat.zero_le 1)

/-- **The entries of the torus operator are local**: if `(Dᴴ D + Qᴴ W Q) x y ≠ 0` for an averaging
`Q` reading each cell on its sites, the sites of `x` and `y` are within `2 L^k` in every
direction (they are joined by a bond, or lie in one cell). -/
theorem circleDist_sub_le_of_multiscaleOperator_ne_zero (hL : 1 ≤ L)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (a : ℝ)
    {x y : (ι → ZMod n) × κ} (h : multiscaleOperator L k Ω U Q a x y ≠ 0) (μ : ι) :
    circleDist (x.1 μ - y.1 μ) ≤ 2 * L ^ k := by
  rw [multiscaleOperator, multiscaleOperatorW, Matrix.add_apply] at h
  by_cases hD : ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) x y = 0
  · rw [hD, zero_add, Matrix.mul_apply] at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [mul_diagonal, conjTranspose_apply] at hb
    have hx : Q b x ≠ 0 := fun h0 ↦ hb (by simp [h0])
    have hy : Q b y ≠ 0 := fun h0 ↦ hb (by simp [h0])
    exact circleDist_sub_le_of_layerCorner_eq hL ((hsupp b x hx).trans (hsupp b y hy).symm) μ
  · rw [Matrix.mul_apply] at hD
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hD
    rw [conjTranspose_apply] at hb
    have hx : torusDiffMatrix U b x ≠ 0 := fun h0 ↦ hb (by simp [h0])
    have hy : torusDiffMatrix U b y ≠ 0 := fun h0 ↦ hb (by simp [h0])
    have hxs : x.1 = b.1.1 ∨ x.1 = b.1.1 + Pi.single b.1.2 1 := by
      by_contra hc
      push Not at hc
      exact hx (torusDiffMatrix_apply_eq_zero U hc.1 hc.2)
    have hys : y.1 = b.1.1 ∨ y.1 = b.1.1 + Pi.single b.1.2 1 := by
      by_contra hc
      push Not at hc
      exact hy (torusDiffMatrix_apply_eq_zero U hc.1 hc.2)
    have h1 := circleDist_single_apply_le (n := n) b.1.2 μ
    have hk : 1 ≤ 2 * L ^ k := by
      have := Nat.one_le_pow k L hL
      omega
    have h0 : circleDist (0 : ZMod n) ≤ 2 * L ^ k := by
      rw [← Nat.cast_zero]
      exact (circleDist_natCast_le 0).trans (Nat.zero_le _)
    rcases hxs with hx' | hx' <;> rcases hys with hy' | hy' <;> rw [hx', hy'] <;>
      try simp only [Pi.add_apply]
    · rw [sub_self]
      exact h0
    · rw [sub_add_cancel_left, circleDist_neg]
      exact h1.trans hk
    · rw [add_sub_cancel_left]
      exact h1.trans hk
    · rw [sub_self]
      exact h0

/-- **The defect count** (T. Bałaban, CMP 99 (1985), 389, (3.90): the walks have steps between
intersecting cubes): on `(ℤ/n)^ι`, `n = s N'`, `N' ≥ 2`, if the cells have side at most `s / 8`
(`8 L^k ≤ s`), every row meets at most `2^d` of the defects `⁅h_c, B⁆ G_c h_c`,
`B = Dᴴ D + Qᴴ W Q`, for every family of matrices `G` and every averaging `Q` reading each cell on
its sites. -/
theorem exists_card_le_lie_cutoffDiagonal_mul_mul_eq_zero (hL : 1 ≤ L)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (a : ℝ) {s N' : ℕ} [NeZero N']
    (hn : s * N' = n) (hs : 0 < s) (hN' : 2 ≤ N') (hsL : 8 * L ^ k ≤ s)
    (G : (ι → ZMod N') → Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (x : (ι → ZMod n) × κ) :
    ∃ T : Finset (ι → ZMod N'), T.card ≤ 2 ^ Fintype.card ι ∧ ∀ c ∉ T, ∀ y,
      (⁅cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1),
          multiscaleOperator L k Ω U Q a⁆ * G c *
        cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1)) x y = 0 := by
  have hR : 4 * (2 * (L : ℝ) ^ k) ≤ s := by
    have : ((8 * L ^ k : ℕ) : ℝ) ≤ s := by exact_mod_cast hsL
    push_cast at this
    linarith
  obtain ⟨T, hT, h0⟩ := exists_card_le_cosCubePartition_eq_zero hn hs hN' x.1 hR
  refine ⟨T, hT, fun c hc y ↦ ?_⟩
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine sum_eq_zero fun z _ ↦ ?_
  rw [cutoffDiagonal, lie_diagonal_apply]
  by_cases hB : multiscaleOperator L k Ω U Q a x z = 0
  · simp [hB]
  · have hz := circleDist_sub_le_of_multiscaleOperator_ne_zero hL hsupp a hB
    have hxz : cosCubePartition s c x.1 = 0 := h0 c hc x.1 fun μ ↦ by
      exact_mod_cast circleDist_sub_le_of_layerCorner_eq hL
        (rfl : layerCorner L k Ω x.1 = layerCorner L k Ω x.1) μ
    have hzz : cosCubePartition s c z.1 = 0 := h0 c hc z.1 fun μ ↦ by exact_mod_cast hz μ
    simp [hxz, hzz]

/-! ### The row norm of the torus operator -/

/-- `‖D‖ ≤ m + 1` in the row norm (`m` colours). -/
theorem weightedRowNorm_torusDiffMatrix_le
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) :
    weightedRowNorm 1 (torusDiffMatrix U) ≤ Fintype.card κ + 1 :=
  weightedRowNorm_one_le_of_sum_norm_le fun b ↦ by
    exact_mod_cast sum_norm_covariantDiffMatrix_apply_le _ _ U b

/-- `‖Dᴴ‖ ≤ d (m + 1)` in the row norm. -/
theorem weightedRowNorm_conjTranspose_torusDiffMatrix_le
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) :
    weightedRowNorm 1 (torusDiffMatrix U)ᴴ ≤ Fintype.card ι * (Fintype.card κ + 1) :=
  weightedRowNorm_one_le_of_sum_norm_le fun y ↦ by
    simp only [conjTranspose_apply, norm_star]
    exact_mod_cast sum_norm_covariantDiffMatrix_apply_le' _ _ U y

omit [DecidableEq κ] in
/-- **A cell has at most `L^{k d} m` field indices.** -/
theorem card_filter_layerCorner_eq_le (hL : 1 ≤ L) (c : ι → ZMod n) :
    (univ.filter fun x : (ι → ZMod n) × κ ↦ layerCorner L k Ω x.1 = c).card ≤
      L ^ (k * Fintype.card ι) * Fintype.card κ := by
  classical
  calc (univ.filter fun x : (ι → ZMod n) × κ ↦ layerCorner L k Ω x.1 = c).card
      ≤ (univ.image fun r : (ι → Fin (L ^ k)) × κ ↦
          (c + fun μ ↦ ((r.1 μ : ℕ) : ZMod n), r.2)).card := by
        refine card_le_card fun x hx ↦ ?_
        rw [mem_filter] at hx
        rw [mem_image]
        refine ⟨(fun μ ↦ ⟨(x.1 μ).val % L ^ layer k Ω x.1, (Nat.mod_lt _ (pow_pos hL _)).trans_le
          (Nat.pow_le_pow_right hL (layer_le k Ω x.1))⟩, x.2), mem_univ _, ?_⟩
        refine Prod.ext ?_ rfl
        funext μ
        simp only [Pi.add_apply]
        rw [← hx.2, layerCorner, blockCorner_apply_eq_sub, sub_add_cancel]
    _ ≤ Fintype.card ((ι → Fin (L ^ k)) × κ) := card_image_le.trans_eq card_univ
    _ = L ^ (k * Fintype.card ι) * Fintype.card κ := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_mul]

omit [DecidableEq κ] in
/-- `‖Q‖ ≤ L^{k d} m` in the row norm, for an averaging reading each cell on its sites with
entries at most `1`. -/
theorem weightedRowNorm_averaging_le (hL : 1 ≤ L)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1) :
    weightedRowNorm 1 Q ≤ L ^ (k * Fintype.card ι) * Fintype.card κ := by
  classical
  have h := weightedRowNorm_le_card_mul (w := 1) (A := Q) (E := 1)
    (K := L ^ (k * Fintype.card ι) * Fintype.card κ) (fun b ↦
      ⟨univ.filter fun y : (ι → ZMod n) × κ ↦ layerCorner L k Ω y.1 = b.1,
        card_filter_layerCorner_eq_le hL b.1, fun y hy ↦ by
          by_contra h0
          exact hy (mem_filter.2 ⟨mem_univ _, hsupp b y h0⟩)⟩)
    fun b y ↦ by
      rw [Pi.one_apply, Pi.one_apply, one_mul, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
      exact hent b y
  rw [mul_one] at h
  exact_mod_cast h

omit [DecidableEq κ] in
/-- `‖Qᴴ‖ ≤ m` in the row norm, for an averaging reading each cell on its sites with entries at
most `1`. -/
theorem weightedRowNorm_conjTranspose_averaging_le
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1) :
    weightedRowNorm 1 Qᴴ ≤ Fintype.card κ := by
  classical
  have h := weightedRowNorm_le_card_mul (w := 1) (A := Qᴴ) (E := 1) (K := Fintype.card κ)
    (fun y ↦ ⟨univ.image fun i : κ ↦ (layerCorner L k Ω y.1, i),
      card_image_le.trans_eq card_univ, fun b hb ↦ by
        rw [conjTranspose_apply]
        by_contra h0
        refine hb (mem_image.2 ⟨b.2, mem_univ _, ?_⟩)
        rw [hsupp b y fun h1 ↦ h0 (by rw [h1, star_zero])]⟩)
    fun y b ↦ by
      rw [Pi.one_apply, Pi.one_apply, one_mul, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one,
        conjTranspose_apply, norm_star]
      exact hent b y
  rw [mul_one] at h
  exact h

/-- The cell weights `a ℓ^{-2-d}` are at most `a`. -/
theorem weightedRowNorm_diagonal_cellWeight_le (hL : 1 ≤ L) {a : ℝ} (ha : 0 ≤ a) :
    weightedRowNorm 1 (diagonal fun b : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ)) ≤
      a.toNNReal := by
  have h := weightedRowNorm_le_card_mul (w := 1)
    (A := diagonal fun b : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ)) (K := 1)
    (E := a.toNNReal) (fun b ↦ ⟨{b}, card_singleton b |>.le, fun y hy ↦
      diagonal_apply_ne _ (Ne.symm (notMem_singleton.1 hy))⟩) fun b y ↦ by
      rw [Pi.one_apply, Pi.one_apply, one_mul]
      by_cases hby : b = y
      · subst hby
        rw [diagonal_apply_eq, ← NNReal.coe_le_coe, coe_nnnorm, Complex.norm_real,
          Real.norm_eq_abs, Real.coe_toNNReal _ ha, cellWeight, abs_of_nonneg (div_nonneg ha
            (pow_nonneg (layerScale_pos hL _).le _))]
        exact div_le_self ha (one_le_pow₀ (one_le_layerScale hL _))
      · rw [diagonal_apply_ne _ hby, nnnorm_zero]
        exact bot_le
  rw [Nat.cast_one, one_mul] at h
  exact h

/-- **The row norm of the torus operator** `B = Dᴴ D + Qᴴ W Q`:
`‖B‖ ≤ d (m + 1)² + m a L^{k d} m`, `m` colours, for an averaging reading each cell on its sites
with entries at most `1`, uniformly in the volume and the field. -/
theorem weightedRowNorm_multiscaleOperator_le (hL : 1 ≤ L)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) :
    weightedRowNorm 1 (multiscaleOperator L k Ω U Q a) ≤
      Fintype.card ι * (Fintype.card κ + 1) * (Fintype.card κ + 1) +
        Fintype.card κ * a.toNNReal * (L ^ (k * Fintype.card ι) * Fintype.card κ) := by
  rw [multiscaleOperator, multiscaleOperatorW]
  refine weightedRowNorm_add_le.trans (add_le_add ?_ ?_)
  · exact (weightedRowNorm_mul_le (w₂ := 1) (w₃ := 1) (fun _ _ _ ↦ by simp) _ _).trans
      (mul_le_mul' (weightedRowNorm_conjTranspose_torusDiffMatrix_le U)
        (weightedRowNorm_torusDiffMatrix_le U))
  · exact (weightedRowNorm_mul_le (w₂ := 1) (w₃ := 1) (fun _ _ _ ↦ by simp) _ _).trans
      (mul_le_mul' ((weightedRowNorm_mul_le (w₂ := 1) (w₃ := 1) (fun _ _ _ ↦ by simp) _ _).trans
        (mul_le_mul' (weightedRowNorm_conjTranspose_averaging_le hsupp hent)
          (weightedRowNorm_diagonal_cellWeight_le hL ha)))
        (weightedRowNorm_averaging_le hL hsupp hent))

/-! ### The local propagators, the defects and the expansion -/

section Bounds

open scoped Matrix.Norms.L2Operator

local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [DecidableEq ι] [NeZero n] in
/-- The cells have side at most `L^k`. -/
theorem layerScale_le_pow (hL : 1 ≤ L) (x : ι → ZMod n) : layerScale L k Ω x ≤ (L : ℝ) ^ k :=
  pow_le_pow_right₀ (by exact_mod_cast hL) (layer_le k Ω x)

/-- **The row norm of a Dirichlet local propagator** `G'_□` (T. Bałaban, CMP 99 (1985), 389,
(3.42), in the row norm): for every domain `S`, the inverse of `multiscaleOperatorOn S` extended by
zero has row norm at most `L^{k d} m (1 - s)⁻¹ e^{4 d ε} L^{2k} γ⁻¹ c_ε`, `c_ε = layerSumConst`,
`s = multiscaleError < 1`, uniformly in the volume, the field and `S`: the `L²` block decay
`blockNorm_inv_multiscaleOperatorOn_le`, each block row read with at most `L^{k d} m` columns per
block, summed over the corners with `sum_exp_neg_layerDist_corner_le`. -/
theorem weightedRowNorm_chartInverse_multiscaleOperator_le (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} (ha : 0 ≤ a) {γ : ℝ}
    (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ε : ℝ} (hε : 0 < ε) (hE : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ε / 2 * (ϱ - 1)) (S : Finset (ι → ZMod n)) :
    (weightedRowNorm 1 (chartInverse (ofInjOn
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) univ Subtype.val_injective.injOn)
        ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val)) : ℝ) ≤
      (L ^ (k * Fintype.card ι) * Fintype.card κ : ℕ) *
        ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
          Real.exp (4 * Fintype.card ι * ε) * ((L : ℝ) ^ k * (L : ℝ) ^ k / γ) *
          layerSumConst (Fintype.card ι) L ε) := by
  have hL := hgeom.one_le
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε := by linarith
  have hC0 : 0 ≤ (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
      Real.exp (4 * Fintype.card ι * ε) * ((L : ℝ) ^ k * (L : ℝ) ^ k / γ) :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 hs1.le) (Real.exp_pos _).le)
      (div_nonneg (by positivity) hγ.le)
  have hB0 : 0 ≤ ((L ^ (k * Fintype.card ι) * Fintype.card κ : ℕ) : ℝ) *
      ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * ((L : ℝ) ^ k * (L : ℝ) ^ k / γ) *
        layerSumConst (Fintype.card ι) L ε) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC0 (layerSumConst_pos _ L hL hε).le)
  have hp : ∀ y' : ι → ZMod n, (univ.filter fun b : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
      layerCorner L k Ω b.1.1 = y').card ≤ L ^ (k * Fintype.card ι) * Fintype.card κ :=
    fun y' ↦ calc (univ.filter fun b : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
          layerCorner L k Ω b.1.1 = y').card
        = ((univ.filter fun b : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦
            layerCorner L k Ω b.1.1 = y').map (Function.Embedding.subtype _)).card :=
          (card_map _).symm
      _ ≤ (univ.filter fun x : (ι → ZMod n) × κ ↦ layerCorner L k Ω x.1 = y').card :=
          card_le_card fun x hx ↦ by
            obtain ⟨b, hb, rfl⟩ := mem_map.1 hx
            exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hb).2⟩
      _ ≤ L ^ (k * Fintype.card ι) * Fintype.card κ := card_filter_layerCorner_eq_le hL y'
  refine (NNReal.coe_le_coe.2 (weightedRowNorm_chartInverse_ofInjOn_val_le 1 _)).trans ?_
  have hR : Ring.inverse ((multiscaleOperator L k Ω U Q a).submatrix
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) Subtype.val) =
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹ := by
    rw [nonsing_inv_eq_ringInverse]
    rfl
  rw [hR, ← Real.coe_toNNReal _ hB0, NNReal.coe_le_coe]
  refine weightedRowNorm_le_iff.2 fun x ↦ ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hB0]
  push_cast [Pi.one_apply, one_mul, coe_nnnorm]
  refine (sum_norm_apply_le_card_mul_sum_l2_blockNorm
    (fun b : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω b.1.1)
    (fun b : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω b.1.1) _ hp x).trans ?_
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hcc : layerCorner L k Ω (layerCorner L k Ω x.1.1) = layerCorner L k Ω x.1.1 :=
    layerCorner_layerCorner hL hgeom.nested hgeom.block _
  rw [← sum_subset (subset_univ (univ.filter fun y' : ι → ZMod n ↦ layerCorner L k Ω y' = y'))
    fun y' _ hy' ↦ l2_blockNorm_eq_zero_of_apply_eq_zero fun _ b _ hb ↦ absurd
      (by rw [← hb]; exact layerCorner_layerCorner hL hgeom.nested hgeom.block _)
      fun h ↦ hy' (mem_filter.2 ⟨mem_univ _, h⟩)]
  calc ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦ layerCorner L k Ω y' = y'),
        blockNorm (fun b : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω b.1.1)
          (fun b : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ layerCorner L k Ω b.1.1)
          (multiscaleOperatorOn S L k Ω U Q a)⁻¹ (layerCorner L k Ω x.1.1) y'
      ≤ ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦ layerCorner L k Ω y' = y'),
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
          Real.exp (4 * Fintype.card ι * ε) * ((L : ℝ) ^ k * (L : ℝ) ^ k / γ) *
          Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x.1.1) y')) := by
        refine sum_le_sum fun y' hy' ↦ (blockNorm_inv_multiscaleOperatorOn_le hgeom ha hγ hQ S
          hε.le hE hcc (mem_filter.1 hy').2).trans ?_
        have hℓ : layerScale L k Ω (layerCorner L k Ω x.1.1) * layerScale L k Ω y' / γ ≤
            (L : ℝ) ^ k * (L : ℝ) ^ k / γ :=
          div_le_div_of_nonneg_right (mul_le_mul (layerScale_le_pow hL _) (layerScale_le_pow hL _)
            (layerScale_pos hL _).le (by positivity)) hγ.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ
          (mul_nonneg (inv_nonneg.2 hs1.le) (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
          Real.exp (4 * Fintype.card ι * ε) * ((L : ℝ) ^ k * (L : ℝ) ^ k / γ) *
          ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦ layerCorner L k Ω y' = y'),
            Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x.1.1) y')) :=
        (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_exp_neg_layerDist_corner_le hgeom hϱ hsep hε le_rfl hcond _) hC0

/-- **(3.89): the defects are small** (T. Bałaban, CMP 99 (1985), 389, (3.89),
`|K(h_□) G'_□ h_□| ≤ O(M⁻¹)`, in the row norm): for the cutoff `h_c` of a cube of side `s` and
the local propagator `G_c` of any domain `S c`,
`‖⁅h_c, B⁆ G_c h_c‖ ≤ (π / s) d 2 L^k ‖B‖ ‖G_c‖`, with the bounds
`weightedRowNorm_multiscaleOperator_le` of `B` and
`weightedRowNorm_chartInverse_multiscaleOperator_le` of `G_c`: the factor `1 / s` is the
print's `M⁻¹` (the cube side `s` against the cell side at most `L^k`), the constant is uniform in
the volume, the field, the cube and the domain. -/
theorem weightedRowNorm_lie_cutoffDiagonal_chartInverse_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} (ha : 0 ≤ a) {γ : ℝ}
    (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ε : ℝ} (hε : 0 < ε) (hE : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ε / 2 * (ϱ - 1)) {s N' : ℕ}
    (S : (ι → ZMod N') → Finset (ι → ZMod n)) (c : ι → ZMod N') :
    (weightedRowNorm 1
        (⁅cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1),
            multiscaleOperator L k Ω U Q a⁆ *
          chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
            Subtype.val_injective.injOn)
            ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1)) : ℝ) ≤
      Real.pi / s * (Fintype.card ι * (2 * (L : ℝ) ^ k)) *
        (Fintype.card ι * (Fintype.card κ + 1) * (Fintype.card κ + 1) +
          Fintype.card κ * a * (L ^ (k * Fintype.card ι) * Fintype.card κ)) *
        ((L ^ (k * Fintype.card ι) * Fintype.card κ : ℕ) *
          ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
            Real.exp (4 * Fintype.card ι * ε) * ((L : ℝ) ^ k * (L : ℝ) ^ k / γ) *
            layerSumConst (Fintype.card ι) L ε)) := by
  have hL := hgeom.one_le
  have he0 : 0 ≤ Real.pi / s * (Fintype.card ι * (2 * (L : ℝ) ^ k)) := by positivity
  have hvar : ∀ x y, multiscaleOperator L k Ω U Q a x y ≠ 0 →
      |cosCubePartition s c x.1 - cosCubePartition s c y.1| ≤
        (Real.pi / s * (Fintype.card ι * (2 * (L : ℝ) ^ k))).toNNReal := fun x y hxy ↦ by
    rw [Real.coe_toNNReal _ he0]
    refine (abs_cosCubePartition_sub_le s c x.1 y.1).trans
      (mul_le_mul_of_nonneg_left ?_ (div_nonneg Real.pi_pos.le (Nat.cast_nonneg _)))
    calc ∑ μ, (circleDist (x.1 μ - y.1 μ) : ℝ) ≤ ∑ _μ : ι, 2 * (L : ℝ) ^ k :=
          sum_le_sum fun μ _ ↦ by
            exact_mod_cast circleDist_sub_le_of_multiscaleOperator_ne_zero hL hQ.supp a hxy μ
      _ = Fintype.card ι * (2 * (L : ℝ) ^ k) := by rw [sum_const, card_univ, nsmul_eq_mul]
  have h := weightedRowNorm_lie_cutoffDiagonal_mul_mul_cutoffDiagonal_le (w := 1)
    (fun _ _ _ ↦ by simp) (fun _ ↦ by simp)
    (f := fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1)
    (fun x ↦ abs_le.2 ⟨by linarith [cosCubePartition_nonneg s c x.1],
      cosCubePartition_le_one s c x.1⟩) hvar
    (chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
      Subtype.val_injective.injOn)
      ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val))
  have hB := NNReal.coe_le_coe.2
    (weightedRowNorm_multiscaleOperator_le hL U hQ.supp hQ.norm_apply_le ha)
  push_cast [Real.coe_toNNReal _ ha] at hB
  have hG := weightedRowNorm_chartInverse_multiscaleOperator_le hgeom ha hγ hQ hϱ hsep hε hE
    hcond (S c)
  push_cast at hG
  refine (NNReal.coe_le_coe.2 h).trans ?_
  push_cast [Real.coe_toNNReal _ he0]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hB he0) hG (NNReal.coe_nonneg _)
    (mul_nonneg he0 (by positivity))

/-- **(3.90): the random walk expansion of `G'`** (T. Bałaban, CMP 99 (1985), 389, Theorem 3.7,
(3.90), with the bounds (3.89)): on `(ℤ/n)^ι`, `n = s N'`, `N' ≥ 2`, with cells of side at most
`s / 8`, the cutoffs `h_c` of the cubes of side `s` and domains `S c` containing their supports,
if `2^d ε₈₉ < 1` for the bound `ε₈₉ = (π / s) d 2 L^k C_B C_G` of
`weightedRowNorm_lie_cutoffDiagonal_chartInverse_le` (the print's "`M`
sufficiently large": `ε₈₉` is `O(1 / s)`), then `B = Dᴴ D + Qᴴ W Q` is invertible, `B⁻¹` is the
absolutely convergent sum of the walk terms `h G h ⁅h, B⁆ G h ⋯`, and
`‖B⁻¹‖ ≤ 2^d C_G / (1 - 2^d ε₈₉)` in the row norm, uniformly in the volume, the field and the
domains. -/
theorem isUnit_and_hasSum_walkProd_multiscaleOperator (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} (ha : 0 ≤ a) {γ : ℝ}
    (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {ε : ℝ} (hε : 0 < ε) (hE : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ε / 2 * (ϱ - 1)) {s N' : ℕ} [NeZero N']
    (hn : s * N' = n) (hs : 0 < s) (hN' : 2 ≤ N') (hsL : 8 * L ^ k ≤ s)
    (S : (ι → ZMod N') → Finset (ι → ZMod n))
    (hS : ∀ c x, cosCubePartition s c x ≠ 0 → x ∈ S c)
    (hM : 2 ^ Fintype.card ι * (Real.pi / s * (Fintype.card ι * (2 * (L : ℝ) ^ k)) *
        (Fintype.card ι * (Fintype.card κ + 1) * (Fintype.card κ + 1) +
          Fintype.card κ * a * (L ^ (k * Fintype.card ι) * Fintype.card κ)) *
        ((L ^ (k * Fintype.card ι) * Fintype.card κ : ℕ) *
          ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
            Real.exp (4 * Fintype.card ι * ε) * ((L : ℝ) ^ k * (L : ℝ) ^ k / γ) *
            layerSumConst (Fintype.card ι) L ε))) < 1) :
    IsUnit (multiscaleOperator L k Ω U Q a) ∧
      HasSum (fun ω : (m : ℕ) × (Fin (m + 1) → (ι → ZMod N')) ↦
        walkProd (fun c ↦ cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1) *
            chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1))
          (fun c ↦ ⁅cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1),
              multiscaleOperator L k Ω U Q a⁆ *
            chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val) *
            cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1)) ω.2)
        (Ring.inverse (multiscaleOperator L k Ω U Q a)) ∧
      (weightedRowNorm 1 (Ring.inverse (multiscaleOperator L k Ω U Q a)) : ℝ) ≤
        2 ^ Fintype.card ι * ((L ^ (k * Fintype.card ι) * Fintype.card κ : ℕ) *
          ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
            Real.exp (4 * Fintype.card ι * ε) * ((L : ℝ) ^ k * (L : ℝ) ^ k / γ) *
            layerSumConst (Fintype.card ι) L ε)) /
          (1 - 2 ^ Fintype.card ι * (Real.pi / s * (Fintype.card ι * (2 * (L : ℝ) ^ k)) *
            (Fintype.card ι * (Fintype.card κ + 1) * (Fintype.card κ + 1) +
              Fintype.card κ * a * (L ^ (k * Fintype.card ι) * Fintype.card κ)) *
            ((L ^ (k * Fintype.card ι) * Fintype.card κ : ℕ) *
              ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
                Real.exp (4 * Fintype.card ι * ε) * ((L : ℝ) ^ k * (L : ℝ) ^ k / γ) *
                layerSumConst (Fintype.card ι) L ε)))) := by
  have hL := hgeom.one_le
  set CG := ((L ^ (k * Fintype.card ι) * Fintype.card κ : ℕ) : ℝ) *
    ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
      Real.exp (4 * Fintype.card ι * ε) * ((L : ℝ) ^ k * (L : ℝ) ^ k / γ) *
      layerSumConst (Fintype.card ι) L ε) with hCG
  set E := Real.pi / s * (Fintype.card ι * (2 * (L : ℝ) ^ k)) *
    (Fintype.card ι * (Fintype.card κ + 1) * (Fintype.card κ + 1) +
      Fintype.card κ * a * (L ^ (k * Fintype.card ι) * Fintype.card κ)) * CG with hEdef
  have hG := fun c ↦ weightedRowNorm_chartInverse_multiscaleOperator_le hgeom ha hγ hQ hϱ hsep
    hε hE hcond (S c)
  have hCG0 : 0 ≤ CG := (NNReal.coe_nonneg _).trans (hG 0)
  have hD := fun c ↦ weightedRowNorm_lie_cutoffDiagonal_chartInverse_le
    hgeom ha hγ hQ hϱ hsep hε hE hcond S c (s := s)
  have hE0 : 0 ≤ E := (NNReal.coe_nonneg _).trans (hD 0)
  have hc : ∀ c, weightedRowNorm 1
      (cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1) *
        chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1)) ≤ CG.toNNReal :=
    fun c ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hCG0]
      exact (NNReal.coe_le_coe.2 (weightedRowNorm_cutoffDiagonal_mul_mul_cutoffDiagonal_le
        (w := 1) (fun _ _ _ ↦ by simp) (fun _ ↦ by simp)
        (f := fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1)
        (fun x ↦ abs_le.2 ⟨by linarith [cosCubePartition_nonneg s c x.1],
          cosCubePartition_le_one s c x.1⟩)
        (chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val)))).trans (hG c)
  have hε : ∀ c, weightedRowNorm 1
      (⁅cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1),
          multiscaleOperator L k Ω U Q a⁆ *
        chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val) *
        cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1)) ≤ E.toNNReal :=
    fun c ↦ by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hE0]
      exact hD c
  have hq : ((2 ^ Fintype.card ι : ℕ) : ℝ≥0) * E.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal _ hE0]
    push_cast
    exact hM
  obtain ⟨h1, h2, h3⟩ := isUnit_and_hasSum_walkProd_chartInverse_submatrix (w := 1)
    (fun _ _ ↦ one_ne_zero) (fun _ _ _ ↦ by simp)
    (p := fun c (x : (ι → ZMod n) × κ) ↦ x.1 ∈ S c) (multiscaleOperator L k Ω U Q a)
    (fun c ↦ by
      have h := isUnit_multiscaleOperatorOn hgeom ha hγ hQ (S c)
      unfold multiscaleOperatorOn at h
      exact h)
    (fun c (x : (ι → ZMod n) × κ) ↦ cosCubePartition s c x.1)
    (fun x ↦ sum_cosCubePartition_sq_eq_one hn hs hN' x.1) (fun c x hx ↦ hS c x.1 hx)
    (Nₚ := 2 ^ Fintype.card ι) (Nₜ := 2 ^ Fintype.card ι) (c := CG.toNNReal) (ε := E.toNNReal)
    (fun x ↦ exists_card_le_cutoffDiagonal_mul_chartInverse_mul_eq_zero hn hs hN' _ x)
    (fun x ↦ exists_card_le_lie_cutoffDiagonal_mul_mul_eq_zero hL hQ.supp a hn hs hN' hsL _ x)
    hc hε hq
  refine ⟨h1, h2, ?_⟩
  have h4 := NNReal.coe_le_coe.2 h3
  rw [NNReal.coe_div, NNReal.coe_sub hq.le, NNReal.coe_mul, NNReal.coe_mul,
    Real.coe_toNNReal _ hCG0, Real.coe_toNNReal _ hE0] at h4
  push_cast at h4
  exact h4

end Bounds

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.circleDist_natCast_le' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.circleDist_natCast_le

/-- info:
'LatticeGauge.Multiscale.circleDist_sub_layerCorner_lt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.circleDist_sub_layerCorner_lt

/-- info:
'LatticeGauge.Multiscale.circleDist_sub_le_of_layerCorner_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.circleDist_sub_le_of_layerCorner_eq

/-- info:
'LatticeGauge.Multiscale.circleDist_single_apply_le' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.circleDist_single_apply_le

/-- info:
'LatticeGauge.Multiscale.circleDist_sub_le_of_multiscaleOperator_ne_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.circleDist_sub_le_of_multiscaleOperator_ne_zero

/-- info:
'LatticeGauge.Multiscale.exists_card_le_lie_cutoffDiagonal_mul_mul_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_card_le_lie_cutoffDiagonal_mul_mul_eq_zero

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_torusDiffMatrix_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_torusDiffMatrix_le

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_conjTranspose_torusDiffMatrix_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_conjTranspose_torusDiffMatrix_le

/-- info:
'LatticeGauge.Multiscale.card_filter_layerCorner_eq_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.card_filter_layerCorner_eq_le

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_averaging_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_averaging_le

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_conjTranspose_averaging_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_conjTranspose_averaging_le

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_diagonal_cellWeight_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_diagonal_cellWeight_le

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_multiscaleOperator_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_multiscaleOperator_le

/-- info:
'LatticeGauge.Multiscale.layerScale_le_pow' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layerScale_le_pow

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_chartInverse_multiscaleOperator_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_chartInverse_multiscaleOperator_le

/-- info:
'LatticeGauge.Multiscale.weightedRowNorm_lie_cutoffDiagonal_chartInverse_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.weightedRowNorm_lie_cutoffDiagonal_chartInverse_le

/-- info:
'LatticeGauge.Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.isUnit_and_hasSum_walkProd_multiscaleOperator

/-! ### (3.42) level-uniform, in the weighted row norm -/

namespace LatticeGauge.Multiscale

section Uniform

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}

/-- **The Dirichlet solution is the Dirichlet local inverse applied to the source**:
`dirichletSolution S f = G f`, `G` the inverse of the compression of `Dᴴ D + Qᴴ W Q` to the
field indices over `S`, extended by zero. -/
theorem dirichletSolution_eq_chartInverse_mulVec (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (f : (ι → ZMod n) × κ → ℂ) :
    dirichletSolution S L k Ω U Q a f =
      chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) univ
        Subtype.val_injective.injOn)
        ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val) *ᵥ f := by
  funext z
  by_cases hz : z.1 ∈ S
  · have h0 : ∀ y : {y : (ι → ZMod n) × κ // ¬ y.1 ∈ S},
        chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) univ
          Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val) z y = 0 :=
      fun y ↦ toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_right _ (Ring.inverse _) _
        (ofInjOn_symm_apply_of_notMem fun x _ hx ↦ y.2 (by rw [← hx]; exact x.2))
    refine (Subtype.val_injective.extend_apply
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
        fun p : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ f p.1)
      (0 : (ι → ZMod n) × κ → ℂ) (⟨z, hz⟩ : {x : (ι → ZMod n) × κ // x.1 ∈ S})).trans ?_
    simp only [mulVec, dotProduct]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ S)]
    simp only [h0, zero_mul, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [chartInverse_apply_of_eq_some _ _ (x := ⟨z, hz⟩) (y := y) (a := z) (b := y.1)
      (ofInjOn_apply_of_mem (mem_univ _)) (ofInjOn_apply_of_mem (mem_univ _)),
      nonsing_inv_eq_ringInverse]
    rfl
  · rw [dirichletSolution_apply_of_not_mem hz]
    simp only [mulVec, dotProduct]
    exact (Fintype.sum_eq_zero _ fun y ↦ by
      rw [chartInverse_ofInjOn_val_apply_of_not_left
        (p := fun x : (ι → ZMod n) × κ ↦ x.1 ∈ S) _ (a := z) hz, zero_mul]).symm

omit [Fintype ι] [DecidableEq ι] [NeZero n] [DecidableEq κ] in
/-- **Testing a row against its phases**: the source `y ↦ v y (A a y)* / ‖A a y‖` gives
`(A f) a = ∑_y v y ‖A a y‖`. -/
theorem mulVec_star_div_norm_apply {m : Type*} {X : Type*} [Fintype X]
    (A : Matrix m X ℂ) (v : X → ℝ) (a : m) :
    (A *ᵥ fun y ↦ (v y : ℂ) * (star (A a y) / (‖A a y‖ : ℂ))) a =
      ((∑ y, v y * ‖A a y‖ : ℝ) : ℂ) := by
  rw [mulVec, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases h : A a y = 0
  · simp [h]
  · have hn : (‖A a y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    calc A a y * ((v y : ℂ) * (star (A a y) / (‖A a y‖ : ℂ)))
        = (v y : ℂ) * ((A a y * (starRingEnd ℂ) (A a y)) / (‖A a y‖ : ℂ)) := by
          rw [show star (A a y) = (starRingEnd ℂ) (A a y) from rfl]
          ring
      _ = (v y : ℂ) * ((‖A a y‖ : ℂ) ^ 2 / (‖A a y‖ : ℂ)) := by rw [Complex.mul_conj']
      _ = (v y : ℂ) * (‖A a y‖ : ℂ) := by rw [sq, mul_div_assoc, div_self hn, mul_one]

omit [Fintype ι] [DecidableEq ι] [NeZero n] [DecidableEq κ] in
/-- The colour norm of the phase source `z ↦ v z (g z)* / ‖g z‖`, `0 ≤ v`, is at most `√m v`. -/
theorem norm_euclideanField_star_div_norm_le {X : Type*} (g : X × κ → ℂ) {v : X → ℝ}
    (hv : ∀ y, 0 ≤ v y) (y : X) :
    ‖euclideanField (fun z : X × κ ↦ (v z.1 : ℂ) * (star (g z) / (‖g z‖ : ℂ))) y‖ ≤
      Real.sqrt (Fintype.card κ) * v y := by
  rw [EuclideanSpace.norm_eq]
  refine (Real.sqrt_le_sqrt (?_ : _ ≤ (Fintype.card κ : ℝ) * v y ^ 2)).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (hv y)])
  calc ∑ i, ‖(euclideanField (fun z : X × κ ↦ (v z.1 : ℂ) * (star (g z) / (‖g z‖ : ℂ))) y)
          i‖ ^ 2
      ≤ ∑ _i : κ, v y ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        change ‖(v y : ℂ) * (star (g (y, i)) / (‖g (y, i)‖ : ℂ))‖ ^ 2 ≤ v y ^ 2
        refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        rw [norm_mul, norm_div, norm_star, Complex.norm_real, Complex.norm_real, norm_norm,
          Real.norm_of_nonneg (hv y)]
        exact mul_le_of_le_one_right (hv y) (div_self_le_one _)
    _ = Fintype.card κ * v y ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Uniform

section UniformMain

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **(3.42) level-uniform, in the weighted row norm** (T. Bałaban, CMP 99 (1985), 389, (3.42),
first two bounds, read on rows; the regularity estimate of the carrier
`exists_norm_dirichletSolution_cellKernel_weighted_le`, Corollaries 3.5–3.6): for `L ≥ 2`,
`a > 0` and a lower bound `γ > 0` of the cell averages there are `B ≥ 0`, a separation `ϱ₀` and
`α₀ > 0`, depending on `d`, the number of colours, `L`, `a` and `γ` only, such that on every torus
and multiscale geometry separated by `ϱ₀`, for every Dirichlet domain `S` with `Ω₁` separated by
`ϱ₀` from its complement, every averaging kernel `M` within `δ` of the axial cell sum whose
averaging has lower bound `γ`, and every gauge field satisfying the regularity condition (3.35) in
local gauges at the sites of `Ω₁` with `α + δ ≤ α₀`, the Dirichlet propagator
`G = (Ω₀ (Dᴴ D + Qᴴ W Q) Ω₀)⁻¹` extended by zero satisfies
`∑_y ℓ(y)⁻² |G(x, y)| ≤ B √m` and `ℓ(b) ∑_y ℓ(y)⁻² |(D G)(b, y)| ≤ B √m` for every row `x` and
every bond row `b`: the constants are independent of the volume, the level `k` and the field. -/
theorem exists_weightedRowNorm_chartInverse_multiscaleOperator_le {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (δ : ℝ), IsAveragingKernel o L k Ω U M δ → 0 ≤ δ →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ α : ℝ, 0 ≤ α → α + δ ≤ α₀ →
      (∀ x ∈ Ω 1, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      (weightedRowNorm (fun _ y : (ι → ZMod n) × κ ↦
          (⟨(layerScale L k Ω y.1 ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _)⟩ : ℝ≥0))
          (chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) univ
            Subtype.val_injective.injOn)
            ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a).submatrix Subtype.val
              Subtype.val)) : ℝ) ≤ B * Real.sqrt (Fintype.card κ) ∧
      ∀ b : ((ι → ZMod n) × ι) × κ,
        layerScale L k Ω b.1.1 * ∑ y : (ι → ZMod n) × κ, (layerScale L k Ω y.1 ^ 2)⁻¹ *
          ‖(torusDiffMatrix U * chartInverse (ofInjOn
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) univ
            Subtype.val_injective.injOn)
            ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a).submatrix Subtype.val
              Subtype.val)) b y‖ ≤ B * Real.sqrt (Fintype.card κ) := by
  obtain ⟨B, ϱ₀, α₀, hB, hα₀, h⟩ :=
    exists_norm_dirichletSolution_cellKernel_weighted_le ι κ hL ha hγ 0
  have hBm : 0 ≤ B * Real.sqrt (Fintype.card κ) := mul_nonneg hB (Real.sqrt_nonneg _)
  refine ⟨B, ϱ₀, α₀, hB, hα₀, fun n _ k Ω hgeom hsep S hS o ho ho' U M δ hM hδ hQ α hα hαδ hloc ↦
    ?_⟩
  set G := chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) univ
    Subtype.val_injective.injOn)
    ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a).submatrix Subtype.val
      Subtype.val) with hG
  have hv : ∀ y : ι → ZMod n, 0 ≤ (layerScale L k Ω y ^ 2)⁻¹ := fun _ ↦ inv_nonneg.2 (sq_nonneg _)
  have hN : ∀ (g : (ι → ZMod n) × κ → ℂ) (y : ι → ZMod n),
      layerScale L k Ω y ^ (0 + 2) * ‖euclideanField (fun z : (ι → ZMod n) × κ ↦
        ((layerScale L k Ω z.1 ^ 2)⁻¹ : ℝ) * (star (g z) / (‖g z‖ : ℂ))) y‖ ≤
        Real.sqrt (Fintype.card κ) := fun g y ↦ by
    have hℓ : 0 < layerScale L k Ω y ^ 2 :=
      pow_pos (layerScale_pos (by omega) y) 2
    calc layerScale L k Ω y ^ (0 + 2) * ‖euclideanField (fun z : (ι → ZMod n) × κ ↦
          ((layerScale L k Ω z.1 ^ 2)⁻¹ : ℝ) * (star (g z) / (‖g z‖ : ℂ))) y‖
        ≤ layerScale L k Ω y ^ 2 * (Real.sqrt (Fintype.card κ) * (layerScale L k Ω y ^ 2)⁻¹) :=
          by
            rw [zero_add]
            exact mul_le_mul_of_nonneg_left
              (norm_euclideanField_star_div_norm_le g (v := fun y ↦ (layerScale L k Ω y ^ 2)⁻¹)
                hv y) hℓ.le
      _ = Real.sqrt (Fintype.card κ) := by
          rw [mul_comm, mul_assoc, inv_mul_cancel₀ hℓ.ne', mul_one]
  refine ⟨?_, fun b ↦ ?_⟩
  · have hle : weightedRowNorm (fun _ y : (ι → ZMod n) × κ ↦
        (⟨(layerScale L k Ω y.1 ^ 2)⁻¹, inv_nonneg.2 (sq_nonneg _)⟩ : ℝ≥0)) G ≤
        (B * Real.sqrt (Fintype.card κ)).toNNReal := by
      refine weightedRowNorm_le_iff.2 fun r ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hBm, NNReal.coe_sum]
      change ∑ y, (layerScale L k Ω y.1 ^ 2)⁻¹ * ‖G r y‖ ≤ B * Real.sqrt (Fintype.card κ)
      have h1 := (h n k Ω hgeom hsep S hS o ho ho' U M δ hM hδ hQ α hα hαδ hloc _ _
        (hN (G r)) r.1).1
      rw [pow_zero, one_mul, dirichletSolution_eq_chartInverse_mulVec, ← hG] at h1
      refine le_trans ?_ h1
      refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ r.2)
      change _ = ‖(G *ᵥ fun z : (ι → ZMod n) × κ ↦
        ((layerScale L k Ω z.1 ^ 2)⁻¹ : ℝ) * (star (G r z) / (‖G r z‖ : ℂ))) r‖
      have key := mulVec_star_div_norm_apply G (fun z ↦ (layerScale L k Ω z.1 ^ 2)⁻¹) r
      beta_reduce at key
      rw [key, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun y _ ↦
          mul_nonneg (hv y.1) (norm_nonneg _))]
    have := NNReal.coe_le_coe.2 hle
    rwa [Real.coe_toNNReal _ hBm] at this
  · have h2 := (h n k Ω hgeom hsep S hS o ho ho' U M δ hM hδ hQ α hα hαδ hloc _ _
      (hN ((torusDiffMatrix U * G) b)) b.1.1).2 b.1.2
    rw [zero_add, pow_one, dirichletSolution_eq_chartInverse_mulVec, ← hG, mulVec_mulVec] at h2
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left
      (PiLp.norm_apply_le _ b.2) (layerScale_pos (by omega) _).le) h2)
    change _ = layerScale L k Ω b.1.1 * ‖((torusDiffMatrix U * G) *ᵥ
      fun z : (ι → ZMod n) × κ ↦ ((layerScale L k Ω z.1 ^ 2)⁻¹ : ℝ) *
        (star ((torusDiffMatrix U * G) b z) / (‖(torusDiffMatrix U * G) b z‖ : ℂ))) b‖
    have key := mulVec_star_div_norm_apply (torusDiffMatrix U * G)
      (fun z ↦ (layerScale L k Ω z.1 ^ 2)⁻¹) b
    beta_reduce at key
    rw [key, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun y _ ↦
        mul_nonneg (hv y.1) (norm_nonneg _))]

end UniformMain

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.dirichletSolution_eq_chartInverse_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.dirichletSolution_eq_chartInverse_mulVec

/-- info:
'LatticeGauge.Multiscale.mulVec_star_div_norm_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mulVec_star_div_norm_apply

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_star_div_norm_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_star_div_norm_le

/-- info:
'LatticeGauge.Multiscale.exists_weightedRowNorm_chartInverse_multiscaleOperator_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_weightedRowNorm_chartInverse_multiscaleOperator_le

/-! ### (3.88)–(3.89) level-uniform: the defect `K(h)` in differences of the cutoff -/

namespace LatticeGauge.Multiscale

section Leibniz

variable {X ι κ : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype ι] [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

omit [AddCommGroup X] in
/-- A real diagonal acts on the colour vector of a site by its value there. -/
theorem euclideanField_diagonal_ofReal_mulVec (χ : X → ℝ) (v : X × κ → ℂ) (x : X) :
    euclideanField (diagonal (fun z : X × κ ↦ ((χ z.1 : ℝ) : ℂ)) *ᵥ v) x =
      χ x • euclideanField v x := by
  ext i
  simp only [euclideanField, PiLp.toLp_apply, PiLp.smul_apply, Complex.real_smul,
    mulVec_diagonal]

omit [AddCommGroup X] in
/-- A cutoff acts on the colour vector of a site by its value there. -/
theorem euclideanField_cutoffDiagonal_mulVec (χ : X → ℝ) (v : X × κ → ℂ) (x : X) :
    euclideanField (cutoffDiagonal (fun z : X × κ ↦ χ z.1) *ᵥ v) x =
      χ x • euclideanField v x :=
  euclideanField_diagonal_ofReal_mulVec χ v x

/-- **The defect of a cutoff against the covariant Laplacian** (T. Bałaban, CMP 99 (1985), 389,
(3.88), the part of `Dᴴ D`): for a real cutoff `χ`,
`(⁅χ, Dᴴ D⁆ v)(x) = ∑_μ ((χ(x + e_μ) - χ(x)) (D v)(x, μ)
  - (χ(x - e_μ) - χ(x)) U(x - e_μ, μ)⋆ (D v)(x - e_μ, μ)) + (Δχ)(x) v(x)`,
`(Δχ)(x) = ∑_μ (χ(x + e_μ) + χ(x - e_μ) - 2 χ(x))`: the commutator reads `v` only through its
covariant differences on the bonds at `x` and its value at `x`. -/
theorem euclideanField_lie_cutoffDiagonal_conjTranspose_mul_mulVec (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (χ : X → ℝ) (v : X × κ → ℂ) (x : X) :
    euclideanField (⁅cutoffDiagonal (fun z : X × κ ↦ χ z.1),
        (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix e (fun _ _ ↦ True) U⁆ *ᵥ v) x =
      ∑ μ, ((χ (x + e μ) - χ x) •
          euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x, μ) -
        (χ (x - e μ) - χ x) • star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼)
          (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x - e μ, μ))) +
        (∑ μ, (χ (x + e μ) + χ (x - e μ) - 2 * χ x)) • euclideanField v x := by
  have hdiff (y : X) (μ : ι) :
      euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (y, μ) =
        (U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (y + e μ)) - euclideanField v y := by
    ext i
    simp only [euclideanField, covariantDiffMatrix_mulVec, ite_true]
  have hu (μ : ι) (w : 𝔼) :
      star (U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) ((U ⟨x - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) w) = w := by
    have h := congrArg (fun T : 𝔼 →L[ℂ] 𝔼 ↦ T w)
      (Unitary.star_mul_self_of_mem (U ⟨x - e μ, μ⟩).2)
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using h
  have hsplit : ⁅cutoffDiagonal (fun z : X × κ ↦ χ z.1),
      (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U⁆ *ᵥ v =
      cutoffDiagonal (fun z : X × κ ↦ χ z.1) *ᵥ (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) -
        ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ
          (cutoffDiagonal (fun z : X × κ ↦ χ z.1) *ᵥ v) := by
    rw [Ring.lie_def, sub_mulVec, mulVec_mulVec, mulVec_mulVec]
  rw [hsplit, euclideanField_sub, euclideanField_cutoffDiagonal_mulVec,
    euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec,
    euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec]
  simp only [euclideanField_cutoffDiagonal_mulVec, hdiff, sub_add_cancel, map_sub,
    ContinuousLinearMap.map_smul_of_tower, hu]
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  module

end Leibniz

section Averaging

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The defect of a cutoff against the averaging term** (T. Bałaban, CMP 99 (1985), 389,
(3.88), the part of `Q'ᴴ W Q'`): for the cell kernel `Q` of `M` and cell weights `W`,
`(⁅χ, Qᴴ W Q⁆ v)(x) = W(c) M(c, x)⋆ ∑_{y ∈ c} (χ(x) - χ(y)) M(c, y) v(y)`, `c` the cell of `x`:
the commutator reads only the variation of `χ` across the cell of `x`. -/
theorem euclideanField_lie_cutoffDiagonal_averagingTerm_mulVec (χ : (ι → ZMod n) → ℝ)
    (W : (ι → ZMod n) → ℝ) (v : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n) :
    euclideanField (⁅cutoffDiagonal (fun z : (ι → ZMod n) × κ ↦ χ z.1),
        (cellKernelMatrix L k Ω M)ᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) *
          cellKernelMatrix L k Ω M⁆ *ᵥ v) x =
      W (layerCorner L k Ω x) • star (M (layerCorner L k Ω x) x)
        (∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
          (χ x - χ y) • M (layerCorner L k Ω x) y (euclideanField v y)) := by
  have hQ (w : (ι → ZMod n) × κ → ℂ) : euclideanField (cellKernelMatrix L k Ω M *ᵥ w)
      (layerCorner L k Ω x) =
      ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
        M (layerCorner L k Ω x) y (euclideanField w y) := by
    ext i
    exact cellKernelMatrix_mulVec w (layerCorner L k Ω x) i
  have hT (w : (ι → ZMod n) × κ → ℂ) : euclideanField (((cellKernelMatrix L k Ω M)ᴴ *
      diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * cellKernelMatrix L k Ω M) *ᵥ w) x =
      W (layerCorner L k Ω x) • star (M (layerCorner L k Ω x) x)
        (∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
          M (layerCorner L k Ω x) y (euclideanField w y)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, euclideanField_conjTranspose_cellKernelMatrix_mulVec,
      euclideanField_diagonal_ofReal_mulVec, hQ, ContinuousLinearMap.map_smul_of_tower]
  have hsplit : ⁅cutoffDiagonal (fun z : (ι → ZMod n) × κ ↦ χ z.1),
      (cellKernelMatrix L k Ω M)ᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) *
        cellKernelMatrix L k Ω M⁆ *ᵥ v =
      cutoffDiagonal (fun z : (ι → ZMod n) × κ ↦ χ z.1) *ᵥ (((cellKernelMatrix L k Ω M)ᴴ *
          diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * cellKernelMatrix L k Ω M) *ᵥ v) -
        ((cellKernelMatrix L k Ω M)ᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) *
          cellKernelMatrix L k Ω M) *ᵥ
          (cutoffDiagonal (fun z : (ι → ZMod n) × κ ↦ χ z.1) *ᵥ v) := by
    rw [Ring.lie_def, sub_mulVec, mulVec_mulVec, mulVec_mulVec]
  have hlin : ∀ s t : 𝔼, χ x • (W (layerCorner L k Ω x) • star (M (layerCorner L k Ω x) x) s) -
      W (layerCorner L k Ω x) • star (M (layerCorner L k Ω x) x) t =
      W (layerCorner L k Ω x) • star (M (layerCorner L k Ω x) x) (χ x • s - t) := by
    intro s t
    rw [map_sub, ContinuousLinearMap.map_smul_of_tower, smul_sub,
      smul_comm (χ x) (W (layerCorner L k Ω x))]
  rw [hsplit, euclideanField_sub, euclideanField_cutoffDiagonal_mulVec, hT, hT]
  simp only [euclideanField_cutoffDiagonal_mulVec, ContinuousLinearMap.map_smul_of_tower]
  rw [hlin, Finset.smul_sum, ← Finset.sum_sub_distrib]
  simp only [sub_smul]

/-- **(3.88) at a site, bounded**: for an averaging kernel with `‖M c x‖ ≤ 1`, the defect
`⁅χ, Δ'_a⁆ u` of the torus operator at `x` is at most the differences of `χ` along the bonds at `x`
times `‖D u‖` there, the lattice Laplacian of `χ` at `x` times `‖u(x)‖`, and the cell weight times
the variation of `χ` across the cell of `x` against `‖u‖` on the cell. -/
theorem norm_euclideanField_lie_cutoffDiagonal_multiscaleOperator_le
    (hM : ∀ c x, ‖M c x‖ ≤ 1) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (χ : (ι → ZMod n) → ℝ) (a : ℝ) (u : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n) :
    ‖euclideanField (⁅cutoffDiagonal (fun z : (ι → ZMod n) × κ ↦ χ z.1),
        multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ *ᵥ u) x‖ ≤
      ∑ μ, (|χ (x + Pi.single μ 1) - χ x| *
          ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ +
        |χ (x - Pi.single μ 1) - χ x| *
          ‖euclideanField (torusDiffMatrix U *ᵥ u) (x - Pi.single μ 1, μ)‖) +
      |∑ μ, (χ (x + Pi.single μ 1) + χ (x - Pi.single μ 1) - 2 * χ x)| *
        ‖euclideanField u x‖ +
      |cellWeight L k Ω a (layerCorner L k Ω x)| *
        ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
          |χ x - χ y| * ‖euclideanField u y‖ := by
  have hadd (v w : (ι → ZMod n) × κ → ℂ) (y : ι → ZMod n) :
      euclideanField (v + w) y = euclideanField v y + euclideanField w y := rfl
  have hlie : ⁅cutoffDiagonal (fun z : (ι → ZMod n) × κ ↦ χ z.1),
      (torusDiffMatrix U)ᴴ * torusDiffMatrix U + (cellKernelMatrix L k Ω M)ᴴ *
        diagonal (fun b ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ)) * cellKernelMatrix L k Ω M⁆ =
      ⁅cutoffDiagonal (fun z : (ι → ZMod n) × κ ↦ χ z.1),
        (torusDiffMatrix U)ᴴ * torusDiffMatrix U⁆ +
      ⁅cutoffDiagonal (fun z : (ι → ZMod n) × κ ↦ χ z.1), (cellKernelMatrix L k Ω M)ᴴ *
        diagonal (fun b ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ)) * cellKernelMatrix L k Ω M⁆ := by
    simp only [Ring.lie_def, mul_add, add_mul]
    abel
  rw [multiscaleOperator, multiscaleOperatorW, hlie, add_mulVec, hadd,
    euclideanField_lie_cutoffDiagonal_conjTranspose_mul_mulVec,
    euclideanField_lie_cutoffDiagonal_averagingTerm_mulVec]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
    · rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_map_of_mem_unitary
        (Unitary.star_mem (U ⟨x - Pi.single μ 1, μ⟩).2)]
  · rw [norm_smul, Real.norm_eq_abs]
  · rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine (mul_le_mul ((_root_.norm_star (M _ _)).le.trans (hM _ _)) (norm_sum_le _ _)
      (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_right (hM _ _) (norm_nonneg _)).trans_eq (one_mul _)

end Averaging

section UniformDefect

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- **(3.89) level-uniform** (T. Bałaban, CMP 99 (1985), 389, (3.88)–(3.89), in the row norm
with the weight `(ℓ(x) / ℓ(y))²`, from the global inequalities (3.47) of the carrier,
`exists_norm_dirichletSolution_cellKernel_weighted_le`): for `L ≥ 2`, `a > 0` and a lower bound
`γ > 0` of the cell averages there are `B ≥ 0`, a separation `ϱ₀ ≥ 1` and `α₀ > 0`, depending on
`d`, the number of colours, `L`, `a` and `γ` only, such that under the hypotheses of
`exists_weightedRowNorm_chartInverse_multiscaleOperator_le` (with this `ϱ₀`), for every real
cutoff `χ` with `|χ| ≤ 1`, differences `|χ(x + e_μ) - χ(x)| ≤ ε₁ / ℓ(x)`, lattice Laplacian
`|Δχ(x)| ≤ ε₂ / ℓ(x)²` and variation at most `ε₃` across every cell, the defect
`⁅χ, Δ'_a⁆ G_S χ` of the Dirichlet propagator `G_S` has weighted row norm at most
`(d (1 + L²) ε₁ + ε₂ + a ε₃) B √m`: independent of the volume, the level `k` and the field. The
print's cutoffs of the cubes of `D_j`, of side `M L^j`, have `ε₁, ε₂, ε₃` of order `M⁻¹` (not
constructed here). -/
theorem exists_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 1 ≤ ϱ₀ ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (δ : ℝ), IsAveragingKernel o L k Ω U M δ → 0 ≤ δ →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ α : ℝ, 0 ≤ α → α + δ ≤ α₀ →
      (∀ x ∈ Ω 1, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ (χ : (ι → ZMod n) → ℝ) (ε₁ ε₂ ε₃ : ℝ), (∀ x, |χ x| ≤ 1) →
      (∀ x μ, |χ (x + Pi.single μ 1) - χ x| ≤ ε₁ / layerScale L k Ω x) →
      (∀ x, |∑ μ, (χ (x + Pi.single μ 1) + χ (x - Pi.single μ 1) - 2 * χ x)| ≤
        ε₂ / layerScale L k Ω x ^ 2) →
      (∀ x y, layerCorner L k Ω x = layerCorner L k Ω y → |χ x - χ y| ≤ ε₃) →
      (weightedRowNorm (fun r y : (ι → ZMod n) × κ ↦
          (⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2, sq_nonneg _⟩ : ℝ≥0))
          (⁅cutoffDiagonal (fun z : (ι → ZMod n) × κ ↦ χ z.1),
              multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ *
            chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) univ
              Subtype.val_injective.injOn)
              ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a).submatrix Subtype.val
                Subtype.val) *
            cutoffDiagonal (fun z : (ι → ZMod n) × κ ↦ χ z.1)) : ℝ) ≤
        (Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
          (B * Real.sqrt (Fintype.card κ)) := by
  obtain ⟨B, ϱ₀, α₀, hB, hα₀, h⟩ :=
    exists_norm_dirichletSolution_cellKernel_weighted_le ι κ hL ha hγ 0
  refine ⟨B, max ϱ₀ 1, α₀, hB, le_max_right _ _, hα₀, fun n _ k Ω hgeom hsep S hS o ho ho' U M δ
    hMk hδ hQ α hα hαδ hloc χ ε₁ ε₂ ε₃ hχ h₁ h₂ h₃ ↦ ?_⟩
  have hL0 : 0 < L := by omega
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (hsep j hj hjk x hx y hy)
  have hsep₁ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), (1 : ℝ) * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (hsep j hj hjk x hx y hy)
  have hS₀ : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun x hx y hy ↦ lt_of_le_of_lt (le_max_left _ _) (hS x hx y hy)
  have hℓ : ∀ y : ι → ZMod n, 0 < layerScale L k Ω y := fun y ↦ layerScale_pos hL0 y
  have hBm : 0 ≤ B * Real.sqrt (Fintype.card κ) := mul_nonneg hB (Real.sqrt_nonneg _)
  have hε₁ : 0 ≤ ε₁ := by
    have h := (abs_nonneg _).trans (h₁ 0 (Classical.arbitrary ι))
    rcases div_nonneg_iff.1 h with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 (hℓ 0))
  have hε₂ : 0 ≤ ε₂ := by
    have h := (abs_nonneg _).trans (h₂ 0)
    rcases div_nonneg_iff.1 h with h | h
    · exact h.1
    · exact absurd h.2 (not_le.2 (pow_pos (hℓ 0) 2))
  have hε₃ : 0 ≤ ε₃ := (abs_nonneg _).trans (h₃ 0 0 rfl)
  set C := (Fintype.card ι * (1 + (L : ℝ) ^ 2) * ε₁ + ε₂ + a * ε₃) *
    (B * Real.sqrt (Fintype.card κ)) with hC
  have hC0 : 0 ≤ C := mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (by positivity) hε₁) hε₂)
    (mul_nonneg ha.le hε₃)) hBm
  set G := chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) univ
    Subtype.val_injective.injOn)
    ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a).submatrix Subtype.val
      Subtype.val) with hG
  set H := cutoffDiagonal (fun z : (ι → ZMod n) × κ ↦ χ z.1) with hH
  have hrow : ∀ r : (ι → ZMod n) × κ, ∑ y, (layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 *
      ‖(⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ * G * H) r y‖ ≤ C := by
    rintro ⟨x, i⟩
    dsimp only
    set K := ⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ * G * H with hK
    set f : (ι → ZMod n) × κ → ℂ := fun z ↦
      (((layerScale L k Ω x / layerScale L k Ω z.1) ^ 2 : ℝ) : ℂ) *
        (star (K (x, i) z) / (‖K (x, i) z‖ : ℂ)) with hf
    have key : (K *ᵥ f) (x, i) =
        ((∑ y, (layerScale L k Ω x / layerScale L k Ω y.1) ^ 2 * ‖K (x, i) y‖ : ℝ) : ℂ) := by
      rw [hf]
      exact mulVec_star_div_norm_apply K
        (fun z ↦ (layerScale L k Ω x / layerScale L k Ω z.1) ^ 2) (x, i)
    have hsum : ∑ y, (layerScale L k Ω x / layerScale L k Ω y.1) ^ 2 * ‖K (x, i) y‖ =
        ‖(K *ᵥ f) (x, i)‖ := by
      rw [key, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun y _ ↦
        mul_nonneg (sq_nonneg _) (norm_nonneg _))]
    have hKf : K *ᵥ f = ⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ *ᵥ
        dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a (H *ᵥ f) := by
      rw [dirichletSolution_eq_chartInverse_mulVec, ← hG, hK, ← mulVec_mulVec, ← mulVec_mulVec]
    set u := dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a (H *ᵥ f) with hu
    have hℓx := hℓ x
    have hℓx0 := hℓx.ne'
    have hsrc : ∀ y, layerScale L k Ω y ^ (0 + 2) * ‖euclideanField (H *ᵥ f) y‖ ≤
        Real.sqrt (Fintype.card κ) * layerScale L k Ω x ^ 2 := fun y ↦ by
      have h1 : ‖euclideanField f y‖ ≤ Real.sqrt (Fintype.card κ) *
          (layerScale L k Ω x / layerScale L k Ω y) ^ 2 := by
        rw [hf]
        exact norm_euclideanField_star_div_norm_le (K (x, i))
          (v := fun y ↦ (layerScale L k Ω x / layerScale L k Ω y) ^ 2)
          (fun _ ↦ sq_nonneg _) y
      have h2 : ‖euclideanField (H *ᵥ f) y‖ ≤ ‖euclideanField f y‖ := by
        rw [hH, euclideanField_cutoffDiagonal_mulVec, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ y)
      have hy := (hℓ y).ne'
      calc layerScale L k Ω y ^ (0 + 2) * ‖euclideanField (H *ᵥ f) y‖
          ≤ layerScale L k Ω y ^ 2 * (Real.sqrt (Fintype.card κ) *
            (layerScale L k Ω x / layerScale L k Ω y) ^ 2) := by
            rw [zero_add]
            exact mul_le_mul_of_nonneg_left (h2.trans h1) (pow_nonneg (hℓ y).le 2)
        _ = Real.sqrt (Fintype.card κ) * layerScale L k Ω x ^ 2 := by
            rw [div_pow, show layerScale L k Ω y ^ 2 * (Real.sqrt (Fintype.card κ) *
              (layerScale L k Ω x ^ 2 / layerScale L k Ω y ^ 2)) =
              Real.sqrt (Fintype.card κ) * layerScale L k Ω x ^ 2 *
                (layerScale L k Ω y ^ 2 / layerScale L k Ω y ^ 2) by ring,
              div_self (pow_ne_zero 2 hy), mul_one]
    have hux := fun z ↦ h n k Ω hgeom hsep₀ S hS₀ o ho ho' U M δ hMk hδ hQ α hα hαδ hloc
      (H *ᵥ f) _ hsrc z
    set N := Real.sqrt (Fintype.card κ) * layerScale L k Ω x ^ 2 with hN
    have hu0 : ∀ z, ‖euclideanField u z‖ ≤ B * N := fun z ↦ by
      have := (hux z).1
      rwa [pow_zero, one_mul] at this
    have hu1 : ∀ z μ, layerScale L k Ω z *
        ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ≤ B * N := fun z μ ↦ by
      have := (hux z).2 μ
      rwa [zero_add, pow_one] at this
    have hfwd : ∀ μ : ι, |χ (x + Pi.single μ 1) - χ x| *
        ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤
          ε₁ * (B * Real.sqrt (Fintype.card κ)) := fun μ ↦ by
      have hp := h₁ x μ
      have hp0 : 0 ≤ ε₁ / layerScale L k Ω x := (abs_nonneg _).trans hp
      have hq : ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤
          B * Real.sqrt (Fintype.card κ) * layerScale L k Ω x := by
        refine le_of_mul_le_mul_left ?_ hℓx
        calc layerScale L k Ω x * ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖
            ≤ B * N := hu1 x μ
          _ = layerScale L k Ω x * (B * Real.sqrt (Fintype.card κ) * layerScale L k Ω x) := by
            rw [hN]
            ring
      calc |χ (x + Pi.single μ 1) - χ x| * ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖
          ≤ ε₁ / layerScale L k Ω x *
            (B * Real.sqrt (Fintype.card κ) * layerScale L k Ω x) :=
            mul_le_mul hp hq (norm_nonneg _) hp0
        _ = ε₁ * (B * Real.sqrt (Fintype.card κ)) := by
            rw [show ε₁ / layerScale L k Ω x *
              (B * Real.sqrt (Fintype.card κ) * layerScale L k Ω x) =
              ε₁ / layerScale L k Ω x * layerScale L k Ω x * (B * Real.sqrt (Fintype.card κ))
              by ring, div_mul_cancel₀ ε₁ hℓx0]
    have hbwd : ∀ μ : ι, |χ (x - Pi.single μ 1) - χ x| *
        ‖euclideanField (torusDiffMatrix U *ᵥ u) (x - Pi.single μ 1, μ)‖ ≤
          ε₁ * (B * Real.sqrt (Fintype.card κ)) * (L : ℝ) ^ 2 := fun μ ↦ by
      have hp : |χ (x - Pi.single μ 1) - χ x| ≤ ε₁ / layerScale L k Ω (x - Pi.single μ 1) := by
        have := h₁ (x - Pi.single μ 1) μ
        rwa [sub_add_cancel, abs_sub_comm] at this
      have hp0 : 0 ≤ ε₁ / layerScale L k Ω (x - Pi.single μ 1) := (abs_nonneg _).trans hp
      have hℓx' := hℓ (x - Pi.single μ 1)
      have hlay : layer k Ω x ≤ layer k Ω (x - Pi.single μ 1) + 1 := by
        have := layer_add_single_le hgeom hsep₁ le_rfl (x - Pi.single μ 1) μ
        rwa [sub_add_cancel] at this
      have hsc : layerScale L k Ω x ≤ L * layerScale L k Ω (x - Pi.single μ 1) :=
        layerScale_le_mul hgeom.one_le hlay
      have hsc2 : layerScale L k Ω x ^ 2 ≤
          (L : ℝ) ^ 2 * layerScale L k Ω (x - Pi.single μ 1) ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hℓx.le hsc 2
      have hq : ‖euclideanField (torusDiffMatrix U *ᵥ u) (x - Pi.single μ 1, μ)‖ ≤
          B * Real.sqrt (Fintype.card κ) * (L : ℝ) ^ 2 * layerScale L k Ω (x - Pi.single μ 1) := by
        refine le_of_mul_le_mul_left ?_ hℓx'
        calc layerScale L k Ω (x - Pi.single μ 1) *
              ‖euclideanField (torusDiffMatrix U *ᵥ u) (x - Pi.single μ 1, μ)‖
            ≤ B * N := hu1 _ μ
          _ = B * Real.sqrt (Fintype.card κ) * layerScale L k Ω x ^ 2 := by
            rw [hN]
            ring
          _ ≤ B * Real.sqrt (Fintype.card κ) *
              ((L : ℝ) ^ 2 * layerScale L k Ω (x - Pi.single μ 1) ^ 2) :=
            mul_le_mul_of_nonneg_left hsc2 hBm
          _ = layerScale L k Ω (x - Pi.single μ 1) * (B * Real.sqrt (Fintype.card κ) *
              (L : ℝ) ^ 2 * layerScale L k Ω (x - Pi.single μ 1)) := by ring
      calc |χ (x - Pi.single μ 1) - χ x| *
            ‖euclideanField (torusDiffMatrix U *ᵥ u) (x - Pi.single μ 1, μ)‖
          ≤ ε₁ / layerScale L k Ω (x - Pi.single μ 1) * (B * Real.sqrt (Fintype.card κ) *
            (L : ℝ) ^ 2 * layerScale L k Ω (x - Pi.single μ 1)) :=
            mul_le_mul hp hq (norm_nonneg _) hp0
        _ = ε₁ * (B * Real.sqrt (Fintype.card κ)) * (L : ℝ) ^ 2 := by
            rw [show ε₁ / layerScale L k Ω (x - Pi.single μ 1) * (B * Real.sqrt (Fintype.card κ) *
              (L : ℝ) ^ 2 * layerScale L k Ω (x - Pi.single μ 1)) =
              ε₁ / layerScale L k Ω (x - Pi.single μ 1) * layerScale L k Ω (x - Pi.single μ 1) *
                (B * Real.sqrt (Fintype.card κ) * (L : ℝ) ^ 2) by ring,
              div_mul_cancel₀ ε₁ hℓx'.ne']
            ring
    have hlap : |∑ μ, (χ (x + Pi.single μ 1) + χ (x - Pi.single μ 1) - 2 * χ x)| *
        ‖euclideanField u x‖ ≤ ε₂ * (B * Real.sqrt (Fintype.card κ)) := by
      calc |∑ μ, (χ (x + Pi.single μ 1) + χ (x - Pi.single μ 1) - 2 * χ x)| *
            ‖euclideanField u x‖
          ≤ ε₂ / layerScale L k Ω x ^ 2 * (B * N) :=
            mul_le_mul (h₂ x) (hu0 x) (norm_nonneg _) (div_nonneg hε₂ (by positivity))
        _ = ε₂ * (B * Real.sqrt (Fintype.card κ)) := by
            rw [hN, show ε₂ / layerScale L k Ω x ^ 2 *
              (B * (Real.sqrt (Fintype.card κ) * layerScale L k Ω x ^ 2)) =
              ε₂ / layerScale L k Ω x ^ 2 * layerScale L k Ω x ^ 2 *
                (B * Real.sqrt (Fintype.card κ)) by ring,
              div_mul_cancel₀ ε₂ (pow_ne_zero 2 hℓx0)]
    have hcell : |cellWeight L k Ω a (layerCorner L k Ω x)| *
        ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
          |χ x - χ y| * ‖euclideanField u y‖ ≤ a * ε₃ * (B * Real.sqrt (Fintype.card κ)) := by
      have hcard := card_filter_layerCorner_eq hL0 hgeom.pow_dvd hgeom.nested hgeom.block
        (layerCorner_layerCorner hL0 hgeom.nested hgeom.block x)
      rw [layerScale_layerCorner hgeom] at hcard
      have hW0 : 0 ≤ a / layerScale L k Ω x ^ (2 + Fintype.card ι) :=
        div_nonneg ha.le (pow_nonneg hℓx.le _)
      have hW : |cellWeight L k Ω a (layerCorner L k Ω x)| =
          a / layerScale L k Ω x ^ (2 + Fintype.card ι) := by
        rw [cellWeight, layerScale_layerCorner hgeom, abs_of_nonneg hW0]
      have hsumle : ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
          |χ x - χ y| * ‖euclideanField u y‖ ≤
          layerScale L k Ω x ^ Fintype.card ι * (ε₃ * (B * N)) := by
        rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun y hy ↦ ?_
        rw [Finset.mem_filter] at hy
        exact mul_le_mul (h₃ x y hy.2.symm) (hu0 y) (norm_nonneg _) hε₃
      rw [hW]
      calc a / layerScale L k Ω x ^ (2 + Fintype.card ι) *
            ∑ y ∈ univ.filter (fun y ↦ layerCorner L k Ω y = layerCorner L k Ω x),
              |χ x - χ y| * ‖euclideanField u y‖
          ≤ a / layerScale L k Ω x ^ (2 + Fintype.card ι) *
            (layerScale L k Ω x ^ Fintype.card ι * (ε₃ * (B * N))) :=
            mul_le_mul_of_nonneg_left hsumle hW0
        _ = a * ε₃ * (B * Real.sqrt (Fintype.card κ)) := by
            rw [hN, pow_add, show a / (layerScale L k Ω x ^ 2 *
              layerScale L k Ω x ^ Fintype.card ι) * (layerScale L k Ω x ^ Fintype.card ι *
                (ε₃ * (B * (Real.sqrt (Fintype.card κ) * layerScale L k Ω x ^ 2)))) =
              a * ε₃ * (B * Real.sqrt (Fintype.card κ)) * ((layerScale L k Ω x ^ 2 *
                layerScale L k Ω x ^ Fintype.card ι) / (layerScale L k Ω x ^ 2 *
                  layerScale L k Ω x ^ Fintype.card ι)) by ring,
              div_self (mul_pos (pow_pos hℓx 2) (pow_pos hℓx _)).ne', mul_one]
    rw [hsum, hKf]
    calc ‖(⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ *ᵥ u) (x, i)‖
        ≤ ‖euclideanField
            (⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ *ᵥ u) x‖ :=
          PiLp.norm_apply_le
            (euclideanField (⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ *ᵥ u)
              x) i
      _ ≤ _ := norm_euclideanField_lie_cutoffDiagonal_multiscaleOperator_le
          hMk.norm_le U χ a u x
      _ ≤ (∑ _μ : ι, (ε₁ * (B * Real.sqrt (Fintype.card κ)) +
            ε₁ * (B * Real.sqrt (Fintype.card κ)) * (L : ℝ) ^ 2)) +
          ε₂ * (B * Real.sqrt (Fintype.card κ)) + a * ε₃ * (B * Real.sqrt (Fintype.card κ)) :=
          add_le_add (add_le_add (Finset.sum_le_sum fun μ _ ↦ add_le_add (hfwd μ) (hbwd μ))
            hlap) hcell
      _ = C := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hC]
          ring
  have hle : weightedRowNorm (fun r y : (ι → ZMod n) × κ ↦
      (⟨(layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2, sq_nonneg _⟩ : ℝ≥0))
      (⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ * G * H) ≤ C.toNNReal := by
    refine weightedRowNorm_le_iff.2 fun r ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC0, NNReal.coe_sum]
    change ∑ y, (layerScale L k Ω r.1 / layerScale L k Ω y.1) ^ 2 *
      ‖(⁅H, multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a⁆ * G * H) r y‖ ≤ C
    exact hrow r
  have := NNReal.coe_le_coe.2 hle
  rwa [Real.coe_toNNReal _ hC0] at this

end UniformDefect

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.euclideanField_diagonal_ofReal_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.euclideanField_diagonal_ofReal_mulVec

/-- info:
'LatticeGauge.Multiscale.euclideanField_cutoffDiagonal_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.euclideanField_cutoffDiagonal_mulVec

/-- info:
'LatticeGauge.Multiscale.euclideanField_lie_cutoffDiagonal_conjTranspose_mul_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.euclideanField_lie_cutoffDiagonal_conjTranspose_mul_mulVec

/-- info:
'LatticeGauge.Multiscale.euclideanField_lie_cutoffDiagonal_averagingTerm_mulVec' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.euclideanField_lie_cutoffDiagonal_averagingTerm_mulVec

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_lie_cutoffDiagonal_multiscaleOperator_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_lie_cutoffDiagonal_multiscaleOperator_le

/-- info:
'LatticeGauge.Multiscale.exists_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_weightedRowNorm_lie_cutoffDiagonal_chartInverse_le
