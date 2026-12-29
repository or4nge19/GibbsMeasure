/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleSlice
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauSolve
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCover
public import GibbsMeasure.Model.LatticeGauge.MultiscaleFlat
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeCoercive

/-!
# Coercivity of the gauge-fixed form of the `1`-forms at the trivial gauge field

On the torus `(ℤ/n)^ι` with a multiscale geometry `Ω`, the **line sums on the bonds of the
levels** (CMP 99 (1985), 389, (3.16): `Q_j`, `b ∈ Λ_j`, `IsLevelBond`) form a matrix
(`levelLineSumMatrix`, rows `LevelBond S L k Ω × κ`) whose weighted energy is the averaging energy,
`∑_b W_b ‖(Q v)_b‖² = lineAverageEnergy` (`sum_mul_norm_levelLineSumMatrix_mulVec_sq`,
`W = levelBondWeight`).

With the curl `C` (`covariantCurlMatrix`), the gradient `X = D` read on the gauge functions
(`torusDiffMatrix`), and the Landau projection `R` onto `Δ N(Q')` (`multiscaleLandauProjection`, the
covariant axial cell sum `Q'`), the **gauge-fixed form**

  `h(A) = ‖C A‖² + ‖R Dᴴ A‖² + lineAverageEnergy A`

is the quadratic form of `Cᴴ C + D R Dᴴ + Qᴴ W Q` (`Matrix.re_star_dotProduct_gaugeFixed_mulVec`),
the operator `Δ_a = Δ + D R D* + Q* a Q` of T. Bałaban, CMP 99 (1985), 389, (3.26), at `U = 1`,
with `½ Cᴴ C = Δ`. **It is coercive uniformly in the volume, the depth and the domains**
(`exists_sum_mul_norm_sq_le_gaugeFixed_one`): there are `K` and `ϱ₀`, depending on `d`, the number
of colours, `L` and `a` only, such that for every multiscale geometry with `3 L^k < n` separated by
`ϱ ≥ ϱ₀`,

  `∑_b ℓ(b)^{-2} ‖A b‖² ≤ K h(A)`.

This is `Matrix.sum_mul_norm_sq_le_gaugeFixed` with `e = 0` (`sum_mul_norm_sq_le_gaugeFixed_one`):
the slice is the multiscale slice
(`exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_multiscale`), the
curl and the line sums of a gauge direction of `N(Q')` vanish
(`covariantCurlMatrix_one_mulVec_torusDiffMatrix_one_mulVec`,
`levelLineSumMatrix_one_mulVec_torusDiffMatrix_one_mulVec`), and the solution operators are bounded
by the scale bounds of `G'` (`multiscaleOperatorOn_scale_bounds_le`) and of the Landau projection
(`landauProjection_scale_bounds`), with the weighted bound of `(Q' G'² Q'*)⁻¹`
(`exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The line sums on the bonds of the levels as a matrix -/

section LineSumMatrix

/-- **The bonds of the levels** (T. Bałaban, CMP 99 (1985), 389, (3.16), `b ∈ Λ_j`, `j ≤ k`):
the triples `(j, y, μ)` with `IsLevelBond S L k Ω j y μ`. -/
abbrev LevelBond (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) : Type _ :=
  {r : (Fin (k + 1) × (ι → ZMod n)) × ι // IsLevelBond S L k Ω r.1.1 r.1.2 r.2}

omit [DecidableEq κ] in
/-- The line sums are homogeneous in the `1`-form. -/
theorem levelLineSum_smul (o : List ι) (L j : ℕ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (c : ℂ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (y : ι → ZMod n) (μ : ι) :
    levelLineSum o L j U (c • v) y μ = c • levelLineSum o L j U v y μ := by
  have he : ∀ z, euclideanField (c • v) z = c • euclideanField v z := fun z ↦ by ext i; rfl
  simp only [levelLineSum, he, map_smul, smul_sum]

/-- **The line sums on the bonds of the levels as a matrix**:
`(Q v)((j, y, μ), i) = (Q_j v)(y, μ)_i` (`levelLineSumMatrix_mulVec`), the rows the bonds of the
levels (`LevelBond`) and the colours. -/
noncomputable def levelLineSumMatrix (S : Finset (ι → ZMod n)) (o : List ι) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) :
    Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
  LinearMap.toMatrix'
    { toFun := fun v b ↦ levelLineSum o L b.1.1.1.1 U v b.1.1.1.2 b.1.1.2 b.2
      map_add' := fun v w ↦ funext fun b ↦ by
        simp only [levelLineSum_add, Pi.add_apply, PiLp.add_apply]
      map_smul' := fun c v ↦ funext fun b ↦ by
        simp only [levelLineSum_smul, RingHom.id_apply, Pi.smul_apply, PiLp.smul_apply] }

theorem levelLineSumMatrix_mulVec (S : Finset (ι → ZMod n)) (o : List ι) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (b : LevelBond S L k Ω × κ) :
    (levelLineSumMatrix S o L k Ω U *ᵥ v) b =
      levelLineSum o L b.1.1.1.1 U v b.1.1.1.2 b.1.1.2 b.2 := by
  rw [levelLineSumMatrix, LinearMap.toMatrix'_mulVec]
  rfl

/-- **The weighted energy of the line-sum matrix is the averaging energy** (CMP 99 (3.16)):
`∑_b W_b ‖(Q v)_b‖² = lineAverageEnergy`, `W = levelBondWeight` of the level of the bond. -/
theorem sum_mul_norm_levelLineSumMatrix_mulVec_sq (S : Finset (ι → ZMod n)) (o : List ι)
    (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (a : ℝ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ b : LevelBond S L k Ω × κ, levelBondWeight (Fintype.card ι) L b.1.1.1.1 a *
        ‖(levelLineSumMatrix S o L k Ω U *ᵥ v) b‖ ^ 2 =
      lineAverageEnergy S o L k Ω U a v := by
  simp only [levelLineSumMatrix_mulVec]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ r : LevelBond S L k Ω, ∑ i, levelBondWeight (Fintype.card ι) L r.1.1.1 a *
      ‖levelLineSum o L r.1.1.1 U v r.1.1.2 r.1.2 i‖ ^ 2 =
      levelBondWeight (Fintype.card ι) L r.1.1.1 a *
        ‖levelLineSum o L r.1.1.1 U v r.1.1.2 r.1.2‖ ^ 2 := fun r ↦ by
    rw [← mul_sum, EuclideanSpace.norm_sq_eq]
  rw [sum_congr rfl fun r _ ↦ h1 r]
  rw [← Finset.sum_subtype (univ.filter fun r : (Fin (k + 1) × (ι → ZMod n)) × ι ↦
      IsLevelBond S L k Ω r.1.1 r.1.2 r.2) (fun r ↦ by simp)
    (fun r ↦ levelBondWeight (Fintype.card ι) L r.1.1 a *
      ‖levelLineSum o L r.1.1 U v r.1.2 r.2‖ ^ 2), sum_filter, lineAverageEnergy]
  simp only [Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]

end LineSumMatrix

/-! ### The gauge directions at the trivial gauge field -/

section Flat

omit [Fintype ι] [NeZero n] in
/-- **The curl of a gradient vanishes.** -/
theorem torusCurl_grad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : (ι → ZMod n) → E) (μ ν : ι) (x : ι → ZMod n) :
    torusCurl (fun μ x ↦ f (x + Pi.single μ 1) - f x) μ ν x = 0 := by
  simp only [torusCurl]
  rw [add_right_comm x (Pi.single μ 1) (Pi.single ν 1)]
  abel

/-- **The flat curl of a gradient vanishes**: `C (D w) = 0` at `U = 1`. -/
theorem covariantCurlMatrix_one_mulVec_torusDiffMatrix_one_mulVec (w : (ι → ZMod n) × κ → ℂ) :
    covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ
      (torusDiffMatrix 1 *ᵥ w) = 0 := by
  funext p
  obtain ⟨⟨x, μ, ν⟩, i⟩ := p
  have h := euclideanField_covariantCurlMatrix_one_mulVec (torusDiffMatrix 1 *ᵥ w) x μ ν
  simp only [euclideanField_torusDiffMatrix_one_mulVec, torusCurl_grad] at h
  have h2 := congrArg (fun z : 𝔼 ↦ z i) h
  simpa only [euclideanField, PiLp.toLp_apply, PiLp.zero_apply, Pi.zero_apply] using h2

omit [DecidableEq κ] in
/-- A matrix read on the fields of `univ` is the matrix on the fields. -/
theorem submatrix_mulVec_univ {α : Type*} (M : Matrix α ((ι → ZMod n) × κ) ℂ)
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ) :
    M.submatrix id Subtype.val *ᵥ l = M *ᵥ fun x ↦ l ⟨x, mem_univ x.1⟩ := by
  funext b
  simp only [mulVec, dotProduct, submatrix_apply, id]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv
    (p := fun x : (ι → ZMod n) × κ ↦ x.1 ∈ (univ : Finset (ι → ZMod n))) fun x ↦ mem_univ x.1)
    _ _ fun x ↦ rfl

omit [DecidableEq κ] in
/-- The averaging read on `univ` is the averaging of the fields. -/
theorem averageOn_univ_mulVec {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (i : CornerIndex L k Ω univ κ) :
    (averageOn univ L k Ω Q *ᵥ l) i = (Q *ᵥ fun x ↦ l ⟨x, mem_univ x.1⟩) i.1 := by
  simp only [averageOn, mulVec, dotProduct, submatrix_apply]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv
    (p := fun x : (ι → ZMod n) × κ ↦ x.1 ∈ (univ : Finset (ι → ZMod n))) fun x ↦ mem_univ x.1)
    _ _ fun x ↦ rfl

/-- **The gauge functions of `N(Q')` at `U = 1`**: on `univ`, `Q' l = 0` for the flat axial cell
sum iff every cell sum of `l` vanishes. -/
theorem averageOn_univ_layerCellSumMatrix_one_mulVec_eq_zero_iff {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (o : List ι)
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ) :
    averageOn univ L k Ω
        (layerCellSumMatrix o L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) *ᵥ
      l = 0 ↔
      ∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        euclideanField (fun x ↦ l ⟨x, mem_univ x.1⟩) x = 0 := by
  have h : ∀ c i, (layerCellSumMatrix o L k Ω
      (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ
        fun x ↦ l ⟨x, mem_univ x.1⟩) (c, i) =
      (∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        euclideanField (fun x ↦ l ⟨x, mem_univ x.1⟩) x) i := fun c i ↦ by
    rw [layerCellSumMatrix_mulVec]
    simp [layerTransport_one]
  constructor
  · intro h0 c hc
    ext i
    have := congrFun h0 ⟨(c, i), hc, mem_univ c⟩
    rw [averageOn_univ_mulVec, h] at this
    simpa using this
  · intro h0
    funext i
    obtain ⟨⟨c, j⟩, hc, hcS⟩ := i
    rw [averageOn_univ_mulVec]
    dsimp only
    rw [h, h0 c hc]
    simp

/-- **The line sums of a flat gauge direction of `N(Q')` vanish** on the bonds of the levels:
if every cell sum of `w` vanishes, `Q (D w) = 0`. -/
theorem levelLineSumMatrix_one_mulVec_torusDiffMatrix_one_mulVec {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) (S : Finset (ι → ZMod n))
    (o : List ι) {w : (ι → ZMod n) × κ → ℂ}
    (hw : ∀ c, layerCorner L k Ω c = c →
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), euclideanField w x = 0) :
    levelLineSumMatrix S o L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ
      (torusDiffMatrix 1 *ᵥ w) = 0 := by
  funext b
  obtain ⟨⟨⟨⟨⟨j, hj⟩, y⟩, μ⟩, -, hy, hy', -, -⟩, i⟩ := b
  rw [levelLineSumMatrix_mulVec]
  dsimp only
  have hLn : L ^ j ∣ n := (pow_dvd_pow L (Nat.le_of_lt_succ hj)).trans hgeom.pow_dvd
  rw [levelLineSum_one_torusDiffMatrix_mulVec o hgeom.one_le hLn,
    levelBlockSum_one_eq_zero hgeom o hw hy, levelBlockSum_one_eq_zero hgeom o hw hy', sub_zero]
  simp

end Flat

/-! ### A separation for the scale bounds of `G'` -/

section Separation

open Filter Topology

/-- **A rate of the multiscale estimate below any threshold**: some `0 < ε ≤ 1` has
`multiscaleError d m a γ ε < s`, for every `s > 0` (`exists_multiscaleError_lt_one` at `s = 1`). -/
theorem exists_multiscaleError_lt (d m : ℕ) (a γ : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ multiscaleError d m a γ ε < s := by
  have hc : Continuous fun ε : ℝ ↦ multiscaleError d m a γ ε := by
    unfold multiscaleError
    fun_prop
  have h0 : multiscaleError d m a γ 0 = 0 := by simp [multiscaleError]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), multiscaleError d m a γ ε < s ∧ ε ≤ 1 := by
    refine Filter.Eventually.and ?_ ?_
    · have := (hc.tendsto 0).eventually (gt_mem_nhds (show multiscaleError d m a γ 0 < s by
        rw [h0]; exact hs))
      exact nhdsWithin_le_nhds this
    · exact nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨ε, ⟨h1, h2⟩, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨ε, hpos, h2, h1⟩

/-- **A separation for the scale bounds of `G'`** (`multiscaleOperatorOn_scale_bounds_le`): some
`ϱ > 1` has `log L / (ϱ - 1) ≤ 1` and `multiscaleError d m a γ (log L / (ϱ - 1)) ≤ 1/4`. -/
theorem exists_one_lt_and_multiscaleError_le (d m L : ℕ) (a γ : ℝ) :
    ∃ ϱ : ℝ, 1 < ϱ ∧ Real.log L / (ϱ - 1) ≤ 1 ∧
      multiscaleError d m a γ (Real.log L / (ϱ - 1)) ≤ 1 / 4 := by
  obtain ⟨ε, hε, hε1, hs⟩ := exists_multiscaleError_lt d m a γ (by norm_num : (0 : ℝ) < 1 / 4)
  rcases (Real.log_natCast_nonneg L).eq_or_lt with h0 | hpos
  · have hm : multiscaleError d m a γ 0 = 0 := by simp [multiscaleError]
    refine ⟨2, by norm_num, ?_, ?_⟩
    · rw [← h0]; norm_num
    · rw [← h0, zero_div, hm]; norm_num
  · have e : 1 + Real.log L / ε - 1 = Real.log L / ε := by ring
    refine ⟨1 + Real.log L / ε, by have := div_pos hpos hε; linarith, ?_, ?_⟩
    · rw [e, div_div_cancel₀ hpos.ne']; exact hε1
    · rw [e, div_div_cancel₀ hpos.ne']; exact hs.le

end Separation

/-! ### Coercivity of the flat gauge-fixed form -/

section Coercive

/-- **The constant of the flat gauge-fixed form**: `18 (1 + c₁) c_P + 3 C_G`, with
`C_G = greenScaleConst d m L 1 γ ϱ_G` (`γ = cellBound d (1/2) 1 0`), `c₁ = 2 C_G + 2 C_G³ m⁴ C_K`
and `c_P = multiscaleSliceConst d L · max 1 a⁻¹`. -/
noncomputable def gaugeFixedOneConst (d m L : ℕ) (a ϱG CK : ℝ) : ℝ :=
  18 * (1 + (2 * greenScaleConst d m L 1 (cellBound d (1 / 2) 1 0) ϱG +
      2 * greenScaleConst d m L 1 (cellBound d (1 / 2) 1 0) ϱG ^ 3 * (m : ℝ) ^ 4 * CK)) *
    (multiscaleSliceConst d L * max 1 a⁻¹) +
  3 * greenScaleConst d m L 1 (cellBound d (1 / 2) 1 0) ϱG

theorem gaugeFixedOneConst_nonneg {d m L : ℕ} {a ϱG CK : ℝ} (hd : 0 < d) (hCK : 0 ≤ CK) :
    0 ≤ gaugeFixedOneConst d m L a ϱG CK := by
  have hγ : 0 < cellBound d (1 / 2) 1 0 := cellBound_half_pos (by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    rw [zero_pow two_ne_zero, mul_zero]
    exact lt_min (by positivity) one_pos)
  have h1 := greenScaleConst_nonneg (d := d) (m := m) (L := L) (a := 1) (ϱ := ϱG) hγ
  have h2 := multiscaleSliceConst_nonneg d L
  unfold gaugeFixedOneConst
  positivity

variable [LinearOrder ι] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **Coercivity of the flat gauge-fixed form on one multiscale geometry** (`3 L^k < n`,
separation `ϱ ≥ sliceSeparation d L`, a separation `1 < ϱ_G ≤ ϱ` of the scale bounds of `G'`, and
the weighted bound `C_K` of `(Q' G'² Q'*)⁻¹`, `a > 0`):
`∑_b ℓ(b)^{-2} ‖A b‖² ≤ K (‖C A‖² + ‖R Dᴴ A‖² + lineAverageEnergy A)`,
`K = gaugeFixedOneConst d m L a ϱ_G C_K`. -/
theorem sum_mul_norm_sq_le_gaugeFixed_one [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (h3 : 3 * L ^ k < n) {ϱ ϱG : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (hϱ : sliceSeparation (Fintype.card ι) L ≤ ϱ) (hϱG : 1 < ϱG) (hϱGϱ : ϱG ≤ ϱ)
    (hθ1 : Real.log L / (ϱG - 1) ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) 1
      (cellBound (Fintype.card ι) (1 / 2) 1 0) (Real.log L / (ϱG - 1)) ≤ 1 / 4)
    {CK : ℝ} (hCK : 0 ≤ CK)
    (hK : ∀ f : CornerIndex L k Ω univ κ → ℂ,
      ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
          ‖((cornerGreenSq univ L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
            (layerCellSumMatrix o L k Ω 1) 1)⁻¹ *ᵥ f) i‖ ^ 2 ≤
        CK * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4))
    {a : ℝ} (ha : 0 < a) (A : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤
      gaugeFixedOneConst (Fintype.card ι) (Fintype.card κ) L a ϱG CK *
        (∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ A) p‖ ^ 2 +
          ∑ x, ‖(multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *ᵥ
            (((torusDiffMatrix 1).submatrix id Subtype.val)ᴴ *ᵥ A)) x‖ ^ 2 +
          lineAverageEnergy univ o L k Ω 1 a A) := by
  have hγ : 0 < cellBound (Fintype.card ι) (1 / 2) 1 0 := cellBound_one_pos (ι := ι) one_pos
  have hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hS : ∀ x ∈ (univ : Finset (ι → ZMod n)), layerCorner L k Ω x ∈ univ :=
    fun x _ ↦ mem_univ _
  have hB := isUnit_multiscaleOperatorOn hgeom zero_le_one hγ hQ univ
  have hKu := isUnit_cornerGreenSq_layerCellSumMatrix univ hB
  have hRR := (isStarProjection_multiscaleLandauProjection univ hKu).isIdempotentElem.eq
  have hsepG : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱG * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ) :=
    fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱGϱ (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  obtain ⟨hG1, hG2, hG3, hG4, hG5, hG6⟩ :=
    multiscaleOperatorOn_scale_bounds_le hgeom zero_le_one hγ hQ univ hϱG hsepG hθ1 hs
  set CG := greenScaleConst (Fintype.card ι) (Fintype.card κ) L 1
    (cellBound (Fintype.card ι) (1 / 2) 1 0) ϱG with hCG
  have hCG0 : 0 ≤ CG := greenScaleConst_nonneg hγ
  have hc₁ : 0 ≤ 2 * CG + 2 * CG ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CK := by positivity
  have hcP : 0 ≤ multiscaleSliceConst (Fintype.card ι) L * max 1 a⁻¹ :=
    mul_nonneg (multiscaleSliceConst_nonneg _ _) (le_max_of_le_left zero_le_one)
  refine (Matrix.sum_mul_norm_sq_le_gaugeFixed
    ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
        (ι → ZMod n) × κ))
    (covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))
    (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))
    (multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1) hRR
    (fun b ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 a)
    (fun b ↦ by simp only [levelBondWeight]; positivity)
    (fun v ↦ (layerScale L k Ω v.1.1 ^ 2)⁻¹) (fun v ↦ inv_nonneg.2 (by positivity))
    (fun x ↦ (layerScale L k Ω x.1.1 ^ 4)⁻¹)
    {l | averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0}
    (c₁ := 2 * CG + 2 * CG ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CK) (c₂ := CG) (c₃ := CG)
    (c₄ := 2 * CG + 2 * CG ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CK)
    (cP := multiscaleSliceConst (Fintype.card ι) L * max 1 a⁻¹) (e := 0)
    hc₁ hCG0 hCG0 hcP le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) A).trans (le_of_eq ?_)
  · -- `R` fixes the Laplacians of `N(Q')`
    intro μ hμ
    exact (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hQ.supp univ hS hB hKu _).2
      ⟨μ, hμ, by rw [laplacianOn_eq_conjTranspose_mul, mulVec_mulVec]⟩
  · -- every `R f` is a Laplacian of `N(Q')`
    intro f
    obtain ⟨l, hl, hΔ⟩ := (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hQ.supp univ hS hB
      hKu (multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *ᵥ f)).1
      (by rw [mulVec_mulVec, hRR])
    exact ⟨l, hl, by rw [mulVec_mulVec, ← laplacianOn_eq_conjTranspose_mul, hΔ]⟩
  · -- the solution operator on `R f`
    intro μ hμ f hf
    rw [eq_inv_multiscaleOperatorOn_mulVec hgeom hQ.supp univ hS hB hμ hf]
    simp only [inv_mul_eq_div]
    exact ⟨hG2 _, hG1 _⟩
  · -- the solution operator on `R Xᴴ A'`
    intro μ hμ A' hA'
    rw [eq_inv_multiscaleOperatorOn_mulVec hgeom hQ.supp univ hS hB hμ hA']
    simp only [inv_mul_eq_div]
    exact landauProjection_scale_bounds hgeom hQ.supp hQ.norm_apply_le univ hCG0 hCK
      hG2 hG1 hG3 hG4 hG5 hG6 hK A'
  · -- the line sums see no gauge direction of `N(Q')`
    intro μ hμ
    rw [submatrix_mulVec_univ]
    exact levelLineSumMatrix_one_mulVec_torusDiffMatrix_one_mulVec hgeom univ o
      ((averageOn_univ_layerCellSumMatrix_one_mulVec_eq_zero_iff o μ).1 hμ)
  · -- the curl of a gauge direction vanishes
    intro μ
    rw [submatrix_mulVec_univ, covariantCurlMatrix_one_mulVec_torusDiffMatrix_one_mulVec,
      zero_mul]
    simp
  · -- the slice
    intro A'
    obtain ⟨w, hw, hbd⟩ :=
      exists_sum_euclideanField_eq_zero_and_sum_div_norm_sub_torusDiffMatrix_sq_le_multiscale
        hgeom h3 hsep hϱ o ha A'
    refine ⟨fun x ↦ w x.1, (averageOn_univ_layerCellSumMatrix_one_mulVec_eq_zero_iff o _).2 hw,
      ?_⟩
    rw [submatrix_mulVec_univ, sum_mul_norm_levelLineSumMatrix_mulVec_sq]
    exact hbd
  · rw [sum_mul_norm_levelLineSumMatrix_mulVec_sq, gaugeFixedOneConst, ← hCG]
    ring

variable (ι κ) in
/-- **The flat gauge-fixed form is coercive, uniformly in the volume, the depth and the domains**
(T. Bałaban, CMP 99 (1985), 389, (3.26) at `U = 1`; rs17 §19): for `L ≥ 1` and `a > 0` there are
`K ≥ 0` and `ϱ₀` such that on every multiscale geometry with `3 L^k < n` separated by `ϱ ≥ ϱ₀`,
`∑_b ℓ(b)^{-2} ‖A b‖² ≤ K (‖C A‖² + ‖R Dᴴ A‖² + lineAverageEnergy A)`, `R` the Landau projection
onto `Δ N(Q')`. -/
theorem exists_sum_mul_norm_sq_le_gaugeFixed_one_of_lt [Nonempty ι] [Nonempty κ]
    {L : ℕ} (hL : 1 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ K ϱ₀ : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
          ℝ)) →
      ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
        ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ A) p‖ ^ 2 +
            ∑ x, ‖(multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *ᵥ
              (((torusDiffMatrix 1).submatrix id Subtype.val)ᴴ *ᵥ A)) x‖ ^ 2 +
            lineAverageEnergy univ o L k Ω 1 a A) := by
  have hd : 0 < Fintype.card ι := Fintype.card_pos
  obtain ⟨CK, ϱK, hCK, -, hKall⟩ := exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le ι κ hL
    one_pos le_rfl (by
      have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hd
      rw [zero_pow two_ne_zero, mul_zero]
      exact lt_min (by positivity) one_pos)
  obtain ⟨ϱG, hϱG, hθ1, hs⟩ := exists_one_lt_and_multiscaleError_le (Fintype.card ι)
    (Fintype.card κ) L 1 (cellBound (Fintype.card ι) (1 / 2) 1 0)
  refine ⟨gaugeFixedOneConst (Fintype.card ι) (Fintype.card κ) L a ϱG CK,
    max (max (sliceSeparation (Fintype.card ι) L) ϱK) ϱG, gaugeFixedOneConst_nonneg hd hCK,
    fun n _ k Ω o hgeom ho ho' h3 ϱ hϱ hsep A ↦ ?_⟩
  have hsepK : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱK * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ((le_max_left _ _).trans hϱ))
      (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  exact sum_mul_norm_sq_le_gaugeFixed_one hgeom ho ho' h3 hsep
    ((le_max_left _ _).trans ((le_max_left _ _).trans hϱ)) hϱG ((le_max_right _ _).trans hϱ) hθ1
    hs hCK (fun f ↦ hKall n k Ω 1 o hgeom ho ho'
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]) hsepK univ
      (fun x _ ↦ mem_univ x) f) ha A

variable (ι κ) in
/-- Flat gauge-fixed coercivity on every periodic volume permitted by the geometry.
The finite-cover degree cancels exactly in all three native energy terms. -/
theorem exists_sum_mul_norm_sq_le_gaugeFixed_one [Nonempty ι] [Nonempty κ] {L : ℕ} (hL : 1 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ K ϱ₀ : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
          ℝ)) →
      ∀ A : ((ι → ZMod n) × ι) × κ → ℂ,
        ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ A) p‖ ^ 2 +
            ∑ x, ‖(multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *ᵥ
              (((torusDiffMatrix 1).submatrix id Subtype.val)ᴴ *ᵥ A)) x‖ ^ 2 +
            lineAverageEnergy univ o L k Ω 1 a A) := by
  obtain ⟨K, ϱ₀, hK, H⟩ := exists_sum_mul_norm_sq_le_gaugeFixed_one_of_lt ι κ hL ha
  refine ⟨K, ϱ₀, hK, fun n _ k Ω o hgeom ho ho' ϱ hϱ hsep A ↦ ?_⟩
  let h : n ∣ 4 * n := dvd_mul_left n 4
  let Ω' := fun j ↦ univ.filter (Abelian.torusReduce ι h · ∈ Ω j)
  let A' : ((ι → ZMod (4 * n)) × ι) × κ → ℂ :=
    fun b ↦ A ((Abelian.torusReduce ι h b.1.1, b.1.2), b.2)
  have hg' := hgeom.filter_torusReduce h
  have h3 : 3 * L ^ k < 4 * n := by
    have := Nat.le_of_dvd (NeZero.pos n) hgeom.pow_dvd
    have := NeZero.pos n
    omega
  have hs : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω' j, ∀ y ∈ Ω' (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (4 * n)))).dist x y : ℝ) := by
    intro j hj hjk x hx y hy
    have hx' : Abelian.torusReduce ι h x ∉ Ω j := by simpa [Ω'] using hx
    have hy' : Abelian.torusReduce ι h y ∈ Ω (j + 1) := (mem_filter.1 hy).2
    exact (hsep j hj hjk _ hx' _ hy').trans_le
      (by exact_mod_cast dist_torusReduce_le h x y)
  have HC := H (4 * n) k Ω' o hg' ho ho' h3 ϱ hϱ hs A'
  let N : ℝ := #(univ.filter (Abelian.torusReduce ι h · = 0))
  have hN : 0 < N := by
    have hn : 0 < #(univ.filter (Abelian.torusReduce ι h · = 0)) :=
      card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, map_zero _⟩⟩
    change (0 : ℝ) < (#(univ.filter (Abelian.torusReduce ι h · = 0)) : ℝ)
    exact_mod_cast hn
  have hsum (f : (ι → ZMod n) → ℝ) :
      ∑ x, f (Abelian.torusReduce ι h x) = N * ∑ y, f y := by
    exact (sum_comp_torusReduce h f).trans (nsmul_eq_mul _ _)
  have hleft : ∑ b, (layerScale L k Ω' b.1.1 ^ 2)⁻¹ * ‖A' b‖ ^ 2 =
      N * ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, A', layerScale, Ω', layer_filter_torusReduce]
    exact hsum (fun x ↦ ∑ μ : ι, ∑ i : κ,
      (((L : ℝ) ^ layer k Ω x) ^ 2)⁻¹ * ‖A ((x, μ), i)‖ ^ 2)
  have hcurl (x : ι → ZMod (4 * n)) (μ ν : ι) (i : κ) :
      (covariantCurlMatrix (Pi.single · 1) (1 : LatticeLink (ι → ZMod (4 * n)) ι →
          unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ A') ((x, (μ, ν)), i) =
        (covariantCurlMatrix (Pi.single · 1) 1 *ᵥ A)
          ((Abelian.torusReduce ι h x, (μ, ν)), i) := by
    rw [covariantCurlMatrix_mulVec, covariantCurlMatrix_mulVec,
      covariantStep_one_mulVec, covariantStep_one_mulVec,
      covariantStep_one_mulVec, covariantStep_one_mulVec]
    simp only [A', map_add, Abelian.torusReduce_single]
  have hcurlsum : ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod (4 * n)) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ A') p‖ ^ 2 =
      N * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ A) p‖ ^ 2 := by
    simp only [Fintype.sum_prod_type, hcurl]
    exact hsum (fun x ↦ ∑ μ : ι, ∑ ν : ι, ∑ i : κ,
      ‖(covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *ᵥ A)
          ((x, (μ, ν)), i)‖ ^ 2)
  have hd := conjTranspose_covariantDiffMatrix_comp_map_mulVec
    (Abelian.torusReduce ι h) (Abelian.torusReduce_single h)
    (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) A
  have hr := multiscaleLandauProjection_layerCellSumMatrix_one_filter_torusReduce_mulVec
    h hgeom o ho ho' one_pos
    (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix
      id Subtype.val)ᴴ *ᵥ A)
  have hdiv : (((torusDiffMatrix (1 : LatticeLink (ι → ZMod (4 * n)) ι →
        unitary (𝔼 →L[ℂ] 𝔼))).submatrix id (Subtype.val :
          {x : (ι → ZMod (4 * n)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (4 * n)))} → _))ᴴ
            *ᵥ A') =
      fun x : {x : (ι → ZMod (4 * n)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (4 * n)))} ↦
        (((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (𝔼 →L[ℂ] 𝔼))).submatrix id Subtype.val)ᴴ *ᵥ A)
          ⟨(Abelian.torusReduce ι h x.1.1, x.1.2), mem_univ _⟩ := by
    funext x
    exact congrFun hd x.1
  have hu {t : ℕ} [NeZero t]
      (f : {x : (ι → ZMod t) × κ // x.1 ∈ (univ : Finset (ι → ZMod t))} → ℝ) :
      ∑ x, f x = ∑ x : (ι → ZMod t) × κ, f ⟨x, mem_univ _⟩ := by
    exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv
      fun x : (ι → ZMod t) × κ ↦ mem_univ x.1) _ _ fun _ ↦ rfl)
  have hrsum : ∑ x, ‖(multiscaleLandauProjection univ L k Ω' 1
        (layerCellSumMatrix o L k Ω' 1) 1 *ᵥ
          (((torusDiffMatrix 1).submatrix id Subtype.val)ᴴ *ᵥ A')) x‖ ^ 2 =
      N * ∑ x, ‖(multiscaleLandauProjection univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) 1 *ᵥ
          (((torusDiffMatrix 1).submatrix id Subtype.val)ᴴ *ᵥ A)) x‖ ^ 2 := by
    rw [hdiv]
    refine (congrArg (fun z : ({x : (ι → ZMod (4 * n)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (4 * n)))} → ℂ) ↦ ∑ x, ‖z x‖ ^ 2) hr).trans ?_
    simp only [hu, Fintype.sum_prod_type]
    exact hsum (fun x ↦ ∑ i : κ, ‖(multiscaleLandauProjection univ L k Ω 1
      (layerCellSumMatrix o L k Ω 1) 1 *ᵥ
        (((torusDiffMatrix 1).submatrix id Subtype.val)ᴴ *ᵥ A)) ⟨(x, i), mem_univ _⟩‖ ^ 2)
  have hl := lineAverageEnergy_one_filter_torusReduce h hgeom univ o a A
  simp only [mem_univ, filter_true, nsmul_eq_mul] at hl
  rw [hleft, hcurlsum, hrsum, hl] at HC
  apply (mul_le_mul_iff_right₀ hN).1
  calc
    _ ≤ _ := HC
    _ = _ := by dsimp only [N]; ring

end Coercive

end LatticeGauge.Multiscale
