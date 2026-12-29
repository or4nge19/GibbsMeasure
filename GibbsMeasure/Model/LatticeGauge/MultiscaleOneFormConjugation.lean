/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleBlockGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLaplacianCost
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineMass

/-!
# Exponential conjugation of the flat `1`-form operator

At the trivial gauge field on the torus `(ℤ/n)^ι` with a multiscale geometry, the matrix of the
operator of the `1`-forms (`multiscaleOneFormOperator univ L k Ω 1 Q' Q a` before its compression
to `BondOn univ κ`) is `T = ½ Cᴴ C + D R Dᴴ + Qᴴ W Q`. Writing `T = Δ₁ - P + M`
(rs17 (25.10)), `Δ₁ = ½ Cᴴ C + D Dᴴ` the componentwise Laplacian
(`half_curl_add_diff_one`), `P = D (1 - R) Dᴴ` the nonlocal projection term and `M = Qᴴ W Q`
the line mass, the conjugation by `e^φ` for a weight `φ` that is `t`-Lipschitz in the layer
distance costs at most `(c_d t² + c_ν v₀ t) ‖S⁻¹ u‖²` in the form: (25.12) for `Δ₁`
(`abs_re_dotProduct_exp_conj_oneFormLaplacian_sub_le`) and (25.11) in block norms for `M - P`
(`Matrix.abs_re_dotProduct_exp_conj_mulVec_sub_le_blockSchurNorm`), with `𝒩_ν(S P S) ≤ p₀`
(25.7) and `𝒩_ν(S M S) ≤ m₀` (25.9, `blockSchurNorm_scale_lineMass_scale_le`).

* `re_dotProduct_exp_conj_flatOneForm_ge`: the reduction of rs17 (25.14) at one geometry to the
  lower bound `γ ‖S⁻¹ u‖² ≤ ⟨u, T u⟩` (19.4) and the bound (25.7), for every `t` below the four
  bounds of (25.13).
* `exists_re_dotProduct_exp_conj_flatOneForm_ge`: **rs17 (25.14)**, uniformly in the volume, the
  depth and the domains, `Re ⟨u, e^φ T e^{-φ} u⟩ ≥ ½ ⟨u, T u⟩ ≥ (γ/2) ‖S⁻¹ u‖²`, the hypotheses
  discharged by `sum_mul_norm_sq_le_re_half_gaugeFixed_one` with
  `exists_sum_mul_norm_sq_le_gaugeFixed_one` ((19.4), `γ = (2 (K + 1))⁻¹`) and
  `exists_blockSchurNorm_landauProjection_le` ((25.7) at `U = 1`, coupling `1`).
* `exists_re_dotProduct_exp_conj_multiscaleOneFormOperator_ge`: **rs17 (25.14)** for the operator
  `multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a` of the `1`-forms on `BondOn univ κ`.

**Source strength.** The hypotheses are those of rs17 (25.2) with `ϱ > 4 d L + 4` weakened to
`4 d L ≤ ϱ` and `ν ≤ 1/4` dropped; `3 L^k < n` is the hypothesis of the carrier's (19.4). The
conclusion holds for every `t ≤ t₀ = min(1, ν/2, γ / (8 c_ν (1 + v₀)), √(γ / (8 c_d)))`, `t₀` as
printed. `R` is the Landau projection at coupling `1`; it equals the one at coupling `a`
(`multiscaleLandauProjection_eq_of_ker`);
`exists_re_dotProduct_exp_conj_multiscaleOneFormOperator_ge` states (25.14) for the compressed
matrix `multiscaleOneFormOperator univ … a` on `BondOn univ κ` itself, at every averaging of the
cells with the kernel of the axial cell sums.

## References

* rs17 `solution-r7.md`, §25.4, (25.10)–(25.14).
-/

@[expose] public section

open Finset Matrix RCLike
open scoped NNReal Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

section Conjugation

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The flat curl. -/
local notation "𝒞" => covariantCurlMatrix (Pi.single · 1)
  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))

/-- The flat differences. -/
local notation "𝒟" => torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))

/-- The flat differences read on the gauge functions of the torus. -/
local notation "𝒳" => Matrix.submatrix (torusDiffMatrix
  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) id
    (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} →
      (ι → ZMod n) × κ)

omit [DecidableEq κ] in
/-- On the torus the differences read on the gauge functions of `univ` are all the differences:
`𝒳 𝒳ᴴ = D Dᴴ`. -/
theorem submatrix_val_univ_mul_conjTranspose {m : Type*}
    (A : Matrix m ((ι → ZMod n) × κ) ℂ) :
    A.submatrix id (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈
        (univ : Finset (ι → ZMod n))} → (ι → ZMod n) × κ) *
      (A.submatrix id (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈
        (univ : Finset (ι → ZMod n))} → (ι → ZMod n) × κ))ᴴ = A * Aᴴ := by
  ext i j
  simp only [Matrix.mul_apply, submatrix_apply, id_eq, conjTranspose_apply]
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1) _ _
    fun _ ↦ rfl

/-- **The form error of the exponential conjugation of the flat `1`-form operator** (the
computation behind rs17 (25.14)): under the hypotheses of `re_dotProduct_exp_conj_flatOneForm_ge`
without the lower bound (19.4), `T = ½ Cᴴ C + D R Dᴴ + Qᴴ W Q` at `U = 1` and a `t`-Lipschitz
weight `φ` in the layer distance read at the base site,
`|Re ⟨u, e^φ T e^{-φ} u⟩ - Re ⟨u, T u⟩| ≤ (c_d t² + c_ν v₀ t) ‖S⁻¹ u‖² ≤ (γ/4) ‖S⁻¹ u‖²`, by (25.12)
for `Δ₁` (`abs_re_dotProduct_exp_conj_oneFormLaplacian_sub_le`) and (25.11) for `M - P` with (25.9)
(`blockSchurNorm_scale_lineMass_scale_le`). -/
theorem abs_re_dotProduct_exp_conj_flatOneForm_sub_le [Nonempty ι] (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {a : ℝ} (ha : 0 ≤ a) (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ) {γ : ℝ}
    (hγ : 0 < γ) {ν p₀ : ℝ} (hν : 0 < ν)
    (hP : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * 𝒳 * (1 - R) *
        𝒳ᴴ * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      p₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (htν : t ≤ ν / 2)
    (ht2 : t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
      (1 + (p₀ + a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))))
    (ht3 : t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))))
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    (u : ((ι → ZMod n) × ι) × κ → ℂ) :
    |re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (φ b.1.1) : ℂ)) *
        (((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) -
      re (star u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ u))| ≤
      γ / 4 * ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set d : ℝ := (Fintype.card ι : ℝ)
  set N := ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 with hNdef
  have hN : 0 ≤ N := sum_nonneg fun b _ ↦ by positivity
  set E := diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (φ b.1.1) : ℂ))
  set E' := diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))
  set Sd := diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))
  set W := diagonal (fun b : LevelBond univ L k Ω × κ ↦
    ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ))
  set Q := levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
  set Δ₁ := ((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒟 * 𝒟ᴴ
  set B := Qᴴ * W * Q - 𝒳 * (1 - R) * 𝒳ᴴ
  set T := ((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ + Qᴴ * W * Q
  have hdec : T = Δ₁ + B := by
    simp only [T, Δ₁, B]
    have h1 : 𝒳 * R * 𝒳ᴴ = 𝒳 * 𝒳ᴴ - 𝒳 * (1 - R) * 𝒳ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      abel
    rw [h1, submatrix_val_univ_mul_conjTranspose]
    abel
  -- the form error splits
  have hsplit : re (star u ⬝ᵥ ((E * T * E') *ᵥ u)) - re (star u ⬝ᵥ (T *ᵥ u)) =
      (re (star u ⬝ᵥ ((E * Δ₁ * E') *ᵥ u)) - re (star u ⬝ᵥ (Δ₁ *ᵥ u))) +
        (re (star u ⬝ᵥ ((E * B * E') *ᵥ u)) - re (star u ⬝ᵥ (B *ᵥ u))) := by
    rw [hdec, Matrix.mul_add, Matrix.add_mul, add_mulVec, add_mulVec, dotProduct_add,
      dotProduct_add, map_add, map_add]
    ring
  -- (25.12) for `Δ₁`
  have hΔ : |re (star u ⬝ᵥ ((E * Δ₁ * E') *ᵥ u)) - re (star u ⬝ᵥ (Δ₁ *ᵥ u))| ≤
      2 * d * Real.exp 1 * t ^ 2 * N :=
    abs_re_dotProduct_exp_conj_oneFormLaplacian_sub_le hgeom ht ht1 hφ u
  -- (25.11) for `M - P` with (25.9) and (25.7)
  set m₀ := a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
    Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2
  have hM := blockSchurNorm_scale_lineMass_scale_le o hgeom hϱ hsep
    (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) ha hν.le (S := univ)
  have hSB : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1) (Sd * B * Sd) : ℝ) ≤
      p₀ + m₀ := by
    have he : Sd * B * Sd = Sd * (Qᴴ * W * Q) * Sd - Sd * 𝒳 * (1 - R) * 𝒳ᴴ * Sd := by
      simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [he]
    refine (NNReal.coe_le_coe.2 (l2_blockSchurNorm_sub_le _ _ _ _)).trans ?_
    push_cast
    linarith
  have hcorner : ∀ b : ((ι → ZMod n) × ι) × κ,
      |φ b.1.1 - φ (layerCorner L k Ω b.1.1)| ≤ t * d := by
    intro b
    refine (hφ _ _).trans (mul_le_mul_of_nonneg_left ?_ ht)
    rw [layerDist_comm (Nat.cast_nonneg L)]
    exact layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block b.1.1
  have hB := abs_re_dotProduct_exp_conj_mulVec_sub_le_blockSchurNorm
    (p := fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
    (fun y y' ↦ layerDist_nonneg (Nat.cast_nonneg L) y y') ht htν hν (Nat.cast_nonneg _) hφ
    hcorner B (σ := fun b ↦ layerScale L k Ω b.1.1) (fun b ↦ layerScale_pos hL _) u
  set cν := Real.exp (2 * d * ν) * (2 * d + 2 / ν)
  have hcν : 0 < cν := mul_pos (Real.exp_pos _) (by positivity)
  have hm₀ : 0 ≤ m₀ := by positivity
  have hp₀ : 0 ≤ p₀ := (NNReal.coe_nonneg _).trans hP
  have hB' : |re (star u ⬝ᵥ ((E * B * E') *ᵥ u)) - re (star u ⬝ᵥ (B *ᵥ u))| ≤
      t * cν * (p₀ + m₀) * N :=
    hB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSB
      (mul_nonneg ht hcν.le)) hN)
  -- the choice (25.13) of `t`
  have hd0 : (0 : ℝ) < d := by simp only [d]; exact_mod_cast Fintype.card_pos
  have hX : 0 < γ / (8 * (2 * d * Real.exp 1)) := by positivity
  have h3 : 2 * d * Real.exp 1 * t ^ 2 ≤ γ / 8 := by
    have h := pow_le_pow_left₀ ht ht3 2
    rw [Real.sq_sqrt hX.le] at h
    have hd : 0 < 2 * d * Real.exp 1 := by positivity
    calc 2 * d * Real.exp 1 * t ^ 2 ≤ 2 * d * Real.exp 1 * (γ / (8 * (2 * d * Real.exp 1))) :=
          mul_le_mul_of_nonneg_left h hd.le
      _ = γ / 8 := by
          have := hd0.ne'
          field_simp
  have h2 : t * cν * (p₀ + m₀) ≤ γ / 8 := by
    have hden : 0 < 8 * cν * (1 + (p₀ + m₀)) := by positivity
    have h := (le_div_iff₀ hden).1 ht2
    nlinarith
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have e1 : 2 * d * Real.exp 1 * t ^ 2 * N ≤ γ / 8 * N := mul_le_mul_of_nonneg_right h3 hN
  have e2 : t * cν * (p₀ + m₀) * N ≤ γ / 8 * N := mul_le_mul_of_nonneg_right h2 hN
  linarith

/-- **The exponential conjugation of the flat `1`-form operator is accretive at one multiscale
geometry** (reduction of rs17 (25.14) to the lower bound (19.4) and the block bound (25.7) of the
projection term, which are hypotheses `hT`, `hP` here; both are discharged by the carrier in
`exists_re_dotProduct_exp_conj_flatOneForm_ge`). Write `T = ½ Cᴴ C + D R Dᴴ + Qᴴ W Q`
at `U = 1` (the matrix of `multiscaleOneFormOperator` before compression, `R` the Landau
projection of the axial cell sums) as `T = Δ₁ - P + M`, `Δ₁ = ½ Cᴴ C + D Dᴴ` (rs17 (25.10)),
`P = D (1 - R) Dᴴ`, `M = Qᴴ W Q`. If `γ ‖S⁻¹ u‖² ≤ ⟨u, T u⟩`, `𝒩_ν(S P S) ≤ p₀`, `ν > 0`, the
separation is `4 d L ≤ ϱ`, and `0 ≤ t ≤ min(1, ν/2, γ / (8 c_ν (1 + v₀)), √(γ / (8 c_d)))`
(rs17 (25.13); `c_ν = e^{2 d ν} (2 d + 2/ν)`, `c_d = 2 d e`, `v₀ = p₀ + m₀`, `m₀ = a y₀²` of
(25.9)),
then for every `t`-Lipschitz weight `φ` in the layer distance, read at the base site,
`Re ⟨u, e^φ T e^{-φ} u⟩ ≥ ½ ⟨u, T u⟩ ≥ (γ/2) ‖S⁻¹ u‖²`: the form error is at most
`(c_d t² + c_ν v₀ t) ‖S⁻¹ u‖² ≤ (γ/4) ‖S⁻¹ u‖²` by (25.12) for `Δ₁`
(`abs_re_dotProduct_exp_conj_oneFormLaplacian_sub_le`) and (25.11) for `M - P`
(`Matrix.abs_re_dotProduct_exp_conj_mulVec_sub_le_blockSchurNorm`) with (25.9)
(`blockSchurNorm_scale_lineMass_scale_le`). -/
theorem re_dotProduct_exp_conj_flatOneForm_ge [Nonempty ι] (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {a : ℝ} (ha : 0 ≤ a) (R : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ) {γ : ℝ}
    (hT : ∀ w : ((ι → ZMod n) × ι) × κ → ℂ,
      γ * ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        re (star w ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ w)))
    (hγ : 0 < γ) {ν p₀ : ℝ} (hν : 0 < ν)
    (hP : (blockSchurNorm (expWeight ν (layerDist 𝕋 (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * 𝒳 * (1 - R) *
        𝒳ᴴ * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      p₀)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (htν : t ≤ ν / 2)
    (ht2 : t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
      (1 + (p₀ + a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))))
    (ht3 : t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))))
    {φ : (ι → ZMod n) → ℝ} (hφ : ∀ x y, |φ x - φ y| ≤ t * layerDist 𝕋 (L : ℝ) k Ω x y)
    (u : ((ι → ZMod n) × ι) × κ → ℂ) :
    1 / 2 * re (star u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ u)) ≤
      re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (φ b.1.1) : ℂ)) *
        (((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) ∧
    γ / 2 * ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
      1 / 2 * re (star u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (𝒞ᴴ * 𝒞) + 𝒳 * R * 𝒳ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ u)) := by
  have habs := abs_re_dotProduct_exp_conj_flatOneForm_sub_le o hgeom hϱ hsep ha R hγ hν hP ht
    ht1 htν ht2 ht3 hφ u
  have hN : 0 ≤ ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 := sum_nonneg fun b _ ↦ by positivity
  have hlow := hT u
  have hab := abs_le.1 habs
  have hγN := mul_nonneg hγ.le hN
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

variable [LinearOrder ι]

variable (ι κ) in
/-- **rs17 (25.14): the exponential conjugation of the flat `1`-form operator is accretive**,
uniformly in the volume, the depth and the domains. For `L ≥ 1` and `a > 0` there are `γ > 0` (the
lower bound (19.4), `γ = (2 (K + 1))⁻¹`) and the constants `c_g, c_K, λ, λ_K, ϱ₀` of (25.1), chosen
before `n, k, Ω`, such that for every `ν > 0` and `ϱ` with `4 ν ≤ λ, λ_K`, `ϱ ≥ ϱ₀`,
`θ = log L / (ϱ - 1) ≤ ν`, the counting condition `2 d log L ≤ (ν/2)(ϱ - 1)` and `4 d L ≤ ϱ`
(rs17 (25.2)), every multiscale geometry with `3 L^k < n` separated by `ϱ`, and every
`0 ≤ t ≤ min(1, ν/2, γ / (8 c_ν (1 + v₀)), √(γ / (8 c_d)))` (rs17 (25.13);
`c_ν = e^{2 d ν} (2 d + 2/ν)`, `c_d = 2 d e`, `v₀ = p₀ + m₀`, `p₀ = (c_g L κ_ν)² c_K κ_ν` of (25.7),
`m₀ = a y₀²` of (25.9), `κ_ν = layerSumConst d L ν`), for every `t`-Lipschitz weight `φ` in the
layer distance read at the base site,
`Re ⟨u, e^φ T e^{-φ} u⟩ ≥ ½ ⟨u, T u⟩ ≥ (γ/2) ‖S⁻¹ u‖²`. Here
`T = ½ Cᴴ C + D R Dᴴ + Qᴴ W Q` at `U = 1`, `R` the Landau projection of the axial cell sums at
coupling `1` (equal to that at coupling `a`, `multiscaleLandauProjection_eq_of_ker`), is the
matrix of `multiscaleOneFormOperator univ L k Ω 1 (layerCellSumMatrix o L k Ω 1)
(levelLineSumMatrix univ o L k Ω 1) a` before its compression to `BondOn univ κ`. -/
theorem exists_re_dotProduct_exp_conj_flatOneForm_ge [Nonempty ι] [Nonempty κ] {L : ℕ}
    (hL : 1 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
    ∀ φ : (ι → ZMod n) → ℝ, (∀ x y, |φ x - φ y| ≤ t * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x y) →
    ∀ u : ((ι → ZMod n) × ι) × κ → ℂ,
      1 / 2 * re (star u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
            covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) +
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
            multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *
            ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ u)) ≤
        re (star u ⬝ᵥ ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (φ b.1.1) : ℂ)) *
          (((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
            covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) +
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
            multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *
            ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (-φ b.1.1) : ℂ))) *ᵥ u)) ∧
      γ / 2 * ∑ b, ‖u b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 ≤
        1 / 2 * re (star u ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
            covariantCurlMatrix (Pi.single · 1)
              (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) +
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
              (ι → ZMod n) × κ) *
            multiscaleLandauProjection univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 *
            ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                (ι → ZMod n) × κ))ᴴ +
          (levelLineSumMatrix univ o L k Ω 1)ᴴ * diagonal (fun b : LevelBond univ L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L b.1.1.1.1 a : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1) *ᵥ u)) := by
  obtain ⟨K, ϱ₁, hK, Hcoer⟩ := exists_sum_mul_norm_sq_le_gaugeFixed_one ι κ hL ha
  have hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * (0 : ℝ) ^ 2 <
      min (2 / (Fintype.card ι : ℝ)) 1 := by
    have : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    rw [zero_pow two_ne_zero, mul_zero]
    exact lt_min (by positivity) one_pos
  obtain ⟨c_g, c₀, c_K, lam, lamK, ϱ₂, hcg, -, hcK, hlam, hlamK, -, HP⟩ :=
    exists_blockSchurNorm_landauProjection_le ι κ hL one_pos le_rfl hsmall
  refine ⟨(2 * (K + 1))⁻¹, c_g, c_K, lam, lamK, max ϱ₁ ϱ₂, by positivity, hcg, hcK, hlam, hlamK,
    fun ν ϱ hν hνl hνK hϱ hθ hcount hϱL n _ k Ω o hgeom ho ho' h3 hsep t ht ht1 htν ht2 ht3 φ hφ u ↦
      ?_⟩
  have hP := (HP ν ϱ hν hνl hνK ((le_max_right _ _).trans hϱ) hθ hcount n k Ω 1 o hgeom ho ho'
    (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]) hsep univ
    (fun _ _ ↦ mem_univ _)).1
  refine re_dotProduct_exp_conj_flatOneForm_ge o hgeom hϱL hsep ha.le _ (fun w ↦ ?_)
    (by positivity) hν hP ht ht1 htν ht2 ht3 hφ u
  have h := (sum_mul_norm_sq_le_re_half_gaugeFixed_one hgeom ho ho' ha.le hK
    (Hcoer n k Ω o hgeom ho ho' ϱ ((le_max_left _ _).trans hϱ) hsep) w).1
  refine le_of_eq_of_le ?_ h
  rw [mul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  have h0 : layerScale L k Ω b.1.1 ≠ 0 := (layerScale_pos hgeom.one_le _).ne'
  have h1 : K + 1 ≠ 0 := by positivity
  field_simp

variable (ι κ) in
/-- **rs17 (25.14) for the operator of the `1`-forms**: the constants of
`exists_re_dotProduct_exp_conj_flatOneForm_ge` serve, at every averaging `Q'` of the cells at the
coupling `a` with `Q' G'² Q'*` invertible and the kernel of the axial cell sums (the hypotheses of
`exists_inv_multiscaleOneFormOperator_bounds_one`), for the matrix
`T = multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a` on `BondOn univ κ` itself: for every `t` below
the four bounds of (25.13) and every `t`-Lipschitz weight `φ` in the layer distance read at the
base site, `Re ⟨v, e^φ T e^{-φ} v⟩ ≥ ½ ⟨v, T v⟩ ≥ (γ/2) ‖S⁻¹ v‖²`. The Landau projection of `Q'`
at the coupling `a` is that of the axial cell sums at coupling `1`
(`multiscaleLandauProjection_eq_of_ker`), and every bond meets `univ`, so `T` is the matrix of
`exists_re_dotProduct_exp_conj_flatOneForm_ge` relabelled along `Subtype.val`. -/
theorem exists_re_dotProduct_exp_conj_multiscaleOneFormOperator_ge [Nonempty ι] [Nonempty κ]
    {L : ℕ} (hL : 1 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
    ∀ ν ϱ : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
    ∀ φ : (ι → ZMod n) → ℝ, (∀ x y, |φ x - φ y| ≤ t * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x y) →
    ∀ v : BondOn univ κ → ℂ,
      1 / 2 * re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a *ᵥ v)) ≤
        re (star v ⬝ᵥ ((diagonal (fun i : BondOn univ κ ↦ (Real.exp (φ i.1.1.1) : ℂ)) *
          multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a *
          diagonal (fun i : BondOn univ κ ↦ (Real.exp (-φ i.1.1.1) : ℂ))) *ᵥ v)) ∧
      γ / 2 * ∑ i, ‖v i‖ ^ 2 / layerScale L k Ω i.1.1.1 ^ 2 ≤
        1 / 2 * re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a *ᵥ v)) := by
  obtain ⟨γ, c_g, c_K, lam, lamK, ϱ₀, hγ, hcg, hcK, hlam, hlamK, H⟩ :=
    exists_re_dotProduct_exp_conj_flatOneForm_ge ι κ hL ha
  refine ⟨γ, c_g, c_K, lam, lamK, ϱ₀, hγ, hcg, hcK, hlam, hlamK, fun ν ϱ hν hνl hνK hϱ hθ hcount
    hϱL n _ k Ω o hgeom ho ho' h3 hsep Q' γ' hγ' hQ hKQ hker t ht ht1 htν ht2 ht3 φ hφ v ↦ ?_⟩
  have hγ₀ : 0 < cellBound (Fintype.card ι) (1 / 2) 1 0 := cellBound_one_pos (ι := ι) one_pos
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hB₀ := isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ
  have hR := multiscaleLandauProjection_eq_of_ker hgeom hQ.supp hQ₀.supp univ
    (fun x _ ↦ mem_univ _) (isUnit_multiscaleOperatorOn hgeom ha.le hγ' hQ univ) hKQ hB₀
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hB₀) hker
  set w : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ v ⟨b, Or.inl (mem_univ _)⟩ with hw
  have hext : Function.extend (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) v 0 =
      w := extend_val_bondOn_univ w
  have hbij : Function.Bijective (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) :=
    ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, Or.inl (mem_univ _)⟩, rfl⟩⟩
  have hdiag : ∀ g : (ι → ZMod n) → ℝ,
      diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ (Real.exp (g i.1.1.1) : ℂ)) =
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (g b.1.1) : ℂ))).submatrix
          Subtype.val Subtype.val :=
    fun g ↦ by
      ext i j
      rw [submatrix_apply]
      by_cases h : i = j
      · subst h; simp
      · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ (Subtype.val_injective.ne h)]
  obtain ⟨h1, h2⟩ := H ν ϱ hν hνl hνK hϱ hθ hcount hϱL n k Ω o hgeom ho ho' h3 hsep t ht ht1
    htν ht2 ht3 φ hφ w
  have hN : ∑ i : BondOn (univ : Finset (ι → ZMod n)) κ, ‖v i‖ ^ 2 /
      layerScale L k Ω i.1.1.1 ^ 2 = ∑ b, ‖w b‖ ^ 2 / layerScale L k Ω b.1.1 ^ 2 :=
    Fintype.sum_bijective _ hbij _ _ fun _ ↦ rfl
  have e1 := hdiag φ
  have e2 := hdiag fun x ↦ -φ x
  rw [e1, e2, multiscaleOneFormOperator, hR, ← submatrix_mul _ _ _ _ _ hbij,
    ← submatrix_mul _ _ _ _ _ hbij, star_dotProduct_submatrix_mulVec Subtype.val_injective,
    star_dotProduct_submatrix_mulVec Subtype.val_injective, hext, hN]
  exact ⟨h1, h2⟩

end Conjugation

end LatticeGauge.Multiscale
