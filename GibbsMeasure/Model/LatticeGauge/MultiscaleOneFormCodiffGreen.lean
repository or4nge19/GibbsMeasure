/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormSourceEnergy
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauBound
public import GibbsMeasure.Model.LatticeGauge.TorusCutoffHeat

/-!
# Codifferential sources for the flat one-form Green operator

Cell energies give the uniform nonlocal residual and its cutoff supremum without
differentiating the source. The tensor adjoint difference is identified with the native
cubical codifferential, giving the exact scalar component equation. The pointwise value
endpoint is derived in `MultiscaleOneFormCodiffValue`, and uniform gradient columns in
`MultiscaleGradientAbsolute`. All operators and cells use the periodic flat geometry.
-/

@[expose] public section

open Finset Matrix Filter
open scoped Topology

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [Nonempty ι] in
/-- A scaled row bound and decaying cell energies give a pointwise residual bound.
The scale ratio consumes half the row rate; the remaining convolution retains a quarter.
This analytic lemma has no source regularity premise. -/
theorem norm_euclideanField_mulVec_le_of_cell_energy
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {V : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {v A μ t : ℝ} (hv : 0 ≤ v) (hA : 0 ≤ A) (hμ : 0 < μ) (hμt : μ ≤ t)
    (hθ : (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1)) ≤ μ / 2)
    (hcount : 2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1))
    (hV : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (layerScale L k Ω b.1.1 : ℂ)) * V *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w) (x, ν)‖ ≤
        v * (Real.sqrt (layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            Real.sqrt (∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
              layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2))
    (u : ((ι → ZMod n) × ι) × κ → ℂ) (c : ι → ZMod n)
    (hu : ∀ z, layerCorner L k Ω z = z →
      Real.sqrt (∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
        layerCorner L k Ω b.1.1 = z), ‖u b‖ ^ 2) ≤
          A * layerScale L k Ω z * Real.sqrt (layerScale L k Ω z ^ Fintype.card ι) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z c)))
    (x : ι → ZMod n) (ν : ι) :
    layerScale L k Ω x * ‖euclideanField (V *ᵥ u) (x, ν)‖ ≤
      v * A * Real.sqrt ((L : ℝ) ^ Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (μ / 4) *
          Real.exp (-(μ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  classical
  let D := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
  let y := layerCorner L k Ω x
  let T := univ.filter fun z : ι → ZMod n ↦ layerCorner L k Ω z = z
  let θ := Real.log L / (ϱ - 1)
  have hℓ : ∀ z, 0 < layerScale L k Ω z := layerScale_pos hgeom.one_le
  have hD : ∀ z w, 0 ≤ D z w := layerDist_nonneg (Nat.cast_nonneg L)
  set w : ((ι → ZMod n) × ι) × κ → ℂ :=
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
      (layerScale L k Ω b.1.1 : ℂ)⁻¹) *ᵥ u with hwdef
  let N := fun z ↦ Real.sqrt (∑ b ∈ univ.filter
    (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2)
  have hw : diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
      (layerScale L k Ω b.1.1 : ℂ)) *ᵥ w = u := by
    rw [hwdef, mulVec_mulVec, diagonal_mul_diagonal]
    convert one_mulVec u
    rw [← diagonal_one]
    congr 1
    funext b
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hℓ b.1.1).ne')
  have hrow := hV w x ν
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hw,
    euclideanField_diagonal_mulVec (fun p : (ι → ZMod n) × ι ↦ layerScale L k Ω p.1),
    norm_smul, Complex.norm_real, Real.norm_of_nonneg (hℓ x).le] at hrow
  have hN (z : ι → ZMod n) (hz : z ∈ T) :
      N z ≤ A * Real.sqrt (layerScale L k Ω z ^ Fintype.card ι) *
        Real.exp (-(t * D z c)) := by
    have heq : N z = (layerScale L k Ω z)⁻¹ * Real.sqrt
        (∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
          layerCorner L k Ω b.1.1 = z), ‖u b‖ ^ 2) := by
      dsimp only [N]
      rw [← Real.sqrt_sq (inv_nonneg.2 (hℓ z).le), ← Real.sqrt_mul (sq_nonneg _), mul_sum]
      congr 1
      refine sum_congr rfl fun b hb ↦ ?_
      rw [hwdef, mulVec_diagonal, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hℓ _).le, mul_pow,
        ← layerScale_layerCorner hgeom b.1.1, (mem_filter.1 hb).2]
    rw [heq]
    refine (mul_le_mul_of_nonneg_left (hu z (mem_filter.1 hz).2)
      (inv_nonneg.2 (hℓ z).le)).trans (le_of_eq ?_)
    dsimp only [D]
    field_simp [(hℓ z).ne']
  have hN0 (z : ι → ZMod n) (hz : z ∉ T) : N z = 0 := by
    have hnone : ∀ b : ((ι → ZMod n) × ι) × κ, layerCorner L k Ω b.1.1 ≠ z :=
      fun b hb ↦ hz (mem_filter.2 ⟨mem_univ _, hb ▸
        layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block _⟩)
    simp only [N, filter_false_of_mem fun b _ ↦ hnone b, sum_empty, Real.sqrt_zero]
  have hratio (z : ι → ZMod n) :
      Real.sqrt (layerScale L k Ω z ^ Fintype.card ι) ≤
        Real.sqrt ((L : ℝ) ^ Fintype.card ι) *
          Real.exp ((Fintype.card ι : ℝ) / 2 * θ * D y z) *
            Real.sqrt (layerScale L k Ω x ^ Fintype.card ι) := by
    have hs := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep y z
    rw [layerScale_layerCorner hgeom x] at hs
    have hs' : layerScale L k Ω z ≤
        ((L : ℝ) * Real.exp (θ * D y z)) * layerScale L k Ω x := by
      exact hs.trans_eq (by dsimp only [θ, D, y]; ring)
    refine (Real.sqrt_le_sqrt (pow_le_pow_left₀ (hℓ z).le hs' _)).trans_eq ?_
    rw [mul_pow, Real.sqrt_mul (by positivity),
      sqrt_mul_exp_pow (Nat.cast_nonneg L)]
    simp only [mul_assoc]
  have hterm (z : ι → ZMod n) (hz : z ∈ T) :
      Real.exp (-(μ * D y z)) * N z ≤
        (A * Real.sqrt ((L : ℝ) ^ Fintype.card ι) *
          Real.sqrt (layerScale L k Ω x ^ Fintype.card ι)) *
            (Real.exp (-(μ / 2 * D y z)) * Real.exp (-(t * D z c))) := by
    have he : Real.exp (-(μ * D y z)) *
        Real.exp ((Fintype.card ι : ℝ) / 2 * θ * D y z) ≤
          Real.exp (-(μ / 2 * D y z)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith only [mul_le_mul_of_nonneg_right hθ (hD y z)]
    calc
      _ ≤ Real.exp (-(μ * D y z)) *
          (A * Real.sqrt (layerScale L k Ω z ^ Fintype.card ι) *
            Real.exp (-(t * D z c))) :=
        mul_le_mul_of_nonneg_left (hN z hz) (Real.exp_pos _).le
      _ ≤ Real.exp (-(μ * D y z)) *
          (A * (Real.sqrt ((L : ℝ) ^ Fintype.card ι) *
            Real.exp ((Fintype.card ι : ℝ) / 2 * θ * D y z) *
              Real.sqrt (layerScale L k Ω x ^ Fintype.card ι)) *
            Real.exp (-(t * D z c))) := by gcongr; exact hratio z
      _ = (A * Real.sqrt ((L : ℝ) ^ Fintype.card ι) *
          Real.sqrt (layerScale L k Ω x ^ Fintype.card ι)) *
            ((Real.exp (-(μ * D y z)) *
              Real.exp ((Fintype.card ι : ℝ) / 2 * θ * D y z)) *
                Real.exp (-(t * D z c))) := by ring
      _ ≤ _ := by gcongr
  have hsum : ∑ z, Real.exp (-(μ * D y z)) * N z ≤
      (A * Real.sqrt ((L : ℝ) ^ Fintype.card ι) *
        Real.sqrt (layerScale L k Ω x ^ Fintype.card ι)) *
          (layerSumConst (Fintype.card ι) L (μ / 4) *
            Real.exp (-(μ / 4 * D y c))) := by
    rw [← sum_filter_of_ne (p := fun z ↦ layerCorner L k Ω z = z)
      fun z _ hz ↦ by
        by_contra hn
        exact hz (by rw [hN0 z (by simpa [T] using hn), mul_zero])]
    refine (sum_le_sum fun z hz ↦ hterm z hz).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hc := sum_exp_neg_layerDist_corner_le hgeom hϱ hsep
      (show 0 < μ / 4 by positivity) le_rfl hcount y
    have hc' : ∑ z ∈ T, Real.exp (-(μ / 2 / 2 * D y z)) ≤
        layerSumConst (Fintype.card ι) L (μ / 4) := by
      simpa only [show μ / 2 / 2 = μ / 4 by ring, D, T] using hc
    have hh := sum_exp_neg_mul_exp_neg_le hD
      (fun p q r ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) p q r)
      T (K := layerSumConst (Fintype.card ι) L (μ / 4))
      (show 0 ≤ μ / 2 by positivity) le_rfl
      (show μ / 2 ≤ t by linarith only [hμ, hμt]) y c hc'
    simpa only [show μ / 2 / 2 = μ / 4 by ring] using hh
  refine hrow.trans ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_)
  have hsqrt : 0 < Real.sqrt (layerScale L k Ω x ^ Fintype.card ι) :=
    Real.sqrt_pos.2 (pow_pos (hℓ x) _)
  dsimp only [D, y]
  field_simp

attribute [local instance] instDecidableEqLevelBondRows

/-- The actual flat residual `(P-M) K⁻¹ D*J` gains one inverse observation scale.
Constants precede the volume, depth, domains, complete source cell and colour space.
Only source values are bounded; no source curl or full derivative is assumed. -/
theorem exists_norm_euclideanField_nonlocal_componentwise_inv_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C σ ϱ : ℝ, 0 < C ∧ 0 < σ ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type*) [Fintype κ] [DecidableEq κ],
      let Q := layerCellSumMatrix (κ := κ) o L k Ω 1
      let Ql := levelLineSumMatrix (κ := κ) univ o L k Ω 1
      let K := multiscaleOneFormOperator univ L k Ω 1 Q Ql a
      let X := (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
          (Subtype.val : {z : (ι → ZMod n) × κ // z.1 ∈ (univ : Finset (ι → ZMod n))} → _)
      let V := X * (1 - multiscaleLandauProjection univ L k Ω 1 Q a) * Xᴴ -
        Qlᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Ql
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c, layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
        (∀ r, J r ≠ 0 → layerCorner L k Ω r.2.1.1 = c) →
      ∀ M : ℝ, (∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) →
      ∀ (x : ι → ZMod n) (ν : ι),
      let u := K⁻¹ *ᵥ (Dᴴ *ᵥ J)
      layerScale L k Ω x *
        ‖euclideanField (V *ᵥ fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
          C * M * Real.exp (-(σ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  let : NeZero L := ⟨by omega⟩
  obtain ⟨C₀, t, ϱE, hC₀, ht, hϱE, HE⟩ :=
    exists_sqrt_sum_norm_sq_inv_multiscaleOneFormOperator_componentwise_cell_le
      (ι := ι) hL ha (R := (Fintype.card ι : ℝ)) (Nat.cast_nonneg _)
  obtain ⟨c_p, δ_p, c_g, c_K, lam, lamK, ϱ₀, hcp, hδp, hcg, hcK, hlam, hlamK,
    hϱ₀, H⟩ := exists_norm_euclideanField_scale_nonlocal_mulVec_le ι hL
  let ν := min lam lamK / 8
  let μ := min (ν / 8) (min (δ_p / 16) t)
  have hν : 0 < ν := by positivity
  have hμ : 0 < μ := by positivity
  have hνl : 4 * ν ≤ lam := by dsimp only [ν]; linarith [min_le_left lam lamK]
  have hνK : 4 * ν ≤ lamK := by dsimp only [ν]; linarith [min_le_right lam lamK]
  have hμν : 4 * μ ≤ ν := by
    have := min_le_left (ν / 8) (min (δ_p / 16) t)
    change μ ≤ ν / 8 at this
    linarith only [this, hν]
  have hμδ : 8 * μ ≤ δ_p := by
    have hh := (min_le_right (ν / 8) (min (δ_p / 16) t)).trans (min_le_left _ _)
    change μ ≤ δ_p / 16 at hh
    linarith only [hh, hδp]
  have hμt : μ ≤ t := (min_le_right _ _).trans (min_le_right _ _)
  have hshift : Tendsto (fun ϱ : ℝ ↦ ϱ - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    exact (eventually_ge_atTop (b + 1)).mono fun x hx ↦ by linarith only [hx]
  have hθ := tendsto_const_nhds.div_atTop hshift (a := Real.log L)
  have hθδ : Tendsto (fun ϱ : ℝ ↦
      ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hθ.const_mul ((Fintype.card ι : ℝ) / 2 + 2)
  have hθμ : Tendsto (fun ϱ : ℝ ↦
      (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hθ.const_mul ((Fintype.card ι : ℝ) / 2)
  have hcount := Tendsto.const_mul_atTop (show 0 < μ / 8 by positivity) hshift
  obtain ⟨ϱ, hϱ1, hϱE', hϱ₀', hϱL, hθν, hθδ', hθμ', hcount'⟩ :
      ∃ ϱ : ℝ, 1 < ϱ ∧ ϱE ≤ ϱ ∧ ϱ₀ ≤ ϱ ∧ 4 * Fintype.card ι * L ≤ ϱ ∧
        Real.log L / (ϱ - 1) ≤ ν ∧
        ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ_p / 2 ∧
        (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1)) ≤ μ / 2 ∧
        2 * Fintype.card ι * Real.log L ≤ μ / 8 * (ϱ - 1) := by
    have he : ∀ᶠ ϱ : ℝ in atTop, 1 < ϱ ∧ ϱE ≤ ϱ ∧ ϱ₀ ≤ ϱ ∧
        4 * Fintype.card ι * L ≤ ϱ ∧ Real.log L / (ϱ - 1) ≤ ν ∧
        ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ_p / 2 ∧
        (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1)) ≤ μ / 2 ∧
        2 * Fintype.card ι * Real.log L ≤ μ / 8 * (ϱ - 1) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop ϱE,
        eventually_ge_atTop ϱ₀, eventually_ge_atTop (4 * Fintype.card ι * L : ℝ),
        hθ.eventually (gt_mem_nhds hν), hθδ.eventually (gt_mem_nhds (half_pos hδp)),
        hθμ.eventually (gt_mem_nhds (half_pos hμ)),
        hcount.eventually_ge_atTop (2 * Fintype.card ι * Real.log L)]
        with ϱ h1 h2 h3 h4 h5 h6 h7 h8
      exact ⟨h1, h2, h3, h4, h5.le, h6.le, h7.le, h8⟩
    exact he.exists
  let v := c_p * Real.sqrt ((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
    layerSumConst (Fintype.card ι) L μ ^ 2 +
      8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 2
  have hv : 0 < v := by dsimp only [v]; positivity
  let C := v * (C₀ * Real.exp (2 * Fintype.card ι * t)) *
    Real.sqrt ((L : ℝ) ^ Fintype.card ι) * layerSumConst (Fintype.card ι) L (μ / 4)
  have hC : 0 < C := by
    have := layerSumConst_pos (Fintype.card ι) L (by omega) (show 0 < μ / 4 by positivity)
    dsimp only [C]
    positivity
  refine ⟨C, μ / 4, ϱ, hC, by positivity, hϱ1,
    fun n _ k Ω o hgeom ho ho' hsep κ _ _ ↦ ?_⟩
  intro Q Ql K X V D c hc J hJ M hJM x ν'
  classical
  let u := K⁻¹ *ᵥ (Dᴴ *ᵥ J)
  let ut : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hJM ν' (x, ν'))
  have hℓ : ∀ z, 0 < layerScale L k Ω z := layerScale_pos hgeom.one_le
  have hQ {b : ℝ} (hb : 0 < b) : IsCellAverage L k Ω
      (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q b
      (cellBound (Fintype.card ι) (1 / 2) b 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) hb.le
  have hBa := isUnit_multiscaleOperatorOn hgeom ha.le (cellBound_one_pos ha) (hQ ha) univ
  have hB1 := isUnit_multiscaleOperatorOn hgeom zero_le_one
    (cellBound_one_pos (ι := ι) one_pos) (hQ one_pos) univ
  have hR := multiscaleLandauProjection_eq_of_ker hgeom (hQ ha).supp (hQ one_pos).supp
    univ (fun _ _ ↦ mem_univ _) hBa (isUnit_cornerGreenSq_layerCellSumMatrix univ hBa)
    hB1 (isUnit_cornerGreenSq_layerCellSumMatrix univ hB1) (fun _ ↦ Iff.rfl)
  have hsepE : ∀ j, 1 ≤ j → j < k → ∀ z ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱE * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist z y : ℝ) :=
    fun j hj hk z hz y hy ↦
      (mul_le_mul_of_nonneg_right hϱE' (by positivity)).trans_lt (hsep j hj hk z hz y hy)
  have hcountH : 2 * Fintype.card ι * Real.log L ≤ μ / 2 * (ϱ - 1) :=
    hcount'.trans (mul_le_mul_of_nonneg_right (by linarith only [hμ]) (by linarith only [hϱ1]))
  let S : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
    diagonal (fun b ↦ (layerScale L k Ω b.1.1 : ℂ))
  let Ms : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
    of fun b b' ↦ if b.1.2 = b'.1.2 then
      (Qᴴ * diagonal (fun r : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω 1 r.1 : ℝ) : ℂ)) * Q)
        (b.1.1, b.2) (b'.1.1, b'.2) else 0
  have hrow : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (z : ι → ZMod n) (η : ι),
      ‖euclideanField ((S * V * S) *ᵥ w) (z, η)‖ ≤
        v * (Real.sqrt (layerScale L k Ω z ^ Fintype.card ι))⁻¹ *
          ∑ q, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) q)) *
            Real.sqrt (∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
              layerCorner L k Ω b.1.1 = q), ‖w b‖ ^ 2) := by
    intro w z η
    have H0 := H ν μ ϱ hν hνl hνK hμ hμν hμδ hϱ₀' hθν hθδ' hcountH hϱL
      n k Ω o hgeom ho ho' hsep κ a ha.le w z η
    have HM := norm_euclideanField_scale_cellMass_scale_mulVec_le o hgeom
      (a := 1) zero_le_one w z η
    let N := fun q ↦ Real.sqrt (∑ b ∈ univ.filter
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = q), ‖w b‖ ^ 2)
    let B := ∑ q, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) q)) * N q
    have hNB : N (layerCorner L k Ω z) ≤ B := by
      have hh := single_le_sum (s := (univ : Finset (ι → ZMod n)))
        (f := fun q ↦ Real.exp (-(μ * layerDist (SimpleGraph.addCayley
          (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
            (layerCorner L k Ω z) q)) * N q)
        (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
        (mem_univ (layerCorner L k Ω z))
      simpa only [layerDist_self (Nat.cast_nonneg L), mul_zero, neg_zero,
        Real.exp_zero, one_mul] using hh
    have HM' : ‖euclideanField ((S * Ms * S) *ᵥ w) (z, η)‖ ≤
        (Real.sqrt (layerScale L k Ω z ^ Fintype.card ι))⁻¹ * B := by
      rw [one_mul] at HM
      exact HM.trans (mul_le_mul_of_nonneg_left hNB (by positivity))
    have H0' : ‖euclideanField ((S * (V + Ms) * S) *ᵥ w) (z, η)‖ ≤
        (v - 1) * (Real.sqrt (layerScale L k Ω z ^ Fintype.card ι))⁻¹ * B := by
      dsimp only [V]
      rw [hR]
      exact H0.trans_eq (by dsimp only [v, B]; ring)
    have hsplit : S * V * S = S * (V + Ms) * S - S * Ms * S := by
      simp only [Matrix.mul_add, Matrix.add_mul]
      abel
    rw [hsplit, sub_mulVec, euclideanField_sub]
    exact (norm_sub_le _ _).trans ((add_le_add H0' HM').trans_eq (by ring))
  have henergy (z : ι → ZMod n) (hz : layerCorner L k Ω z = z) :
      Real.sqrt (∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
        layerCorner L k Ω b.1.1 = z), ‖ut b‖ ^ 2) ≤
        (C₀ * M * Real.exp (2 * Fintype.card ι * t)) * layerScale L k Ω z *
          Real.sqrt (layerScale L k Ω z ^ Fintype.card ι) *
            Real.exp (-(t * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω z c)) := by
    have H1 := (HE n k Ω o hgeom ho ho' hsepE κ c hc J hJ M hJM z).1
    have heq : ∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
        layerCorner L k Ω b.1.1 = z), ‖ut b‖ ^ 2 =
        ∑ i ∈ univ.filter (fun i : BondOn univ κ ↦ layerCorner L k Ω i.1.1.1 = z),
          ‖u i‖ ^ 2 := by
      rw [sum_filter, sum_filter]
      exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
        (Or.inl (mem_univ _) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))) _ _ fun _ ↦ rfl).symm
    rw [heq]
    have hsub : univ.filter (fun i : BondOn univ κ ↦ layerCorner L k Ω i.1.1.1 = z) ⊆
        univ.filter (fun i : BondOn univ κ ↦ i.1.1.1 ∈ univ.filter
          (fun q : ι → ZMod n ↦ torusDist z q ≤
            Fintype.card ι * layerScale L k Ω z)) := by
      intro i hi
      refine mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      exact torusDist_le_of_layerCorner_eq hgeom (hz.trans (mem_filter.1 hi).2.symm)
    have he := exp_neg_mul_infLayerDist_cellSites_le hgeom hc ht.le z
    rw [hz] at he
    calc
      _ ≤ Real.sqrt (∑ i ∈ univ.filter (fun i : BondOn univ κ ↦ i.1.1.1 ∈
          univ.filter (fun q : ι → ZMod n ↦ torusDist z q ≤
            Fintype.card ι * layerScale L k Ω z)), ‖u i‖ ^ 2) :=
        Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)
      _ ≤ _ := H1
      _ ≤ (C₀ * M * layerScale L k Ω z *
          Real.sqrt (layerScale L k Ω z ^ Fintype.card ι)) * _ :=
        mul_le_mul_of_nonneg_left he
          (mul_nonneg (mul_nonneg (mul_nonneg hC₀.le hM) (hℓ z).le) (Real.sqrt_nonneg _))
      _ = _ := by ring
  have hh := norm_euclideanField_mulVec_le_of_cell_energy hgeom hϱ1 hsep hv.le
    (show 0 ≤ C₀ * M * Real.exp (2 * Fintype.card ι * t) by positivity) hμ hμt hθμ'
    (by convert hcount' using 1; ring) hrow ut c henergy x ν'
  exact hh.trans_eq (by dsimp only [C]; ring)

omit [Nonempty ι] in
/-- Restricting the componentwise adjoint difference to a torus component is the native
cubical codifferential of that component of the tensor source. -/
theorem euclideanField_componentwise_conjTranspose_mulVec
    (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ) (x : ι → ZMod n) (ν : ι) :
    let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
      of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        r.2 (i.1.1.1, i.1.2) else 0
    euclideanField (fun b ↦ (Dᴴ *ᵥ J) ⟨b, Or.inl (mem_univ _)⟩) (x, ν) =
      CubicalCochain.codiff (Pi.single · 1) 0
        (fun c ↦ euclideanField (fun b ↦ J (ν, b)) (CubicalCell.linkEquiv.symm c))
        (CubicalCell.vertexEquiv x) := by
  intro D
  have heq : euclideanField (fun b ↦ (Dᴴ *ᵥ J) ⟨b, Or.inl (mem_univ _)⟩) (x, ν) =
      euclideanField ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *ᵥ
          fun b ↦ J (ν, b)) x := by
    ext j
    change (∑ r, star (D r ⟨((x, ν), j), Or.inl (mem_univ _)⟩) * J r) = _
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single ν]
    · simp only [D, of_apply, ite_true]
      rfl
    · intro η hη
      simp only [D, of_apply, ite_eq_right hη, star_zero, zero_mul, sum_const_zero]
  rw [heq, euclideanField_conjTranspose_covariantDiffMatrix_mulVec,
    CubicalCochain.codiff_zero_apply]
  simp only [Equiv.symm_apply_apply, Pi.one_apply, Submonoid.coe_one,
    _root_.star_one, one_apply_eq_self]

/-- Exact scalar component equation for `K⁻¹ D*J` at the flat periodic operator.
The residual is `P-M`, with no scalar cell mass added. -/
theorem laplacian_componentwise_inv_multiscaleOneFormOperator_codiff
    (o : List ι) {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {a : ℝ} (hK : IsUnit (multiscaleOneFormOperator univ L k Ω 1 Q
      (levelLineSumMatrix univ o L k Ω 1) a).det)
    (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ) (ν : ι) :
    let Ql := levelLineSumMatrix (κ := κ) univ o L k Ω 1
    let K := multiscaleOneFormOperator univ L k Ω 1 Q Ql a
    let X := (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
        (Subtype.val : {z : (ι → ZMod n) × κ // z.1 ∈ (univ : Finset (ι → ZMod n))} → _)
    let V := X * (1 - multiscaleLandauProjection univ L k Ω 1 Q a) * Xᴴ -
      Qlᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Ql
    let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
      of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        r.2 (i.1.1.1, i.1.2) else 0
    let u := K⁻¹ *ᵥ (Dᴴ *ᵥ J)
    let ut := fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩
    LatticeResolvent.latticeLaplacianCLM (EuclideanSpace ℂ κ) (Pi.single · 1) 1
      (fun z ↦ euclideanField ut (z, ν)) =
      (fun z ↦ CubicalCochain.codiff (Pi.single · 1) 0
        (fun c ↦ euclideanField (fun b ↦ J (ν, b)) (CubicalCell.linkEquiv.symm c))
          (CubicalCell.vertexEquiv z)) +
      fun z ↦ euclideanField (V *ᵥ ut) (z, ν) := by
  intro Ql K X V D u ut
  funext x
  have hh := congrArg (fun w ↦ euclideanField w (x, ν))
    (laplacian_mulVec_inv_multiscaleOneFormOperator_eq o hK (Dᴴ *ᵥ J))
  rw [euclideanField_half_curl_add_diff_one_mulVec, euclideanField_add,
    euclideanField_componentwise_conjTranspose_mulVec] at hh
  exact hh

omit [Fintype κ] [DecidableEq κ] [Nonempty ι] in
/-- A residual with one inverse local scale retains that scale under the torus cutoff.
The source distance is converted to the distance from its complete cell; local layer
separation controls both the weight and the ratio of observation scales. -/
theorem norm_torusCutoff_smul_le_of_layerScale_mul_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hϱ : 2 * (4 * Fintype.card ι + 2) * L ≤ ϱ)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {C s : ℝ} (hs : 0 ≤ s)
    (f : (ι → ZMod n) → E)
    (hf : ∀ z, layerScale L k Ω z * ‖f z‖ ≤
      C * Real.exp (-(s * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) :
    ‖torusCutoff (L ^ layer k Ω x) (3 * L ^ layer k Ω x) x • f‖ ≤
      C * L * Real.exp (s * ((4 * Fintype.card ι + 2) * L + Fintype.card ι)) *
        Real.exp (-(s * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) x)) / layerScale L k Ω x := by
  let R : ℝ := 4 * Fintype.card ι + 2
  let m := L ^ layer k Ω x
  let χ := torusCutoff m (3 * m) x
  let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
  let D := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hℓ : ∀ z, 0 < layerScale L k Ω z := layerScale_pos hgeom.one_le
  have hm : 0 < m := pow_pos (lt_of_lt_of_le Nat.zero_lt_one hgeom.one_le) _
  have hmcast : (m : ℝ) = layerScale L k Ω x := by simp only [m, layerScale, Nat.cast_pow]
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((mul_nonneg (hℓ x).le (norm_nonneg _)).trans (hf x)) (Real.exp_pos _)
  have hℓx := hℓ x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro z
  by_cases hz : χ z = 0
  · change ‖χ z • f z‖ ≤ _
    rw [hz, zero_smul, norm_zero]
    positivity
  have hdist : torusDist x z ≤ R * layerScale L k Ω x := by
    have hh := torusDist_le_of_torusCutoff_ne_zero hz
    have hh' : ((3 * m + (m - 1) : ℕ) : ℝ) ≤ 4 * m := by
      exact_mod_cast (show 3 * m + (m - 1) ≤ 4 * m by omega)
    refine hh.trans ((mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg _)).trans ?_)
    rw [hmcast]
    dsimp only [R]
    nlinarith only [(hℓ x).le]
  have hloc := local_layers_radius hgeom.one_le hgeom.nested hsep
    (show 0 ≤ R by dsimp only [R]; positivity) hϱ hdist
  have hscale : layerScale L k Ω x ≤ L * layerScale L k Ω z := by
    refine (pow_le_mul_pow_sub_one hL (layer k Ω x)).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hloc.1) (Nat.cast_nonneg L)
  have hcorner := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block z
  have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected (Nat.cast_nonneg L)
    z (layerCorner L k Ω z) c
  rw [layerDist_comm (Nat.cast_nonneg L) z (layerCorner L k Ω z)] at htri
  have hρ : ρ x ≤ Fintype.card ι + D (layerCorner L k Ω z) c + R * L := by
    have hi := infLayerDist_cellSites_le hc z
    have hρdiff := le_abs_self (ρ x - ρ z)
    have hρlip := abs_infLayerDist_sub_infLayerDist_le
      (L := L) (k := k) (Ω := Ω) (cellSites_nonempty hc) x z
    dsimp only [ρ, D] at *
    linarith only [hi, hρdiff, hρlip, hloc.2.2, hcorner, htri]
  have he : Real.exp (-(s * D (layerCorner L k Ω z) c)) ≤
      Real.exp (s * (R * L + Fintype.card ι)) * Real.exp (-(s * ρ x)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_left hρ hs]
  have hcut : ‖χ z • f z‖ ≤ ‖f z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (torusCutoff_nonneg _ _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (torusCutoff_le_one hm _ _ _)
  change ‖χ z • f z‖ ≤ _
  apply (le_div_iff₀ (hℓ x)).2
  calc
    _ ≤ ‖f z‖ * layerScale L k Ω x := mul_le_mul_of_nonneg_right hcut (hℓ x).le
    _ ≤ L * (layerScale L k Ω z * ‖f z‖) := by nlinarith only [hscale, norm_nonneg (f z)]
    _ ≤ L * (C * Real.exp (-(s * D (layerCorner L k Ω z) c))) :=
      mul_le_mul_of_nonneg_left (hf z) (Nat.cast_nonneg L)
    _ ≤ L * (C * (Real.exp (s * (R * L + Fintype.card ι)) *
        Real.exp (-(s * ρ x)))) := by gcongr
    _ = _ := by dsimp only [R, ρ]; ring

/-- Uniform cutoff supremum of the actual flat residual for a complete-cell source.
This supplies the residual term of the value heat estimate, with no source derivative. -/
theorem exists_norm_torusCutoff_nonlocal_componentwise_inv_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C σ ϱ : ℝ, 0 < C ∧ 0 < σ ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type*) [Fintype κ] [DecidableEq κ],
      let Q := layerCellSumMatrix (κ := κ) o L k Ω 1
      let Ql := levelLineSumMatrix (κ := κ) univ o L k Ω 1
      let K := multiscaleOneFormOperator univ L k Ω 1 Q Ql a
      let X := (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
          (Subtype.val : {z : (ι → ZMod n) × κ // z.1 ∈ (univ : Finset (ι → ZMod n))} → _)
      let V := X * (1 - multiscaleLandauProjection univ L k Ω 1 Q a) * Xᴴ -
        Qlᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Ql
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c (hc : layerCorner L k Ω c = c),
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
        (∀ r, J r ≠ 0 → layerCorner L k Ω r.2.1.1 = c) →
      ∀ M : ℝ, (∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) →
      ∀ (x : ι → ZMod n) (ν : ι),
      let u := K⁻¹ *ᵥ (Dᴴ *ᵥ J)
      ‖torusCutoff (L ^ layer k Ω x) (3 * L ^ layer k Ω x) x •
        (fun z ↦ euclideanField (V *ᵥ fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (z, ν))‖ ≤
          C * M * Real.exp (-(σ * infLayerDist L k Ω (cellSites L k Ω c)
            (cellSites_nonempty hc) x)) / layerScale L k Ω x := by
  obtain ⟨C₀, σ, ϱ₀, hC₀, hσ, hϱ₀, H⟩ :=
    exists_norm_euclideanField_nonlocal_componentwise_inv_le (ι := ι) hL ha
  let ϱ := max ϱ₀ (2 * (4 * Fintype.card ι + 2) * L)
  let C := C₀ * L * Real.exp (σ * ((4 * Fintype.card ι + 2) * L + Fintype.card ι))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, σ, ϱ, hC, hσ, hϱ₀.trans_le (le_max_left _ _),
    fun n _ k Ω o hgeom ho ho' hsep κ _ _ ↦ ?_⟩
  intro Q Ql K X V D c hc J hJ M hJM x ν u
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ z ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ₀ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist z y : ℝ) :=
    fun j hj hk z hz y hy ↦
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_lt
        (hsep j hj hk z hz y hy)
  have hh := norm_torusCutoff_smul_le_of_layerScale_mul_norm_le hgeom hsep
    (le_max_right _ _) hc hσ.le
    (fun z ↦ euclideanField (V *ᵥ fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (z, ν))
    (fun z ↦ H n k Ω o hgeom ho ho' hsep₀ κ c hc J hJ M hJM z ν) x
  exact hh.trans_eq (by dsimp only [C]; ring)

end LatticeGauge.Multiscale
