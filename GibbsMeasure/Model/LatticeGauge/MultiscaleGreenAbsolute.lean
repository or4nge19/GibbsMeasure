/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletAbsolute
public import GibbsMeasure.Mathlib.Analysis.Matrix.SingletonBlock

/-!
# Physical absolute sums of the flat one-form Green operator

Colour blocks of the flat inverse have the scalar coefficient's operator norm.
The physical normalization retains the actual layer scales at both indices.
Self-adjointness turns the cubic row scale ratio into a linear column ratio.
The density and measure factors cancel at every positive physical mesh size.
These are flat estimates; REG-X owes the nonflat source identification.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- At every colour dimension, each fine colour block of the flat inverse
has exactly the norm of the scalar coefficient, without a colour factor. -/
theorem blockNorm_inv_multiscaleOneFormOperator_one_eq
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] (o o' : List ι) (a : ℝ)
    (b c : BondOn (univ : Finset (ι → ZMod n)) Unit) :
    let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
      (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o' L k Ω 1) a
    let K₁ := multiscaleOneFormOperator (κ := Unit) univ L k Ω 1
      (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o' L k Ω 1) a
    let p : BondOn univ κ → BondOn univ Unit := fun z ↦ ⟨(z.1.1, ()), z.2⟩
    blockNorm p p K⁻¹ b c = ‖K₁⁻¹ b c‖ := by
  obtain ⟨X, hX, hX₁⟩ := exists_kronecker_one_submatrix_inv
    (exists_multiscaleOneFormOperator_one_kronecker (L := L) (k := k) (Ω := Ω)
      (κ := κ) (κ' := Unit) univ o o' a)
  let p : BondOn (univ : Finset (ι → ZMod n)) κ → BondOn univ Unit :=
    fun z ↦ ⟨(z.1.1, ()), z.2⟩
  let q : {y : (ι → ZMod n) × ι //
      y.1 ∈ (univ : Finset (ι → ZMod n)) ∨ y.1 + Pi.single y.2 1 ∈ univ} →
      BondOn (univ : Finset (ι → ZMod n)) Unit := fun z ↦ ⟨(z.1, ()), z.2⟩
  have h₁ := blockNorm_eq_of_submatrix_eq_kronecker_one hX
    (P := p) (Q := p) (p := q) (q := q) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) b c
  have h₂ := blockNorm_eq_of_submatrix_eq_kronecker_one hX₁
    (P := id) (Q := id) (p := q) (q := q) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) b c
  exact h₁.trans (h₂.symm.trans
    (l2_blockNorm_eq_norm_apply_of_injective _ Function.injective_id
      Function.injective_id b c))

/-- Flat physical Green absolute row and column sums, with the actual
`1 ← 3` scale factors of research reconstruction rs56 (3.4) and (3.5).
The constants precede the volume, depth, domains and colour dimension.
The rate and counting conditions are explicit; no absolute estimate is assumed. -/
theorem exists_sum_blockNorm_inv_multiscaleOneFormOperator_one_physical_le
    [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ H σ ϱ₀ : ℝ, 0 < H ∧ 0 < σ ∧ 1 < ϱ₀ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι)
      (ϱ : ℝ), ϱ₀ ≤ ϱ → IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty κ] (η : ℝ), 0 < η → ∀ w : ℝ,
      let θ := Real.log L / (ϱ - 1)
      0 ≤ w → w < σ - 3 * θ →
      2 * Fintype.card ι * Real.log L ≤ (σ - w - 3 * θ) / 2 * (ϱ - 1) →
      let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let G := (η ^ 3 / (η ^ Fintype.card ι * η)) • K⁻¹
      let p : BondOn univ κ → BondOn univ Unit := fun z ↦ ⟨(z.1.1, ()), z.2⟩
      let s : BondOn univ Unit → ℝ := fun z ↦ η * layerScale L k Ω z.1.1.1
      let D := fun b c : BondOn univ Unit ↦ layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω b.1.1.1) (layerCorner L k Ω c.1.1.1)
      ∀ b : BondOn univ Unit,
        (∑ c, η ^ Fintype.card ι * (s b / s c ^ 3) * Real.exp (w * D b c) *
          blockNorm p p G b c) ≤
          H * (L : ℝ) ^ 3 * layerSumConst (Fintype.card ι) L (σ - w - 3 * θ) ∧
        (∑ c, η ^ Fintype.card ι * (s c / s b ^ 3) * Real.exp (w * D c b) *
          blockNorm p p G c b) ≤
          H * L * layerSumConst (Fintype.card ι) L (σ - w - θ) := by
  obtain ⟨H, σ, ϱ₀, hH, hσ, hϱ₀, HP⟩ :=
    exists_sum_norm_inv_multiscaleOneFormOperator_one_cell_le (ι := ι) hL ha
  refine ⟨H, σ, ϱ₀, hH, hσ, hϱ₀, fun n _ k Ω o ϱ hϱ₀ϱ hgeom ho ho' hsep κ _ _ _
    η hη w hw hrate hcount b ↦ ?_⟩
  let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
  let K₁ := multiscaleOneFormOperator (κ := Unit) univ L k Ω 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
  let p : BondOn (univ : Finset (ι → ZMod n)) κ → BondOn univ Unit :=
    fun z ↦ ⟨(z.1.1, ()), z.2⟩
  let q : BondOn (univ : Finset (ι → ZMod n)) Unit → ι → ZMod n :=
    fun z ↦ layerCorner L k Ω z.1.1.1
  let s := layerScale L k Ω
  let D := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
  let θ := Real.log L / (ϱ - 1)
  let C := univ.filter fun c : ι → ZMod n ↦ layerCorner L k Ω c = c
  have hϱ : 1 < ϱ := hϱ₀.trans_le hϱ₀ϱ
  have hθ : 0 ≤ θ := div_nonneg (Real.log_nonneg (by exact_mod_cast hgeom.one_le))
    (sub_pos.2 hϱ).le
  have h3 : 0 < σ - w - 3 * θ := by linarith only [hrate]
  have h1 : 0 < σ - w - θ := by linarith only [h3, hθ]
  have hcount1 : 2 * Fintype.card ι * Real.log L ≤
      (σ - w - θ) / 2 * (ϱ - 1) := by
    nlinarith only [hcount, hθ, hϱ]
  have hq (i : BondOn (univ : Finset (ι → ZMod n)) Unit) : q i ∈ C :=
    mem_filter.2 ⟨mem_univ _, layerCorner_layerCorner hgeom.one_le
      hgeom.nested hgeom.block _⟩
  have hs (x : ι → ZMod n) : 0 < s x := layerScale_pos hgeom.one_le x
  have hsq (i : BondOn (univ : Finset (ι → ZMod n)) Unit) : s (q i) = s i.1.1.1 :=
    layerScale_layerCorner hgeom _
  have hnorm (i j : BondOn (univ : Finset (ι → ZMod n)) Unit) :
      blockNorm p p K⁻¹ i j = ‖K₁⁻¹ i j‖ :=
    blockNorm_inv_multiscaleOneFormOperator_one_eq o o a i j
  have hphysical (i j : BondOn (univ : Finset (ι → ZMod n)) Unit) (E : ℝ) :
      η ^ Fintype.card ι * ((η * s i.1.1.1) / (η * s j.1.1.1) ^ 3) * E *
        blockNorm p p ((η ^ 3 / (η ^ Fintype.card ι * η)) • K⁻¹) i j =
      s i.1.1.1 / s j.1.1.1 ^ 3 * E * ‖K₁⁻¹ i j‖ := by
    rw [blockNorm_smul (fun c X ↦ norm_smul c X), Real.norm_eq_abs,
      abs_of_pos (by positivity), hnorm]
    field_simp [hη.ne', (hs j.1.1.1).ne']
  have hP := HP n k Ω o hgeom ho ho' (fun j hj hk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hϱ₀ϱ (by positivity)).trans_lt
      (hsep j hj hk x hx y hy))
  have hcell (c : ι → ZMod n) (hc : c ∈ C) :
      (∑ i ∈ univ.filter (fun i ↦ q i = c), ‖K₁⁻¹ b i‖) ≤
        H * s b.1.1.1 ^ 2 * Real.exp (-(σ * D (q b) c)) ∧
      (∑ i ∈ univ.filter (fun i ↦ q i = c), ‖K₁⁻¹ i b‖) ≤
        H * s b.1.1.1 ^ 2 * Real.exp (-(σ * D (q b) c)) :=
    hP c (mem_filter.1 hc).2 b
  have hratio (c : ι → ZMod n) :
      s b.1.1.1 / s c ≤ L * Real.exp (θ * D (q b) c) := by
    rw [div_le_iff₀ (hs c)]
    have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep c (q b)
    rw [layerDist_comm (Nat.cast_nonneg L) c (q b)] at h
    change s (q b) ≤ L * s c * Real.exp (θ * D (q b) c) at h
    rw [hsq b] at h
    exact h.trans_eq (by ring)
  have hratio' (c : ι → ZMod n) :
      s c / s b.1.1.1 ≤ L * Real.exp (θ * D (q b) c) := by
    rw [div_le_iff₀ (hs b.1.1.1)]
    have h := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep (q b) c
    change s c ≤ L * s (q b) * Real.exp (θ * D (q b) c) at h
    rw [hsq b] at h
    exact h.trans_eq (by ring)
  have hW3 (c : ι → ZMod n) : s b.1.1.1 / s c ^ 3 ≤
      ((L : ℝ) ^ 3 / s b.1.1.1 ^ 2) * Real.exp ((3 * θ) * D (q b) c) := by
    calc
      _ = (s b.1.1.1 / s c) ^ 3 / s b.1.1.1 ^ 2 := by
        field_simp [(hs c).ne', (hs b.1.1.1).ne']
      _ ≤ (L * Real.exp (θ * D (q b) c)) ^ 3 / s b.1.1.1 ^ 2 := by
        have hsb := hs b.1.1.1
        have hsc := hs c
        gcongr
        exact hratio c
      _ = _ := by
        rw [mul_pow, ← Real.exp_nat_mul]
        ring_nf
  have hW1 (c : ι → ZMod n) : s c / s b.1.1.1 ^ 3 ≤
      ((L : ℝ) / s b.1.1.1 ^ 2) * Real.exp (θ * D (q b) c) := by
    calc
      _ = (s c / s b.1.1.1) / s b.1.1.1 ^ 2 := by ring
      _ ≤ (L * Real.exp (θ * D (q b) c)) / s b.1.1.1 ^ 2 := by
        gcongr
        exact hratio' c
      _ = _ := by ring
  have hsum3 := Finset.sum_weight_mul_exp_le_of_sum_fiber_le C q hq
    (fun i ↦ ‖K₁⁻¹ b i‖) (D (q b)) (fun c ↦ s b.1.1.1 / s c ^ 3)
    (C := H * s b.1.1.1 ^ 2) (A := (L : ℝ) ^ 3 / s b.1.1.1 ^ 2)
    (σ := σ) (w := w) (t := 3 * θ) (by positivity)
    (fun c _ ↦ div_nonneg (hs _).le (pow_nonneg (hs _).le _))
    (fun c _ ↦ hW3 c) (fun c hc ↦ (hcell c hc).1)
  have hsum1 := Finset.sum_weight_mul_exp_le_of_sum_fiber_le C q hq
    (fun i ↦ ‖K₁⁻¹ i b‖) (D (q b)) (fun c ↦ s c / s b.1.1.1 ^ 3)
    (C := H * s b.1.1.1 ^ 2) (A := (L : ℝ) / s b.1.1.1 ^ 2)
    (σ := σ) (w := w) (t := θ) (by positivity)
    (fun c _ ↦ div_nonneg (hs _).le (pow_nonneg (hs _).le _))
    (fun c _ ↦ hW1 c) (fun c hc ↦ (hcell c hc).2)
  have hc3 := sum_exp_neg_layerDist_corner_le hgeom hϱ hsep h3 le_rfl hcount (q b)
  have hc1 := sum_exp_neg_layerDist_corner_le hgeom hϱ hsep h1 le_rfl hcount1 (q b)
  constructor
  · calc
      _ = ∑ c, s b.1.1.1 / s (q c) ^ 3 * Real.exp (w * D (q b) (q c)) *
          ‖K₁⁻¹ b c‖ := by
        apply sum_congr rfl
        intro c _
        change η ^ Fintype.card ι * ((η * s b.1.1.1) / (η * s c.1.1.1) ^ 3) *
          Real.exp (w * D (q b) (q c)) *
          blockNorm p p ((η ^ 3 / (η ^ Fintype.card ι * η)) • K⁻¹) b c = _
        rw [hphysical, hsq c]
      _ ≤ _ := hsum3
      _ ≤ H * s b.1.1.1 ^ 2 * ((L : ℝ) ^ 3 / s b.1.1.1 ^ 2) *
          layerSumConst (Fintype.card ι) L (σ - w - 3 * θ) := by
        exact mul_le_mul_of_nonneg_left hc3 (by positivity)
      _ = _ := by dsimp only [θ]; field_simp [(hs b.1.1.1).ne']
  · calc
      _ = ∑ c, s (q c) / s b.1.1.1 ^ 3 * Real.exp (w * D (q b) (q c)) *
          ‖K₁⁻¹ c b‖ := by
        apply sum_congr rfl
        intro c _
        change η ^ Fintype.card ι * ((η * s c.1.1.1) / (η * s b.1.1.1) ^ 3) *
          Real.exp (w * D (q c) (q b)) *
          blockNorm p p ((η ^ 3 / (η ^ Fintype.card ι * η)) • K⁻¹) c b = _
        rw [hphysical, hsq c,
          show D (q c) (q b) = D (q b) (q c) from
            layerDist_comm (Nat.cast_nonneg L) (q c) (q b)]
      _ ≤ _ := hsum1
      _ ≤ H * s b.1.1.1 ^ 2 * ((L : ℝ) / s b.1.1.1 ^ 2) *
          layerSumConst (Fintype.card ι) L (σ - w - θ) := by
        exact mul_le_mul_of_nonneg_left hc1 (by positivity)
      _ = _ := by dsimp only [θ]; field_simp [(hs b.1.1.1).ne']

/-- A positive physical rate and both absolute Green bounds can be chosen
before every geometric and colour parameter. This discharges the numeric
rate and counting conditions of the explicit physical estimates, and gives
the same bound in the native block Schur norm. -/
theorem exists_sum_blockNorm_inv_multiscaleOneFormOperator_one_physical_uniform_le
    [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B w ϱ₀ : ℝ, 0 < B ∧ 0 < w ∧ 1 < ϱ₀ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ₀ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type*) [Fintype κ] [DecidableEq κ] [Nonempty κ] (η : ℝ), 0 < η →
      let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let G := (η ^ 3 / (η ^ Fintype.card ι * η)) • K⁻¹
      let p : BondOn univ κ → BondOn univ Unit := fun z ↦ ⟨(z.1.1, ()), z.2⟩
      let s : BondOn univ Unit → ℝ := fun z ↦ η * layerScale L k Ω z.1.1.1
      let D := fun b c : BondOn univ Unit ↦ layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω b.1.1.1) (layerCorner L k Ω c.1.1.1)
      (∀ b : BondOn univ Unit,
        (∑ c, η ^ Fintype.card ι * (s b / s c ^ 3) * Real.exp (w * D b c) *
          blockNorm p p G b c) ≤ B ∧
        (∑ c, η ^ Fintype.card ι * (s c / s b ^ 3) * Real.exp (w * D c b) *
          blockNorm p p G c b) ≤ B) ∧
      (blockSchurNorm (fun b c ↦ Real.toNNReal
        (η ^ Fintype.card ι * (s b / s c ^ 3) * Real.exp (w * D b c))) p p G : ℝ) ≤ B := by
  obtain ⟨H, σ, ϱ₁, hH, hσ, hϱ₁, HP⟩ :=
    exists_sum_blockNorm_inv_multiscaleOneFormOperator_one_physical_le (ι := ι) hL ha
  let d : ℝ := Fintype.card ι
  let ϱ := max ϱ₁ (2 + 16 * (d + 1) * Real.log L / σ)
  let θ := Real.log L / (ϱ - 1)
  have hϱ₁ϱ : ϱ₁ ≤ ϱ := le_max_left _ _
  have hϱ : 1 < ϱ := hϱ₁.trans_le hϱ₁ϱ
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast one_le_two.trans hL)
  have hnum : 16 * (d + 1) * Real.log L ≤ σ * (ϱ - 1) := by
    have hρ := le_max_right ϱ₁ (2 + 16 * (d + 1) * Real.log L / σ)
    have hdiv : 16 * (d + 1) * Real.log L / σ ≤ ϱ - 1 := by
      change 2 + 16 * (d + 1) * Real.log L / σ ≤ ϱ at hρ
      linarith only [hρ]
    exact (div_le_iff₀ hσ).1 hdiv |>.trans_eq (mul_comm _ _)
  have hθ : θ ≤ σ / 16 := by
    rw [div_le_iff₀ (sub_pos.2 hϱ)]
    nlinarith only [hnum, mul_nonneg hd hlog]
  have hr : 0 < σ - σ / 4 - 3 * θ := by linarith only [hθ, hσ]
  have hr' : σ / 2 ≤ σ - σ / 4 - 3 * θ := by linarith only [hθ, hσ]
  have hc : 2 * Fintype.card ι * Real.log L ≤
      (σ - σ / 4 - 3 * θ) / 2 * (ϱ - 1) := by
    have hbase : 2 * d * Real.log L ≤ σ / 4 * (ϱ - 1) := by
      nlinarith only [hnum, hlog, mul_nonneg hd hlog]
    exact hbase.trans (mul_le_mul_of_nonneg_right (by linarith only [hr'])
      (sub_pos.2 hϱ).le)
  have hr1 : 0 < σ - σ / 4 - θ := by linarith only [hθ, hσ]
  let B₃ := H * (L : ℝ) ^ 3 * layerSumConst (Fintype.card ι) L (σ - σ / 4 - 3 * θ)
  let B₁ := H * L * layerSumConst (Fintype.card ι) L (σ - σ / 4 - θ)
  have hB₃ : 0 < B₃ := mul_pos (mul_pos hH (by positivity))
    (layerSumConst_pos _ _ (one_le_two.trans hL) hr)
  refine ⟨max B₃ B₁, σ / 4, ϱ, hB₃.trans_le (le_max_left _ _),
    by positivity, hϱ, fun n _ k Ω o hgeom ho ho' hsep κ _ _ _ η hη ↦ ?_⟩
  have h := HP n k Ω o ϱ hϱ₁ϱ hgeom ho ho' hsep κ η hη (σ / 4)
    (by positivity) (by linarith only [hr]) hc
  have hb (b : BondOn (univ : Finset (ι → ZMod n)) Unit) :=
    And.intro ((h b).1.trans (le_max_left B₃ B₁)) ((h b).2.trans (le_max_right B₃ B₁))
  refine ⟨hb, l2_blockSchurNorm_le_of_sum_mul_le
    (hB₃.le.trans (le_max_left _ _)) ?_ ?_⟩
  · intro b
    convert (hb b).1 using 1
    apply sum_congr rfl
    intro c _
    have hsb := mul_pos hη (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le b.1.1.1)
    have hsc := mul_pos hη (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le c.1.1.1)
    rw [Real.coe_toNNReal _ (by dsimp only; positivity)]
  · intro c
    convert (hb c).2 using 1
    apply sum_congr rfl
    intro b _
    have hsb := mul_pos hη (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le b.1.1.1)
    have hsc := mul_pos hη (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le c.1.1.1)
    rw [Real.coe_toNNReal _ (by dsimp only; positivity)]

end LatticeGauge.Multiscale
