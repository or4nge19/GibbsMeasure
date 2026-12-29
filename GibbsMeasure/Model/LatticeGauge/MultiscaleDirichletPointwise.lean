/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwiseGreen

/-!
# Pointwise estimates for the flat Dirichlet Green operator

The periodic constants are chosen before the period, depth, domains and colour
space. The Schur correction uses every output coordinate, including differences
across the Dirichlet boundary. These are flat estimates; REG-X separately owes
the nonflat source identification.
-/

@[expose] public section

open Finset Matrix Filter
open scoped Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {L : ℕ} [NeZero L]

/-- The flat periodic cell-source value and full first-difference bounds, with
all auxiliary rates and counting conditions discharged by one separation
threshold. The same constants work for every colour space and every volume. -/
theorem exists_norm_inv_multiscaleOneFormOperator_one_cell_le (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ H₀ σ ϱ₀ : ℝ, 0 < H₀ ∧ 0 < σ ∧ 1 < ϱ₀ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ₀ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type*) [Fintype κ] [DecidableEq κ],
      let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      ∀ c, layerCorner L k Ω c = c → ∀ f : BondOn univ κ → ℂ,
        (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
      ∀ M : ℝ, (∀ b, ‖euclideanField (fun z ↦ f ⟨z, Or.inl (mem_univ _)⟩) b‖ ≤ M) →
      ∀ (x : ι → ZMod n) (ν : ι),
        let u := euclideanField (fun z ↦ (K⁻¹ *ᵥ f) ⟨z, Or.inl (mem_univ _)⟩)
        let D := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c
        ‖u (x, ν)‖ ≤ H₀ * layerScale L k Ω x ^ 2 * Real.exp (-(σ * D)) * M ∧
        ∀ μ, ‖u (x + Pi.single μ 1, ν) - u (x, ν)‖ ≤
          H₀ * layerScale L k Ω x * Real.exp (-(σ * D)) * M := by
  obtain ⟨γ, c_p, δ_p, c_g, c_K, lam, lamK, ϱ₁,
    hγ, hcp, hδp, hcg, hcK, hlam, hlamK, hϱ₁, H⟩ :=
    exists_norm_euclideanField_inv_multiscaleOneFormOperator_le (ι := ι) hL ha
  let ν := min lam lamK / 8
  have hν : 0 < ν := by positivity
  have hνl : 4 * ν ≤ lam := by dsimp [ν]; linarith [min_le_left lam lamK]
  have hνK : 4 * ν ≤ lamK := by dsimp [ν]; linarith [min_le_right lam lamK]
  let A := γ / (8 * (Real.exp (2 * Fintype.card ι * ν) *
    (2 * Fintype.card ι + 2 / ν)) *
      (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) +
        a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2)))
  have hA : 0 < A := by
    have := layerSumConst_nonneg (Fintype.card ι) L ν
    dsimp [A]
    positivity
  let B := √(γ / (8 * (2 * Fintype.card ι * Real.exp 1)))
  have hB : 0 < B := by dsimp [B]; positivity
  let t := min 1 (min (ν / 2) (min A B))
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have htν : t ≤ ν / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have htA : t ≤ A := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have htB : t ≤ B := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  let μ := min t (min (ν / 4) (δ_p / 8))
  have hμ : 0 < μ := by positivity
  have hμt : μ ≤ t := min_le_left _ _
  have hμν : 4 * μ ≤ ν := by
    have := (min_le_right t (min (ν / 4) (δ_p / 8))).trans (min_le_left _ _)
    change μ ≤ ν / 4 at this
    linarith only [this]
  have hμδ : 8 * μ ≤ δ_p := by
    have := (min_le_right t (min (ν / 4) (δ_p / 8))).trans (min_le_right _ _)
    change μ ≤ δ_p / 8 at this
    linarith only [this]
  have hshift : Tendsto (fun ϱ : ℝ ↦ ϱ - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    exact (eventually_ge_atTop (b + 1)).mono fun x hx ↦ by linarith only [hx]
  have hθ : Tendsto (fun ϱ : ℝ ↦ Real.log L / (ϱ - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hshift
  have hθp : Tendsto (fun ϱ : ℝ ↦
      ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hθ
      (a := (Fintype.card ι : ℝ) / 2 + 2)
  have hθμ : Tendsto (fun ϱ : ℝ ↦
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1))) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hθ
      (a := (Fintype.card ι : ℝ) / 2 + 1)
  have hνρ := Tendsto.const_mul_atTop (half_pos hν) hshift
  have hμρ := Tendsto.const_mul_atTop
    (half_pos (div_pos hμ (by norm_num : (0 : ℝ) < 8)))
    hshift
  obtain ⟨ϱ₀, hϱ, hϱL, hθν, hθδ, hθμ, hcountν, hcountμ⟩ :
      ∃ ϱ : ℝ, ϱ₁ ≤ ϱ ∧ 4 * Fintype.card ι * L ≤ ϱ ∧
        Real.log L / (ϱ - 1) ≤ ν ∧
        ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ_p / 2 ∧
        ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 ∧
        2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) ∧
        2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) := by
    have he : ∀ᶠ ϱ : ℝ in atTop, ϱ₁ ≤ ϱ ∧ 4 * Fintype.card ι * L ≤ ϱ ∧
        Real.log L / (ϱ - 1) ≤ ν ∧
        ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ_p / 2 ∧
        ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 ∧
        2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) ∧
        2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) := by
      filter_upwards [eventually_ge_atTop ϱ₁,
        eventually_ge_atTop (4 * Fintype.card ι * L : ℝ),
        hθ.eventually (gt_mem_nhds hν),
        hθp.eventually (gt_mem_nhds (half_pos hδp)),
        hθμ.eventually (gt_mem_nhds (div_pos hμ (by norm_num : (0 : ℝ) < 4))),
        hνρ.eventually_ge_atTop (2 * Fintype.card ι * Real.log L),
        hμρ.eventually_ge_atTop (2 * Fintype.card ι * Real.log L)]
        with ϱ h1 h2 h3 h4 h5 h6 h7
      exact ⟨h1, h2, h3.le, by simpa using h4.le, by simpa using h5.le, h6, h7⟩
    exact he.exists
  let H₀ := c_p * (1 + √(Fintype.card ι) *
    (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
    (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
      layerSumConst (Fintype.card ι) L μ ^ 2 +
      8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
    layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
    layerSumConst (Fintype.card ι) L (μ / 8)
  have hH₀ : 0 < H₀ := by
    have := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
    have := layerSumConst_pos (Fintype.card ι) L (by omega)
      (div_pos hμ (by norm_num : (0 : ℝ) < 8))
    have : 0 < c_p := lt_of_lt_of_le zero_lt_one hcp
    dsimp [H₀]
    positivity
  refine ⟨H₀, μ / 8, ϱ₀, hH₀, div_pos hμ (by norm_num), hϱ₁.trans_le hϱ,
    fun n _ k Ω o hgeom ho ho' hsep κ _ _ c hc f hf M hM x ν' ↦ ?_⟩
  have hγ' : 0 < cellBound (Fintype.card ι) (1 / 2) a 0 := cellBound_one_pos ha
  have hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have h := H ν μ ϱ₀ t hν hνl hνK hμ hμν hμδ hμt hϱ hθν hθδ hθμ
    hcountν hcountμ hϱL ht1 htν htA htB n k Ω o hgeom ho ho' hsep κ _ _ hγ' hQ
    (isUnit_cornerGreenSq_layerCellSumMatrix univ
      (isUnit_multiscaleOperatorOn hgeom ha.le hγ' hQ univ))
    (fun _ ↦ Iff.rfl) c hc f hf M hM x ν'
  exact ⟨h.1, h.2.1⟩

omit [NeZero L] in
open scoped Classical in
/-- The actual omitted flat covariance inverse at every permitted volume.
The pointwise constant is `2 C`; its two absolute sums have exactly the
constant `2 C d κ_{r-w}` of research reconstruction rs58 (6.1c). -/
theorem exists_blockNorm_inv_omittedCovariance_one_uniform_le
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    let C : ℝ := 8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
      2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)
    ∃ r ϱ₀ : ℝ, 0 < r ∧ 1 < ϱ₀ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ₀ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
      let O := {x : BondOn (univ : Finset (ι → ZMod n)) κ // x ∉ Set.range e}
      let F := K⁻¹.submatrix (Subtype.val : O → BondOn univ κ) Subtype.val
      let p : O → (ι → ZMod n) × ι := fun x ↦ x.1.1.1
      let D := fun b b' : (ι → ZMod n) × ι ↦ layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω b.1 b'.1
      (∀ b b', blockNorm p p F⁻¹ b b' ≤ 2 * C * Real.exp (-(r * D b b'))) ∧
      ∀ w : ℝ, 0 < w → w < r →
        2 * Fintype.card ι * Real.log L ≤ (r - w) / 2 * (ϱ₀ - 1) →
        (blockSchurNorm (expWeight w D) p p F⁻¹ : ℝ) ≤
          2 * C * Fintype.card ι * layerSumConst (Fintype.card ι) L (r - w) := by
  dsimp only
  obtain ⟨γ, c_g, c_K, lam, lamK, ϱ₁, hγ, hcg, hcK, hlam, hlamK, H⟩ :=
    exists_blockNorm_inv_omittedCovariance_one_le (ι := ι) (κ := κ) hL ha
  let ν := min lam lamK / 8
  have hν : 0 < ν := by positivity
  have hνl : 4 * ν ≤ lam := by dsimp [ν]; linarith [min_le_left lam lamK]
  have hνK : 4 * ν ≤ lamK := by dsimp [ν]; linarith [min_le_right lam lamK]
  let A := γ / (8 * (Real.exp (2 * Fintype.card ι * ν) *
    (2 * Fintype.card ι + 2 / ν)) *
      (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) +
        a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
          Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2)))
  have hA : 0 < A := by
    have := layerSumConst_nonneg (Fintype.card ι) L ν
    dsimp [A]
    positivity
  let B := √(γ / (8 * (2 * Fintype.card ι * Real.exp 1)))
  have hB : 0 < B := by dsimp [B]; positivity
  let t := min 1 (min (ν / 2) (min A B))
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have htν : t ≤ ν / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have htA : t ≤ A := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have htB : t ≤ B := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hshift : Tendsto (fun ϱ : ℝ ↦ ϱ - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    exact (eventually_ge_atTop (b + 1)).mono fun x hx ↦ by linarith only [hx]
  have hθ : Tendsto (fun ϱ : ℝ ↦ Real.log L / (ϱ - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hshift
  have hνρ := Tendsto.const_mul_atTop (half_pos hν) hshift
  have htρ := Tendsto.const_mul_atTop (half_pos (half_pos ht)) hshift
  obtain ⟨ϱ₀, hϱ, hϱL, hθν, hcountν, hcountt⟩ :
      ∃ ϱ : ℝ, max 2 ϱ₁ ≤ ϱ ∧ 4 * Fintype.card ι * L ≤ ϱ ∧
        Real.log L / (ϱ - 1) ≤ ν ∧
        2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) ∧
        2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) := by
    have he : ∀ᶠ ϱ : ℝ in atTop, max 2 ϱ₁ ≤ ϱ ∧
        4 * Fintype.card ι * L ≤ ϱ ∧ Real.log L / (ϱ - 1) ≤ ν ∧
        2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) ∧
        2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) := by
      filter_upwards [eventually_ge_atTop (max 2 ϱ₁),
        eventually_ge_atTop (4 * Fintype.card ι * L : ℝ), hθ.eventually (gt_mem_nhds hν),
        hνρ.eventually_ge_atTop (2 * Fintype.card ι * Real.log L),
        htρ.eventually_ge_atTop (2 * Fintype.card ι * Real.log L)]
        with ϱ h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3.le, h4, h5⟩
    exact he.exists
  let C : ℝ := 8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
    2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hden : 0 < 1 - ((L : ℝ) ^ 2)⁻¹ :=
    sub_pos.2 (inv_lt_one_of_one_lt₀ (by nlinarith only [hLr]))
  have hC : 0 < C := by dsimp [C]; positivity
  let B_G := 2 / γ * Real.exp (2 * Fintype.card ι * t) * Fintype.card ι *
    layerSumConst (Fintype.card ι) L (t / 2)
  have hBG : 0 < B_G := by
    have := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht)
    dsimp [B_G]
    positivity
  let r := min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * C * B_G))
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r, ϱ₀, hr, lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
    ((le_max_left _ _).trans hϱ), fun n _ k Ω o hgeom ho ho' hsep S hS houter ↦ ?_⟩
  exact (H ν ϱ₀ t hν hνl hνK ((le_max_right _ _).trans hϱ) hθν hcountν hϱL
    ht ht1 htν htA htB hcountt n k Ω o hgeom ho ho' hsep S hS houter).2

omit [NeZero L] in
open scoped Classical in
/-- Reduction of the flat Dirichlet value and full first-difference estimates
of rs58 (6.1) to periodic cell bounds, omitted-inverse decay, and the exact
Schur identity. The unconditional instance is
`exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_cell_le`. -/
theorem norm_inv_multiscaleOneFormOperator_one_dirichlet_cell_le_of_bounds
    {n : ℕ} [NeZero n] {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {κ : Type*} [Fintype κ] [DecidableEq κ] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a)
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (S : Finset (ι → ZMod n)) (hS : Ω 1 ⊆ S)
    {ϱ₀ H₀ σ r w : ℝ} (hρ0 : 1 < ϱ₀) (hH₀ : 0 ≤ H₀)
    (hw : 0 < w) (hwσ : w < σ) (hwr : w < r)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ₀ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hcountσ : 2 * Fintype.card ι * Real.log L ≤ (σ - w) / 2 * (ϱ₀ - 1))
    (hcountr : 2 * Fintype.card ι * Real.log L ≤ (r - w) / 2 * (ϱ₀ - 1)) :
    let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
      (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
    let K_S := multiscaleOneFormOperator (κ := κ) S L k Ω 1
      (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix S o L k Ω 1) a
    let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
    let O := {z : BondOn (univ : Finset (ι → ZMod n)) κ // z ∉ Set.range e}
    let F := K⁻¹.submatrix (Subtype.val : O → BondOn univ κ) Subtype.val
    let p : O → (ι → ZMod n) × ι := fun z ↦ z.1.1.1
    let D := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
    let C : ℝ := 8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
      2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)
    let B_H := 2 * C * Fintype.card ι * layerSumConst (Fintype.card ι) L (r - w)
    let H_D := H₀ + H₀ ^ 2 * B_H * layerSumConst (Fintype.card ι) L (σ - w)
    (∀ c, layerCorner L k Ω c = c → ∀ f : BondOn univ κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
      ∀ M : ℝ, (∀ b, ‖euclideanField (fun z ↦ f ⟨z, Or.inl (mem_univ _)⟩) b‖ ≤ M) →
      ∀ x ν, let u := euclideanField (fun z ↦ (K⁻¹ *ᵥ f) ⟨z, Or.inl (mem_univ _)⟩)
        ‖u (x, ν)‖ ≤ H₀ * layerScale L k Ω x ^ 2 *
          Real.exp (-(σ * D (layerCorner L k Ω x) c)) * M ∧
        ∀ μ, ‖u (x + Pi.single μ 1, ν) - u (x, ν)‖ ≤ H₀ * layerScale L k Ω x *
          Real.exp (-(σ * D (layerCorner L k Ω x) c)) * M) →
    (∀ b b', blockNorm p p F⁻¹ b b' ≤ 2 * C * Real.exp (-(r * D b.1 b'.1))) →
    (fun x y ↦ Function.extend e (fun z ↦ K_S⁻¹ z y) 0 x) =
      K⁻¹.submatrix id e - K⁻¹.submatrix id (Subtype.val : O → BondOn univ κ) * F⁻¹ *
        K⁻¹.submatrix (Subtype.val : O → BondOn univ κ) e →
    ∀ c, layerCorner L k Ω c = c → ∀ f : BondOn S κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
    ∀ M : ℝ, (∀ b, ‖euclideanField (fun z ↦
      Function.extend e f 0 ⟨z, Or.inl (mem_univ _)⟩) b‖ ≤ M) →
    ∀ x ν, let u := euclideanField (fun z ↦
        Function.extend e (K_S⁻¹ *ᵥ f) 0 ⟨z, Or.inl (mem_univ _)⟩)
      ‖u (x, ν)‖ ≤ H_D * layerScale L k Ω x ^ 2 *
        Real.exp (-(w * D (layerCorner L k Ω x) c)) * M ∧
      ∀ μ, ‖u (x + Pi.single μ 1, ν) - u (x, ν)‖ ≤ H_D * layerScale L k Ω x *
        Real.exp (-(w * D (layerCorner L k Ω x) c)) * M := by
  dsimp only
  let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
  let K_S := multiscaleOneFormOperator (κ := κ) S L k Ω 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix S o L k Ω 1) a
  let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
  have he : Function.Injective e := by
    intro b b' h
    apply Subtype.ext
    exact congrArg (fun z : BondOn univ κ ↦ z.1) h
  let O := {z : BondOn (univ : Finset (ι → ZMod n)) κ // z ∉ Set.range e}
  let p : O → (ι → ZMod n) × ι := fun z ↦ z.1.1.1
  let j : O → (((ι → ZMod n) × ι) × κ) := fun z ↦ z.1.1
  let F : Matrix O O ℂ := K⁻¹.submatrix Subtype.val Subtype.val
  let C : ℝ := 8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
    2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)
  let B_H := 2 * C * Fintype.card ι * layerSumConst (Fintype.card ι) L (r - w)
  let D := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
  have hD0 (y z : ι → ZMod n) : 0 ≤ D y z := layerDist_nonneg (Nat.cast_nonneg L) y z
  intro HP' hpoint hSchur c hc f hf M hM x ν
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
  have hC : 0 ≤ C := by
    have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hden : 0 < 1 - ((L : ℝ) ^ 2)⁻¹ :=
      sub_pos.2 (inv_lt_one_of_one_lt₀ (by nlinarith only [hLr]))
    dsimp [C]
    positivity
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
    (HP' c hc fT hfT M hM b.1 b.2).1.trans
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
  have solve (R : (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) →+ EuclideanSpace ℂ κ)
      (ω : ℝ) (hω : 0 ≤ ω)
      (hbase : ‖R (euclideanField g)‖ ≤ H₀ * ω *
        Real.exp (-(σ * D (layerCorner L k Ω x) c)) * M)
      (hcell : ∀ z, layerCorner L k Ω z = z →
        ∀ (v' : ((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) (m : ℝ),
        (∀ b, v' b ≠ 0 → layerCorner L k Ω b.1 = z) → (∀ b, ‖v' b‖ ≤ m) →
        ‖R (P v')‖ ≤ H₀ * ω * Real.exp (-(σ * D (layerCorner L k Ω x) z)) * m) :
      ‖R u‖ ≤ (H₀ + H₀ ^ 2 * B_H * layerSumConst (Fintype.card ι) L (σ - w)) *
        ω * Real.exp (-(w * D (layerCorner L k Ω x) c)) * M := by
    have hb := hbase.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hrate _ _) (mul_nonneg hH₀ hω)) hM0)
    have hv' := norm_apply_layerZero_source_le hgeom hρ0 hsep (R.comp P)
      (layerCorner L k Ω x) c hH₀ hω (mul_nonneg hBH hH₀) hM0 hw.le (sub_pos.2 hwσ)
      hcountσ hcell v hsupp hv
    rw [hu, map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add hb hv').trans_eq (by ring))
  let R : (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) →+ EuclideanSpace ℂ κ :=
    Pi.evalAddMonoidHom (fun _ ↦ EuclideanSpace ℂ κ) (x, ν)
  have hreads := HP' c hc fT hfT M hM x ν
  constructor
  · exact solve R (layerScale L k Ω x ^ 2) (sq_nonneg _) hreads.1
      (fun z hz v' m hv' hm ↦ (HP' z hz (fun b ↦ v' b.1.1 b.1.2)
        (fun b hb ↦ hv' b.1.1 (fun h ↦ hb
          (congrArg (fun v : EuclideanSpace ℂ κ ↦ v b.1.2) h))) m hm x ν).1)
  · intro μ
    let R' : (((ι → ZMod n) × ι) → EuclideanSpace ℂ κ) →+ EuclideanSpace ℂ κ :=
      Pi.evalAddMonoidHom (fun _ ↦ EuclideanSpace ℂ κ) (x + Pi.single μ 1, ν) - R
    exact solve R' (layerScale L k Ω x) (layerScale_pos hgeom.one_le _).le (hreads.2 μ)
      (fun z hz v' m hv' hm ↦ (HP' z hz (fun b ↦ v' b.1.1 b.1.2)
        (fun b hb ↦ hv' b.1.1 (fun h ↦ hb
          (congrArg (fun v : EuclideanSpace ℂ κ ↦ v b.1.2) h))) m hm x ν).2 μ)

open scoped Classical in
/-- Research reconstruction rs58 (6.1), at the actual flat Dirichlet
operator. Both reads act on its full zero extension, including stars that
cross the boundary. The coefficient is exactly `H₀ + H₀² B_H κ_{σ-w}`.
REG-X still owes both physical absolute Green sums and nonflat identification. -/
theorem exists_norm_inv_multiscaleOneFormOperator_one_dirichlet_cell_le
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    let C : ℝ := 8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
      2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)
    ∃ H₀ σ r w ϱ₀ : ℝ, 0 < H₀ ∧ 0 < σ ∧ 0 < r ∧ 0 < w ∧ w < σ ∧ w < r ∧ 1 < ϱ₀ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ₀ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      let K := multiscaleOneFormOperator S L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix S o L k Ω 1) a
      let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
      let B_H := 2 * C * Fintype.card ι * layerSumConst (Fintype.card ι) L (r - w)
      let H_D := H₀ + H₀ ^ 2 * B_H * layerSumConst (Fintype.card ι) L (σ - w)
      ∀ c, layerCorner L k Ω c = c → ∀ f : BondOn S κ → ℂ,
        (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) →
      ∀ M : ℝ, (∀ b, ‖euclideanField (fun z ↦
        Function.extend e f 0 ⟨z, Or.inl (mem_univ _)⟩) b‖ ≤ M) →
      ∀ (x : ι → ZMod n) (ν : ι),
        let u := euclideanField (fun z ↦
          Function.extend e (K⁻¹ *ᵥ f) 0 ⟨z, Or.inl (mem_univ _)⟩)
        let D := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c
        ‖u (x, ν)‖ ≤ H_D * layerScale L k Ω x ^ 2 * Real.exp (-(w * D)) * M ∧
        ∀ μ, ‖u (x + Pi.single μ 1, ν) - u (x, ν)‖ ≤
          H_D * layerScale L k Ω x * Real.exp (-(w * D)) * M := by
  classical
  dsimp only
  obtain ⟨H₀, σ, ϱ₁, hH₀, hσ, hϱ₁, HP⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_one_cell_le (ι := ι) hL ha
  obtain ⟨r, ϱ₂, hr, hϱ₂, HO⟩ :=
    exists_blockNorm_inv_omittedCovariance_one_uniform_le (ι := ι) (κ := κ) hL ha
  obtain ⟨ϱ₃, HS⟩ :=
    exists_multiscaleOneFormOperator_one_dirichlet_schur (ι := ι) (κ := κ) hL ha
  let w := min σ r / 2
  have hw : 0 < w := by positivity
  have hwσ : w < σ := by dsimp [w]; linarith only [hσ, min_le_left σ r]
  have hwr : w < r := by dsimp [w]; linarith only [hr, min_le_right σ r]
  have hshift : Tendsto (fun ϱ : ℝ ↦ ϱ - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    exact (eventually_ge_atTop (b + 1)).mono fun x hx ↦ by linarith only [hx]
  have hσρ := Tendsto.const_mul_atTop (half_pos (sub_pos.2 hwσ)) hshift
  have hrρ := Tendsto.const_mul_atTop (half_pos (sub_pos.2 hwr)) hshift
  obtain ⟨ϱ₀, hϱ, hcountσ, hcountr⟩ : ∃ ϱ : ℝ, max ϱ₁ (max ϱ₂ ϱ₃) ≤ ϱ ∧
      2 * Fintype.card ι * Real.log L ≤ (σ - w) / 2 * (ϱ - 1) ∧
      2 * Fintype.card ι * Real.log L ≤ (r - w) / 2 * (ϱ - 1) := by
    have he : ∀ᶠ ϱ : ℝ in atTop, max ϱ₁ (max ϱ₂ ϱ₃) ≤ ϱ ∧
        2 * Fintype.card ι * Real.log L ≤ (σ - w) / 2 * (ϱ - 1) ∧
        2 * Fintype.card ι * Real.log L ≤ (r - w) / 2 * (ϱ - 1) := by
      filter_upwards [eventually_ge_atTop (max ϱ₁ (max ϱ₂ ϱ₃)),
        hσρ.eventually_ge_atTop (2 * Fintype.card ι * Real.log L),
        hrρ.eventually_ge_atTop (2 * Fintype.card ι * Real.log L)] with ϱ h1 h2 h3
      exact ⟨h1, h2, h3⟩
    exact he.exists
  have hρ1 : ϱ₁ ≤ ϱ₀ := (le_max_left _ _).trans hϱ
  have hρ2 : ϱ₂ ≤ ϱ₀ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hρ3 : ϱ₃ ≤ ϱ₀ := (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
  have hρ0 : 1 < ϱ₀ := hϱ₁.trans_le hρ1
  refine ⟨H₀, σ, r, w, ϱ₀, hH₀, hσ, hr, hw, hwσ, hwr, hρ0,
    fun n _ k Ω o hgeom ho ho' hsep S hS houter c hc f hf M hM x ν ↦ ?_⟩
  have hsep' (ρ : ℝ) (hρ : ρ ≤ ϱ₀) :
      ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ρ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ) :=
    fun j hj hk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hρ (by positivity)).trans_lt (hsep j hj hk x hx y hy)
  exact norm_inv_multiscaleOneFormOperator_one_dirichlet_cell_le_of_bounds hL ha
    hgeom o S hS hρ0 hH₀.le hw hwσ hwr hsep hcountσ hcountr
    (HP n k Ω o hgeom ho ho' (hsep' _ hρ1) κ)
    (HO n k Ω o hgeom ho ho' (hsep' _ hρ2) S hS houter).1
    (HS n k Ω o hgeom ho ho' (hsep' _ hρ3) S hS houter).2.2.2 c hc f hf M hM x ν

end LatticeGauge.Multiscale
