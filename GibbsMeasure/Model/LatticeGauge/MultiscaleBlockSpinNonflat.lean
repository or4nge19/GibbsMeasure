/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleBlockSpin
public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchTower
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette

/-!
# The decay of the block-spin step at the running couplings, at a non-flat background

The hypotheses of the four decay statements of `GibbsMeasure.Model.LatticeGauge.MultiscaleBlockSpin`
at Bałaban's running couplings (T. Bałaban, CMP 99 (1985), 389, (3.24)–(3.25)) hold at a
NON-FLAT background, in every dimension `d ≥ 2`
(directions `μ₀ < ν₀`), at every depth `k ≥ 1`, on the towers `(ℤ/2 L^q)^ι` of every large
`q`, with constants `γ`, `ε` that do not depend on `q`. The averaging is the contour-transport
kernel `cellKernelMatrix` of `gaugeAverageKernel` for any contour choice (`contourFamily`, CMP 109
(0.4), among them) in the FUNDAMENTAL representation `ρ = id` on `𝔼 = ℂ^κ`: the kernel of the
print's `Q'_j(U)` of (3.18)–(3.19) with `ρ` in place of `R = Ad` (said first: the background is
central, and `Ad` acts on it trivially, so in the adjoint representation it would be flat).

* `exists_ne_of_plaquetteHolonomy_ne_one`: a field with a plaquette `≠ 1` is not constant (the
  holonomy of a constant field is `u u u⁻¹ u⁻¹ = 1`);
* `exists_nonflat_isCellAverage_gaugeAverageKernel_and_multiscaleError_lt_one`: **the hypotheses
  at a non-flat background** — there are `γ > 0`, `ε > 0` and `q₀` such that for every `q ≥ q₀`
  some geometry of depth `k` with two layers (`k` at the origin, `k - 1` at `(L^k, …, L^k)`) and
  some field (the constant curvature field of one flux quantum in the plane `(μ₀, ν₀)`, a central
  `U(1)` background) have: the plaquette at the origin in that plane is not `1`, the field is
  not constant, every plaquette is within `π L^{-2(q-k)} ℓ(p)⁻²` of `1`, `multiscaleError < 1`
  at the coupling `a`, and the contour-transport average is an averaging of the cells with
  lower bound `γ` at the coupling `a (1 - L⁻²)` (the lower coupling of
  `balabanCellWeight_mem_Icc`) for every contour choice;
* `exists_nonflat_norm_averageOn_inv_balabanCellWeight_apply_le`: there
  the entries of `Q' G'_W Q'*` at the weights `W = balabanCellWeight` (the couplings `a_j`) decay,
  `≤ (1 - s)⁻¹ e^{4 d ε} (#κ / γ) ℓ(c)^{1 + d/2} ℓ(c')^{1 + d/2} e^{-ε d(c, c')}`
  (`norm_averageOn_mul_inv_multiscaleOperatorW_mul_conjTranspose_apply_le`, whose weight
  hypotheses are `balabanCellWeight_mem_Icc`; the same hypotheses are those of
  `norm_penaltySchur_laplacianOn_sqrt_diagonal_sub_one_apply_le` at that weight);
* `exists_nonflat_norm_penaltySchur_balabanCellWeight_sub_one_apply_le`: there
  the entries of the block-spin step `D = penaltySchur (Ω₀ Δ_U Ω₀) (T Q') 1` at the couplings
  `a_j` decay, `‖(D - 1)_{ij}‖ ≤ a (1 - s)⁻¹ e^{4 d ε} (#κ / γ) e^{-ε d(i, j)}`, for every set
  `S` containing the corners of its sites
  (`norm_penaltySchur_laplacianOn_sqrt_balabanCellWeight_sub_one_apply_le`).

The ingredients are the carrier's: the two-layer non-flat instance
`exists_twoLayer_plaquetteHolonomy_and_ne_one` (separated at every `ϱ`), the averaging of the
cells by the contour-transport kernel under small plaquettes
`exists_isCellAverage_gaugeAverageKernel_of_plaquette`
(its lower bound and smallness precede the volume), and the rate
`exists_multiscaleError_lt_one`. The background is central: the adjoint representation acts on it
trivially, the fundamental one (used here, `𝔼 = ℂ^κ`) does not.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder MatrixOrder

namespace LatticeGauge

/-- **A field with a plaquette not `1` is not constant**: the holonomy of a constant field `u` is
`u u u⁻¹ u⁻¹ = 1`. -/
theorem exists_ne_of_plaquetteHolonomy_ne_one {X ι G : Type*} [Add X] [LT ι] [Group G]
    {e : ι → X} {U : LatticeLink X ι → G} {p : LatticePlaquette X ι}
    (h : plaquetteHolonomy e U p ≠ 1) : ∃ l l', U l ≠ U l' := by
  by_contra hc
  simp only [not_exists, ne_eq, not_not] at hc
  refine h ?_
  have hU : ∀ l, U l = U ⟨p.site, p.dir1⟩ := fun l ↦ hc l _
  simp only [plaquetteHolonomy, squareHolonomy, hU, mul_inv_cancel_right, mul_inv_cancel]

namespace Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  [Nonempty κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The hypotheses of the decay at the running couplings hold at a non-flat background** (a
witness; `d ≥ 2` through the directions `μ₀ < ν₀`; two layers; a central `U(1)` background in the
fundamental representation): for `L ≥ 2`, `k ≥ 1` and `a > 0` there are `γ > 0`, `ε > 0` and
`q₀` such that for every `q ≥ q₀` some geometry `Ω` of depth `k` on `(ℤ/2 L^q)^ι` with the layer
`k` at the origin and the layer `k - 1` at `(L^k, …, L^k)`, and some field `U` with its
plaquette at the origin in the plane `(μ₀, ν₀)` not `1`, not constant, and every plaquette within
`π L^{-2(q-k)} ℓ(p)⁻²` of `1`, have `multiscaleError < 1` at `a` and, for every contour choice
`F`, the average `cellKernelMatrix L k Ω (gaugeAverageKernel L 2 q F k Ω U)` is an
averaging of the cells with lower bound `γ` at the coupling `a (1 - L⁻²)`. -/
theorem exists_nonflat_isCellAverage_gaugeAverageKernel_and_multiscaleError_lt_one
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {k : ℕ} (hk : 1 ≤ k) {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ γ > 0, ∃ ε > 0, ∃ q₀ : ℕ, ∀ q, q₀ ≤ q →
      ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L 2 q)))
        (U : LatticeLink (ι → ZMod (towerSize L 2 q)) ι → unitary (𝔼 →L[ℂ] 𝔼)),
        k < q ∧ IsMultiscaleGeometry L k Ω ∧ layer k Ω 0 = k ∧
        layer k Ω (fun _ ↦ ((L ^ k : ℕ) : ZMod (towerSize L 2 q))) = k - 1 ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧ (∃ l l', U l ≠ U l') ∧
        (∀ p : LatticePlaquette (ι → ZMod (towerSize L 2 q)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            Real.pi / ((L : ℝ) ^ (q - k)) ^ 2 / layerScale L k Ω p.site ^ 2) ∧
        multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1 ∧
        ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
          IsCellAverage L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L 2 q F k Ω U))
            (a * (1 - 1 / (L : ℝ) ^ 2)) γ := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hq1 : 1 / (L : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ hL1 two_ne_zero
  have ha' : 0 < a * (1 - 1 / (L : ℝ) ^ 2) := mul_pos ha (by linarith)
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, H⟩ := exists_isCellAverage_gaugeAverageKernel_of_plaquette ι κ hL ha'
  obtain ⟨ε, hε, -, hs⟩ := exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card κ) a γ
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (Real.pi / ε₁) hL1
  refine ⟨γ, hγ, ε, hε, k + m + 1, fun q hq ↦ ?_⟩
  have hkq : k < q := by omega
  obtain ⟨Ω, U, hgeom, -, hsep, hU, hne, hl0, hl1⟩ :=
    exists_twoLayer_plaquetteHolonomy_and_ne_one (κ := κ) hL hk hkq hμν ϱ
  have hsmall : Real.pi / ((L : ℝ) ^ (q - k)) ^ 2 ≤ ε₁ := by
    have hmq : m ≤ q - k := by omega
    have h1 : (L : ℝ) ^ m ≤ (L : ℝ) ^ (q - k) := pow_le_pow_right₀ hL1.le hmq
    have h0 : (1 : ℝ) ≤ (L : ℝ) ^ (q - k) := one_le_pow₀ hL1.le
    have h2 : (L : ℝ) ^ (q - k) ≤ ((L : ℝ) ^ (q - k)) ^ 2 := by nlinarith
    have h3 : Real.pi < (L : ℝ) ^ m * ε₁ := (div_lt_iff₀ hε₁).1 hm
    have h4 : (L : ℝ) ^ m * ε₁ ≤ ((L : ℝ) ^ (q - k)) ^ 2 * ε₁ :=
      mul_le_mul_of_nonneg_right (h1.trans h2) hε₁.le
    rw [div_le_iff₀ (pow_pos (pow_pos (by linarith) _) 2)]
    linarith
  refine ⟨Ω, U, hkq, hgeom, hl0, hl1, hne, exists_ne_of_plaquetteHolonomy_ne_one hne, hU, hs,
    fun F hF ↦ ?_⟩
  exact H 2 q k Ω hgeom hkq.le hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) F hF U _ (by positivity) hsmall hU

/-- **The entries of `Q' G'_W Q'*` at the running couplings decay at a non-flat background**
(NO PRINTED COUNTERPART for the witness): at the geometry and the field of
`exists_nonflat_isCellAverage_gaugeAverageKernel_and_multiscaleError_lt_one`, for every contour
choice `F`, every set `S` and all corners `c`, `c'`, the entry of `Q' G'_W Q'*` at
`W = balabanCellWeight` (Bałaban's couplings `a_j`) is at most
`(1 - s)⁻¹ e^{4 d ε} (#κ / γ) ℓ(c)^{1 + d/2} ℓ(c')^{1 + d/2} e^{-ε d(c, c')}`. -/
theorem exists_nonflat_norm_averageOn_inv_balabanCellWeight_apply_le
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {k : ℕ} (hk : 1 ≤ k) {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ γ > 0, ∃ ε > 0, ∃ q₀ : ℕ, ∀ q, q₀ ≤ q →
      ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L 2 q)))
        (U : LatticeLink (ι → ZMod (towerSize L 2 q)) ι → unitary (𝔼 →L[ℂ] 𝔼)),
        IsMultiscaleGeometry L k Ω ∧ layer k Ω 0 = k ∧
        layer k Ω (fun _ ↦ ((L ^ k : ℕ) : ZMod (towerSize L 2 q))) = k - 1 ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧ (∃ l l', U l ≠ U l') ∧
        multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1 ∧
        ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
        ∀ (S : Finset (ι → ZMod (towerSize L 2 q))) (i j : CornerIndex L k Ω S κ),
          ‖(averageOn S L k Ω (cellKernelMatrix L k Ω (gaugeAverageKernel L 2 q F k Ω U)) *
              ((multiscaleOperatorW U (cellKernelMatrix L k Ω (gaugeAverageKernel L 2 q F k Ω U))
                (balabanCellWeight L k Ω a)).submatrix Subtype.val Subtype.val)⁻¹ *
              (averageOn S L k Ω (cellKernelMatrix L k Ω (gaugeAverageKernel L 2 q F k Ω U)))ᴴ :
                Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ) i j‖ ≤
            (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
              Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ) *
              Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2)) *
              Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 2)) *
              Real.exp (-(ε * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L 2 q)))) (L : ℝ) k Ω i.1.1 j.1.1)) := by
  obtain ⟨γ, hγ, ε, hε, q₀, H⟩ :=
    exists_nonflat_isCellAverage_gaugeAverageKernel_and_multiscaleError_lt_one (κ := κ) hL hk
      hμν ha
  have hL1 : 1 ≤ L := by omega
  refine ⟨γ, hγ, ε, hε, q₀, fun q hq ↦ ?_⟩
  obtain ⟨Ω, U, -, hgeom, hl0, hl1, hne, hnc, -, hs, hQ⟩ := H q hq
  refine ⟨Ω, U, hgeom, hl0, hl1, hne, hnc, hs, fun F hF S i j ↦ ?_⟩
  have hq : 1 / (L : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by exact_mod_cast hL1)
  exact norm_averageOn_mul_inv_multiscaleOperatorW_mul_conjTranspose_apply_le hgeom
    (mul_nonneg ha.le (by linarith)) hγ (hQ F hF)
    (fun c ↦ (balabanCellWeight_mem_Icc ha hL1 c).1)
    (fun c ↦ (balabanCellWeight_mem_Icc ha hL1 c).2) S hε.le hs i j

/-- **The entries of the block-spin step at the running couplings decay at a non-flat
background** (NO PRINTED COUNTERPART for the block-spin step): at the geometry and the field of
`exists_nonflat_isCellAverage_gaugeAverageKernel_and_multiscaleError_lt_one` (the plaquette at
the origin not `1`, the field not constant, two layers), for every contour choice `F`, every set
`S` containing the corners of its sites and all corners `i`, `j`,
`‖(D - 1)_{ij}‖ ≤ a (1 - s)⁻¹ e^{4 d ε} (#κ / γ) e^{-ε d(i, j)}` for
`D = penaltySchur (Ω₀ Δ_U Ω₀) (T Q') 1`, `T = CFC.sqrt (diag (a_j ℓ^{-2-d}))`, `Q'` the
contour-transport average in the fundamental representation. -/
theorem exists_nonflat_norm_penaltySchur_balabanCellWeight_sub_one_apply_le
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {k : ℕ} (hk : 1 ≤ k) {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) :
    ∃ γ > 0, ∃ ε > 0, ∃ q₀ : ℕ, ∀ q, q₀ ≤ q →
      ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L 2 q)))
        (U : LatticeLink (ι → ZMod (towerSize L 2 q)) ι → unitary (𝔼 →L[ℂ] 𝔼)),
        IsMultiscaleGeometry L k Ω ∧ layer k Ω 0 = k ∧
        layer k Ω (fun _ ↦ ((L ^ k : ℕ) : ZMod (towerSize L 2 q))) = k - 1 ∧
        plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧ (∃ l l', U l ≠ U l') ∧
        multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1 ∧
        ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
        ∀ (S : Finset (ι → ZMod (towerSize L 2 q))), (∀ x ∈ S, layerCorner L k Ω x ∈ S) →
        ∀ i j : CornerIndex L k Ω S κ,
          ‖(penaltySchur (laplacianOn S U) (CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦
              (balabanCellWeight L k Ω a i.1.1 : ℂ)) *
              averageOn S L k Ω (cellKernelMatrix L k Ω (gaugeAverageKernel L 2 q F k Ω U))) 1 -
              1) i j‖ ≤
            a * ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
              Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ)) *
              Real.exp (-(ε * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L 2 q)))) (L : ℝ) k Ω i.1.1 j.1.1)) := by
  obtain ⟨γ, hγ, ε, hε, q₀, H⟩ :=
    exists_nonflat_isCellAverage_gaugeAverageKernel_and_multiscaleError_lt_one (κ := κ) hL hk
      hμν ha
  refine ⟨γ, hγ, ε, hε, q₀, fun q hq ↦ ?_⟩
  obtain ⟨Ω, U, -, hgeom, hl0, hl1, hne, hnc, -, hs, hQ⟩ := H q hq
  exact ⟨Ω, U, hgeom, hl0, hl1, hne, hnc, hs, fun F hF S hS i j ↦
    norm_penaltySchur_laplacianOn_sqrt_balabanCellWeight_sub_one_apply_le hgeom ha hγ (hQ F hF)
      S hS hε.le hs i j⟩

end Multiscale

end LatticeGauge

/-- info:
'LatticeGauge.exists_ne_of_plaquetteHolonomy_ne_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_ne_of_plaquetteHolonomy_ne_one

/-- info:
'LatticeGauge.Multiscale.exists_nonflat_isCellAverage_gaugeAverageKernel_and_multiscaleError_lt_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_nonflat_isCellAverage_gaugeAverageKernel_and_multiscaleError_lt_one

/-- info:
'LatticeGauge.Multiscale.exists_nonflat_norm_averageOn_inv_balabanCellWeight_apply_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_nonflat_norm_averageOn_inv_balabanCellWeight_apply_le

/-- info:
'LatticeGauge.Multiscale.exists_nonflat_norm_penaltySchur_balabanCellWeight_sub_one_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_nonflat_norm_penaltySchur_balabanCellWeight_sub_one_apply_le
