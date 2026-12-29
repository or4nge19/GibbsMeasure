/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletGaugeDefectHolderSup

/-!
# The transported Hölder bounds of the Ward correction with Dirichlet conditions

T. Bałaban, CMP 99 (1985), 389, (3.128)–(3.133), on `S = Ω₀` with Dirichlet conditions, at every
uniformly averaging frame family of the adjoint representation: the transported Hölder bound of
the adjoint gauge defect `𝒲_Sᴴ = R_S G′_S ((H - Ξ)_S D_S)ᴴ` on `X_q`, and that of the solutions of
`t = s + Θ_S t` (a reduction on the cell-weighted bound of the map `G` of the `1`-forms of `S`, as
`IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_on_sub`).

## Main statements

* `IsUniformAveragingFrame.exists_norm_pathHolonomy_extend_gaugeDefect_on_sub_zpow_le`: `𝒲_Sᴴ`.
* `IsUniformAveragingFrame.exists_norm_pathHolonomy_le_of_eq_add_gaugeDefect_on_sub`: the solutions.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The transported Hölder bound of the adjoint gauge defect with Dirichlet conditions,
`𝒲_Sᴴ = R_S G′_S ((H - Ξ)_S D_S)ᴴ`, on `X_q`, at every uniformly averaging frame family of the
adjoint representation** (the Dirichlet form of
`IsUniformAveragingFrame.exists_norm_pathHolonomy_gaugeDefect_sub_zpow_le`; T. Bałaban, CMP 99
(1985), 389, (3.128)–(3.133), on `Ω₀ = S`): under the premises of
`IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_conjTranspose_zpow_le` and for `β₀ < 1`
there are `C, C_Ξ ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that for every `S` whose complement
is `ϱ₀`-far from `Ω₁` and every `1`-form `a` on the links of `S` of size `A ℓ(y)^q e^{-λ D(y, c₀)}`
(extended by zero), `‖T_w (𝒲_Sᴴ a)(x_w) - (𝒲_Sᴴ a)(x)‖ ≤ (C ε_J + C_Ξ e) A ℓ(x)^{q-1}
(|w| / ℓ(x))^β e^{-λ D(x, c₀)}` for every word `w` from `x` of length at most `ℓ(x)` and every
`0 ≤ β ≤ β₀`. Proof:
`Multiscale.norm_pathHolonomy_extend_gaugeDefect_on_conjTranspose_sub_le_of_cells` with the cell
Hölder bound of `IsUniformAveragingFrame.exists_norm_pathHolonomy_inv_multiscaleOperatorW_sub_le` on
`S`. -/
theorem IsUniformAveragingFrame.exists_norm_pathHolonomy_extend_gaugeDefect_on_sub_zpow_le
    [NeZero L] (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a)
    {r : ℝ} (hr : 0 ≤ r) (q : ℤ) {β₀ : ℝ} (hβ₀ : β₀ < 1) :
    ∃ C CΞ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 ≤ CΞ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      ∀ (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), Ξ.IsHermitian → 0 ≤ e →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 :
              ℝ) ≤ r * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (a' : BondOn S κ → ℂ) (A : ℝ),
      (∀ l : (ι → ZMod (towerSize L N K)) × ι, ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) a' 0) l‖ ≤
        A * layerScale L k Ω l.1 ^ q *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω l.1 c₀))) →
      ∀ (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L k Ω x → ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField (Function.extend
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)
          (multiscaleLandauProjection S L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
            ((multiscaleOperatorOn S L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix
                    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                a'))) 0)
            (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
        euclideanField (Function.extend
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)
          (multiscaleLandauProjection S L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
            ((multiscaleOperatorOn S L k Ω
                (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix
                    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                a'))) 0) x‖ ≤
        (C * εJ + CΞ * e) * A * layerScale L k Ω x ^ (q - 1) *
          ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  classical
  obtain ⟨Cρ, hCρdef⟩ : ∃ Cρ : ℝ, Cρ = 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : B)‖ * ‖(b j : B)‖ :=
    ⟨_, rfl⟩
  have hCρ : 0 ≤ Cρ := by
    rw [hCρdef]
    positivity
  have hρ : ∀ u : unitary B, ‖(selfAdjoint.adjointColour b τ hτ hb u :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : B) - 1‖ := fun u ↦ by
    rw [hCρdef]
    exact selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb u
  obtain ⟨C₇, lam₇, ϱ₇, ε₇, ν₇, hC₇, hlam₇, hε₇, H7⟩ :=
    hΦ.exists_norm_extend_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha
      (q - 1)
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₁, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_dirichletSolution_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨Bc, δ, ϱe, hBc, hδ, HE⟩ :=
    hΦ.exists_norm_inv_multiscaleOperatorW_on_conjTranspose_le_cell ha.le hγ (le_refl a)
  obtain ⟨εF, hεF, BH, δH, ϱF, hBH, hδH, HH⟩ :=
    hΦ.exists_norm_pathHolonomy_inv_multiscaleOperatorW_sub_le ha.le hγ hε₁ hCρ hρ (le_refl a) hβ₀
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀ : ℝ, ϱ₀ = max (max (max (max ϱ₇ ϱ₁) (max ϱ ϱe))
      (max (2 + (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L / δ')
        (max (2 + (2 * (q - 2).natAbs + 16 * Fintype.card ι) * Real.log L / δ) (2 * r * L))))
      (max (2 + (2 * (q - 2).natAbs + 16 * Fintype.card ι) * Real.log L / δH)
        (max ϱF (2 * L))) := ⟨_, rfl⟩
  obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀ : ℝ, lam₀ = min (min lam₇ (min (δ' / 4) (δ / 4))) (δH / 4) :=
    ⟨_, rfl⟩
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1R
  have hϱ₇ϱ₀ : ϱ₇ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans
      (le_max_left _ _)
  have hϱ₁ϱ₀ : ϱ₁ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans
      (le_max_left _ _)
  have hϱϱ₀ : ϱ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans
      (le_max_left _ _)
  have hϱeϱ₀ : ϱe ≤ ϱ₀ := by
    rw [hϱ₀]
    exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans
      (le_max_left _ _)
  have hϱK : 2 + (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L / δ' ≤ ϱ₀ := by
    rw [hϱ₀]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hϱD : 2 + (2 * (q - 2).natAbs + 16 * Fintype.card ι) * Real.log L / δ ≤ ϱ₀ := by
    rw [hϱ₀]
    exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
      (le_max_left _ _)
  have hϱR : 2 * r * L ≤ ϱ₀ := by
    rw [hϱ₀]
    exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
      (le_max_left _ _)
  have hϱH : 2 + (2 * (q - 2).natAbs + 16 * Fintype.card ι) * Real.log L / δH ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hϱF : ϱF ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hϱL : 2 * (L : ℝ) ≤ ϱ₀ := by
    rw [hϱ₀]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hXK0 : 0 ≤ (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L / δ' := by positivity
  have hXD0 : 0 ≤ (2 * (q - 2).natAbs + 16 * Fintype.card ι) * Real.log L / δ := by positivity
  have hXH0 : 0 ≤ (2 * (q - 2).natAbs + 16 * Fintype.card ι) * Real.log L / δH := by positivity
  have hϱ₀1 : 1 < ϱ₀ := by linarith
  have hXK : (2 * (q - 3).natAbs + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ' :=
    (div_le_iff₀ hδ').1 (by linarith)
  have hXD : (2 * (q - 2).natAbs + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δ :=
    (div_le_iff₀ hδ).1 (by linarith)
  have hXH : (2 * (q - 2).natAbs + 16 * Fintype.card ι) * Real.log L ≤ (ϱ₀ - 1) * δH :=
    (div_le_iff₀ hδH).1 (by linarith)
  have hlam₀₇ : lam₀ ≤ lam₇ := by
    rw [hlam₀]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hlam₀K : lam₀ ≤ δ' / 4 := by
    rw [hlam₀]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlam₀D : lam₀ ≤ δ / 4 := by
    rw [hlam₀]
    exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlam₀H : lam₀ ≤ δH / 4 := by
    rw [hlam₀]
    exact min_le_right _ _
  have hlam₀0 : 0 < lam₀ := by
    rw [hlam₀]
    exact lt_min (lt_min hlam₇ (lt_min (by positivity) (by positivity))) (by positivity)
  have hmK : 0 ≤ (δ' / 4 - lam₀) * (ϱ₀ - 1) := mul_nonneg (by linarith) (by linarith)
  have hmD : 0 ≤ (δ / 4 - lam₀) * (ϱ₀ - 1) := mul_nonneg (by linarith) (by linarith)
  have hmH : 0 ≤ (δH / 4 - lam₀) * (ϱ₀ - 1) := mul_nonneg (by linarith) (by linarith)
  have hplK : 0 ≤ ((q - 3).natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hplD : 0 ≤ ((q - 2).natAbs : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hrateK : ((q - 3).natAbs : ℝ) * Real.log L ≤ (δ' - lam₀ - δ' / 4) * (ϱ₀ - 1) := by
    nlinarith only [hXK, hmK, hdl]
  have hsumK : 2 * Fintype.card ι * Real.log L ≤ δ' / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hXK, hplK]
  have hrateD : ((q - 2).natAbs : ℝ) * Real.log L ≤ (δ - lam₀ - δ / 4) * (ϱ₀ - 1) := by
    nlinarith only [hXD, hmD, hdl]
  have hsumD : 2 * Fintype.card ι * Real.log L ≤ δ / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hXD, hplD]
  have hrateDH : ((q - 2).natAbs : ℝ) * Real.log L ≤ (δH - lam₀ - δH / 4) * (ϱ₀ - 1) := by
    nlinarith only [hXH, hmH, hdl]
  have hsumDH : 2 * Fintype.card ι * Real.log L ≤ δH / 4 / 2 * (ϱ₀ - 1) := by
    nlinarith only [hXH, hplD]
  have hS₁ := layerSumConst_nonneg (Fintype.card ι) L (δ' / 4)
  have hS₂ := layerSumConst_nonneg (Fintype.card ι) L (δ / 4)
  have hS₃ := layerSumConst_nonneg (Fintype.card ι) L (δH / 4)
  refine ⟨(1 + C₇) * (B₁ * (L : ℝ) ^ (q - 3).natAbs *
      Real.exp ((2 * lam₀ + δ' / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 4)) *
      (2 * Fintype.card ι * (Fintype.card κ : ℝ) ^ 2 *
        (2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2) * (L : ℝ) ^ (q - 1).natAbs *
        Real.exp ((q - 1).natAbs * (Real.log L / (ϱ₀ - 1)) + lam₀)) *
      ((L : ℝ) ^ (q - 2).natAbs * Real.exp (lam₀ * (1 * L))),
    (BH * (L : ℝ) ^ (q - 2).natAbs * Real.exp ((2 * lam₀ + δH / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δH / 4) +
      C₇ * (Bc * (L : ℝ) ^ (q - 2).natAbs * Real.exp ((2 * lam₀ + δ / 4) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ / 4)) *
        ((L : ℝ) ^ (q - 2).natAbs * Real.exp (lam₀ * (1 * L)))) * √(Fintype.card ι) *
      ((L : ℝ) ^ q.natAbs * Real.exp (lam₀ * (r * L))), lam₀, ϱ₀,
    min (min (min ε₁ ε₇) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1)))) εF, max ν₇ ν₁, by positivity,
    by positivity, hlam₀0, by positivity, fun N K _ k Ω hgeom hkK hM₀ hν hsep S hSΩ o ho ho' F
      hF U ε hε hεε hU εJ hεJ hJ Ξ e hΞh he hΞ lam hlam hlamle c₀ a' A ha' x w hw β hβ hββ₀ ↦ ?_⟩
  have hsep' {t : ℝ} (ht : t ≤ ϱ₀) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hεε' : ε ≤ min (min ε₁ ε₇) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))) :=
    hεε.trans (min_le_left _ _)
  have hεF' : ε ≤ εF := hεε.trans (min_le_right _ _)
  have hεa : ε ≤ ε₁ := hεε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε ≤ ε₇ := hεε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : Cρ * ε ≤ ε₁' :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε'.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεd : C₀ * ε ≤ δ₀ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε'.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hL0 : 0 < L := by omega
  obtain ⟨hMk, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀ (hsep' hϱϱ₀) o ho ho' F hF U ε hε hεa hU
  have hνk : ν₁ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc ν₁ * L ^ k ≤ N * L ^ K :=
          Nat.mul_le_mul ((le_max_right ν₇ ν₁).trans hν) (Nat.pow_le_pow_right hL0 hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he' : plaquetteHolonomy (Pi.single · 1)
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) pl =
        selfAdjoint.adjointColour b τ hτ hb (φ (plaquetteHolonomy (Pi.single · 1) U pl)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ ((selfAdjoint.adjointColour b τ hτ hb).comp φ) _ _).symm
    rw [he']
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ :=
          hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hU pl) hCρ
      _ = Cρ * ε / layerScale L k Ω pl.site ^ 2 := by ring
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) S
    (fun x hx y hy ↦ hϱ₁ϱ₀.trans_lt (hSΩ x hx y hy)) o ho ho'
    (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  have hA : 0 ≤ A := by
    have h1 := (norm_nonneg _).trans (ha' (x, Classical.arbitrary ι))
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1 (mul_pos (zpow_pos (layerScale_pos hL0 x) q)
      (Real.exp_pos _))
  have hΩS : Ω 1 ⊆ S := fun y hy ↦ by
    by_contra h
    have h0 := hSΩ y h y hy
    rw [SimpleGraph.dist_self, Nat.cast_zero] at h0
    linarith
  have hE₀ : 0 ≤ 2 * ‖τ‖ * (∑ c, ‖(b c : B)‖) ^ 2 * (L : ℝ) ^ 2 * εJ := by positivity
  have hK := fun j y ↦ layerScale_mul_norm_torusHessianMatrix_mul_torusDiffMatrix_apply_le b hτ
    hτs hb proj hproj hgeom hϱ₀1.le hsep hεJ (fun l ↦ φ (U l)) hJ j y
  have hW := norm_pathHolonomy_extend_gaugeDefect_on_conjTranspose_sub_le_of_cells hgeom hϱ₀1
    hϱL hsep S (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
    (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a hB₁ hBc hδ hδ' hBH hδH
    (hββ₀.trans hβ₀.le) hG
    (fun c hC J H hH hJc hJH x ↦ HE N K k Ω hgeom hkK hM₀ ϱ₀ hϱeϱ₀ hϱϱ₀ hsep o ho ho' F hF U ε
      hε hεa hU (cellWeight L k Ω a) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) S c hC J H hH hJc hJH x)
    (fun x w hw c hC J H hH hJc hJH ↦ HH N K k Ω hgeom hkK hM₀ ϱ₀ hϱF hϱϱ₀ hsep o ho ho' F hF U
      ε hε hεF' hU (cellWeight L k Ω a) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) S hΩS c hC J H hH hJc
      hJH x w hw β hβ hββ₀)
    (torusHessianMatrix b τ (fun l ↦ φ (U l))) Ξ hΞh hE₀ he hr hϱR hK hΞ q hlam hlamle hC₇
    hrateK hsumK hrateD hsumD hrateDH hsumDH c₀
    (fun t A' ht y μ ↦ (H7 N K k Ω hgeom hkK hM₀ ((le_max_left ν₇ ν₁).trans hν) (hsep' hϱ₇ϱ₀) S
      (fun x hx y hy ↦ hϱ₇ϱ₀.trans_lt (hSΩ x hx y hy)) o ho ho' F hF U ε hε hεb hU lam hlam
      (hlamle.trans hlam₀₇) c₀ t A' ht y).2 μ) a' hA ha' x w hw
  refine hW.trans_eq ?_
  ring
/-- **The transported Hölder bound of the a priori solution of `t = s + Θ_S t` with Dirichlet
conditions** (the form of
`IsUniformAveragingFrame.exists_norm_pathHolonomy_le_of_eq_add_gaugeDefect_sub_sub` on a domain `S`;
T. Bałaban, CMP 99 (1985), 389, (3.128)–(3.133), on `Ω₀ = S`; REDUCTION on the cell-weighted
bound of `G`, as
`IsUniformAveragingFrame.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_on_sub`, whose
constants `C₁, …, C₄Ξ` it keeps): for `β₀ < 1` there are `C₆, C₆Ξ ≥ 0` such that, if `θ ≤ 1/2` and
the transported differences of the source along the words `w` of length at most `ℓ(y)` are at most
`A₁ ℓ(y)^p (|w| / ℓ(y))^β e^{-r₀ D(y, c₀)}`, `0 ≤ β ≤ β₀`, then those of `t` are at most
`(A₁ + (C₆ ε_J + C₆Ξ e) (C₃ + e^{2 r₀ d} C_G (C₄ ε_J + C₄Ξ e)) 2 A) ℓ(y)^p (|w| / ℓ(y))^β
e^{-r₀ D(y, c₀)}`. Proof: `t - s = 𝒲_Sᴴ (A_S t - G 𝒲_S t)`
(`Multiscale.norm_map_euclideanField_sub_le_of_eq_add_extend_sub`), the values of `A_S t` and
`G 𝒲_S t` in `X_{p+1}` and
`IsUniformAveragingFrame.exists_norm_pathHolonomy_extend_gaugeDefect_on_sub_zpow_le` at `p + 1`. -/
theorem IsUniformAveragingFrame.exists_norm_pathHolonomy_le_of_eq_add_gaugeDefect_on_sub
    [NeZero L] (b : Module.Basis κ ℝ (selfAdjoint B)) {τ : B →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : B) * b a') = if a = a' then 1 else 0) (proj : B →L[ℂ] B)
    (hproj : ∀ x y z : B, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    {φ : G →* unitary B} {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ (selfAdjoint.adjointColour b τ hτ hb) a γ ε₁ ϱ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a)
    {r : ℝ} (hr : 0 ≤ r) (p : ℤ) {β₀ : ℝ} (hβ₀ : β₀ < 1) :
    ∃ C₁ C₁Ξ C₂ C₂Ξ C₃ C₄ C₄Ξ C₆ C₆Ξ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₁Ξ ∧ 0 ≤ C₂ ∧
      0 ≤ C₂Ξ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ 0 ≤ C₄Ξ ∧ 0 ≤ C₆ ∧ 0 ≤ C₆Ξ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (fun l ↦ φ (U l)) l‖ ≤ εJ / layerScale L k Ω l.site ^ 3) →
      ∀ (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) (e : ℝ), Ξ.IsHermitian → 0 ≤ e →
      (∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 :
              ℝ) ≤ r * layerScale L k Ω x.1}, ‖euclideanField v y.1‖) →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (Tm : Matrix (BondOn S κ) (BondOn S κ) ℂ) (CG r₀ : ℝ),
      0 ≤ CG → 0 ≤ r₀ → r₀ ≤ lam₀ →
      (∀ (f : BondOn S κ → ℂ) (B' r₁ : ℝ), r₀ ≤ r₁ →
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) f 0) (z, ν)‖ ≤
            B' * layerScale L k Ω z ^ (p - 1) *
              Real.exp (-(r₁ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω z) c₀))) →
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι), ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) (Tm *ᵥ f) 0)
            (x, ν)‖ ≤
            CG * B' * layerScale L k Ω x ^ (p - 1 + 2) *
              Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) c₀))) →
      (C₁ * εJ + C₁Ξ * e) *
          (1 + (C₂ * εJ + C₂Ξ * e) * (Real.exp ((r₀ + r₀) * Fintype.card ι) * CG)) ≤ 1 / 2 →
      ∀ (t s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      t = s + Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)
        (multiscaleLandauProjection S L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
            ((multiscaleOperatorOn S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *ᵥ
                  ((multiscaleOperatorOn S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ t y.1))))) -
          multiscaleLandauProjection S L k Ω
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
            ((multiscaleOperatorOn S L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
              (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                  (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                  (Subtype.val : BondOn S κ → _)
                  (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
                (Tm *ᵥ (((torusHessianMatrix b τ (fun l ↦ φ (U l)) - Ξ).submatrix
                    (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
                  (torusDiffMatrix
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))).submatrix
                    (Subtype.val : BondOn S κ → _)
                    (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _)) *ᵥ
                  ((multiscaleOperatorOn S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a)⁻¹ *ᵥ
                    (multiscaleLandauProjection S L k Ω
                      (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l)))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a *ᵥ
                      fun y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦
                        t y.1)))))))
          0 →
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (A₁ β : ℝ), 0 ≤ β → β ≤ β₀ →
      (∀ (y : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L k Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) y w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField s (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y w)) -
          euclideanField s y‖ ≤
        A₁ * layerScale L k Ω y ^ p * ((w.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ (y : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L k Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (φ (U l))) y w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) y w)) -
          euclideanField t y‖ ≤
        (A₁ + (C₆ * εJ + C₆Ξ * e) * ((C₃ + Real.exp ((r₀ + r₀) * Fintype.card ι) * CG *
          (C₄ * εJ + C₄Ξ * e)) * (2 * A))) *
          layerScale L k Ω y ^ p * ((w.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(r₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀)) := by
  classical
  obtain ⟨C₁, C₁Ξ, C₂, C₂Ξ, C₃, C₄, C₄Ξ, lam₁, ϱ₁, ε₂₁, ν₁, hC₁, hC₁Ξ, hC₂, hC₂Ξ, hC₃, hC₄, hC₄Ξ,
      hlam₁, hε₂₁, H1⟩ :=
    hΦ.exists_norm_wardCorrection_le_of_eq_add_gaugeDefect_on_sub b hτ hτs hb proj hproj hγ hε₁
      hC₀ hL ha hr p
  obtain ⟨C₆, C₆Ξ, lam₂, ϱ₂, ε₂₂, ν₂, hC₆, hC₆Ξ, hlam₂, hε₂₂, H2⟩ :=
    hΦ.exists_norm_pathHolonomy_extend_gaugeDefect_on_sub_zpow_le b hτ hτs hb proj hproj hγ hε₁
      hC₀ hL ha hr (p + 1) hβ₀
  refine ⟨C₁, C₁Ξ, C₂, C₂Ξ, C₃, C₄, C₄Ξ, C₆, C₆Ξ, min lam₁ lam₂, max ϱ₁ ϱ₂, min ε₂₁ ε₂₂,
    max ν₁ ν₂, hC₁, hC₁Ξ, hC₂, hC₂Ξ, hC₃, hC₄, hC₄Ξ, hC₆, hC₆Ξ, lt_min hlam₁ hlam₂,
    lt_min hε₂₁ hε₂₂, fun N K _ k Ω hgeom hkK hM₀ hν hsep S hSΩ o ho ho' F hF U ε hε hεε hU εJ
      hεJ hJ Ξ e hΞh he hΞ c₀ Tm CG r₀ hCG hr₀ hr₀l hT hθ t s A hts hs A₁ β hβ hββ₀ hH y w hw ↦
      ?_⟩
  have hsep' {r' : ℝ} (hr' : r' ≤ max ϱ₁ ϱ₂) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr' (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have key := H1 N K k Ω hgeom hkK hM₀ ((le_max_left _ _).trans hν) (hsep' (le_max_left _ _)) S
    (fun x hx y hy ↦ (le_max_left ϱ₁ ϱ₂).trans_lt (hSΩ x hx y hy)) o ho ho' F hF U ε hε
    (hεε.trans (min_le_left _ _)) hU εJ hεJ hJ Ξ e hΞh he hΞ c₀ Tm CG r₀ hCG hr₀
    (hr₀l.trans (min_le_left _ _)) hT hθ t s A hts hs
  have hab := fun l : (ι → ZMod (towerSize L N K)) × ι ↦
    norm_euclideanField_extend_sub_le_add
      (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) _ _ l
      (key.2 l.1 l.2).1 (key.2 l.1 l.2).2
  have h2 := H2 N K k Ω hgeom hkK hM₀ ((le_max_right _ _).trans hν) (hsep' (le_max_right _ _)) S
    (fun x hx y hy ↦ (le_max_right ϱ₁ ϱ₂).trans_lt (hSΩ x hx y hy)) o ho ho' F hF U ε hε
    (hεε.trans (min_le_right _ _)) hU εJ hεJ hJ Ξ e hΞh he hΞ r₀ hr₀
    (hr₀l.trans (min_le_right _ _)) c₀ _ _ hab y w hw β hβ hββ₀
  rw [show p + 1 - 1 = p by ring] at h2
  exact (norm_map_euclideanField_sub_le_of_eq_add_extend_sub _ _ _ _ _ _ t s hts _ _ _).trans
    ((add_le_add (hH y w hw) h2).trans_eq (by ring))

end LatticeGauge

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_extend_gaugeDefect_on_sub_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_extend_gaugeDefect_on_sub_zpow_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_le_of_eq_add_gaugeDefect_on_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_le_of_eq_add_gaugeDefect_on_sub
