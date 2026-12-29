/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementRegroup
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowCovariantHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowCovarianceCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledLineCovariance

/-!
# Transported Hölder bounds of the gauge directions and of `G₀` at a source on one cell

T. Bałaban, CMP 99 (1985), 389, (3.43) (p. 398), for the terms of the print's `G` (below (3.122),
p. 420) written through `G₀` (`MultiscaleGaugeComplementHolder`).

* `exists_norm_pathHolonomy_smul_covariantDiff_inv_landau_sub_le_of_plaquette`: the transported
  Hölder bound of the cut gauge directions `ζ (P t)_μ` at every site field `t` of `Y_p`, for a
  uniformly averaging frame: the first entry of (3.43) read at the projected source `ℛ t`, with a
  constant that depends on `β` and the rate `λ` only (the carrier's kernel: the `example` after it).
* `codiff_holder_bound_eq_mul`: the bound of
  `IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_inv_codiff_add_le_local_of_rows` is the
  bound `H` of the source times its value at `H = 1` (it is linear in `H`).
* `exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_codiff_sub_le`: the second entry of (3.43)
  for the operator `T = G⁻¹(Qb) + Δ'` on the bonds (the operator of `G₀`, p. 421, read on the
  bonds), on a source on one cell, with a constant that depends on `β` only, for a uniformly
  averaging frame and rows in `IsLevelBondRows` at small plaquettes; the carrier's averages are an
  instance (the `example` after it).

The readings against the print (domain, hypotheses on the background, averages) are those
of `MultiscaleGaugeComplementHolder` (AGAINST THE PRINT there).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The bound of the second entry is linear in the bound of the source**: with
`F_E = A (d H)`, `U₁ = 2 (B_s H + P₁ F_E)` and `F' = F_E + P₂ U₁ + P₃ U₁` (the constants of
`IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_inv_codiff_add_le_local_of_rows`, which
are linear in the bound `H` of the source), the bound
`((Q₁ (U₁ L) + Q₂ H + 6 (F' L)) + 2 (U₁ L)) Z ℓ w (E₁ E₂)` is its value at `H = 1`, times `E₁`,
times `H Z ℓ w E₂`. -/
theorem codiff_holder_bound_eq_mul (Q₁ Q₂ L Bs P₁ A d P₂ P₃ H Z ℓ w E₁ E₂ : ℝ) :
    (((Q₁ * (2 * (Bs * H + P₁ * (A * (d * H))) * L) + Q₂ * H) +
        6 * ((A * (d * H) + P₂ * (2 * (Bs * H + P₁ * (A * (d * H)))) +
          P₃ * (2 * (Bs * H + P₁ * (A * (d * H))))) * L)) +
        2 * (2 * (Bs * H + P₁ * (A * (d * H))) * L)) * Z * ℓ * w * (E₁ * E₂) =
      (((Q₁ * (2 * (Bs * 1 + P₁ * (A * (d * 1))) * L) + Q₂ * 1) +
        6 * ((A * (d * 1) + P₂ * (2 * (Bs * 1 + P₁ * (A * (d * 1)))) +
          P₃ * (2 * (Bs * 1 + P₁ * (A * (d * 1))))) * L)) +
        2 * (2 * (Bs * 1 + P₁ * (A * (d * 1))) * L)) * E₁ * H * Z * ℓ * w * E₂ := by
  ring

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The transported Hölder bound of the cut gauge directions `D G′ ℛ t` for a uniformly averaging
frame, every premise discharged**: for `Φ` uniformly averaging at `Ad`, `L ≥ 2`, `a > 0`, an
observation radius `R` and an integer `p` there are a constant `C(β, λ)` depending on `β` and the
rate `λ` only, a rate `λ₀ > 0`, a separation `ϱ₀`, a smallness `ε_* > 0` and a base `ν₀`, bound
before `N`, `K`, `k`, `Ω`, `ϱ`, the order, the contour choice and `W`, such that on every multiscale
geometry of depth `k ≤ K` of the tower torus with `N ≥ ν₀`, separated by `ϱ ≥ ϱ₀`, at every
background `W` with `‖W(∂p) - 1‖ ≤ ε_* ℓ(p)⁻²`, with `Q'` the kernel of `Φ`, `D` the covariant
differences at `Ad W`, `ℛ` the Landau projection and `P = D G′ ℛ`: for every rate `0 ≤ λ ≤ λ₀`,
corner `c₀` and site field `t` with `‖t(z)‖ ≤ A ℓ(z)^p e^{-λ D(z, c₀)}`, every `0 ≤ β < 1`,
observation site `y`, cutoff `ζ` (`|ζ| ≤ Z`, support within `R ℓ(y)` of `y`, Hölder constant `Z_β`
at the scale `ℓ(y)`), site `x`, word `w` and direction `μ`, `‖T_w (ζ (P t)_μ)(x_w) - (ζ (P t)_μ)(x)‖
≤ C(β, λ) (Z_β + Z) ℓ(y)^{1-β} |w|^β A ℓ(y)^p e^{-λ D(y, c₀)}` (T. Bałaban, CMP 99 (1985), 389,
(3.43), p. 398, with the source spread over all cells at the weight of `Y_p`). Proof:
`exists_norm_pathHolonomy_smul_covariantDiff_inv_projection_sub_le_zpow` at `Ad W` and the kernel of
`Φ`, its averaging premises the fields of `hΦ`, the bound of `1 - ℛ` on `Y_p` from
`IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le`. -/
theorem exists_norm_pathHolonomy_smul_covariantDiff_inv_landau_sub_le_of_plaquette [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (R : ℕ) (p : ℤ) :
    ∃ Cf : ℝ → ℝ → ℝ, ∃ lam₀ ϱ₀ εs : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < εs ∧
      ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          εs / layerScale L k Ω pl.site ^ 2) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (t : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) (A' : ℝ),
        (∀ q, ‖euclideanField (fun q' : (ι → ZMod (towerSize L N K)) × κ ↦ t ⟨q', mem_univ _⟩)
          q‖ ≤ A' * layerScale L k Ω q ^ p * Real.exp (-(lam * layerDist
            (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω q c₀))) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (μ : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (P *ᵥ t)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ)) -
          ζ x • euclideanField (P *ᵥ t) (x, μ)‖ ≤
        Cf β lam * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist
            (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  obtain ⟨Cρ, hCρ, hρ⟩ : ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ u : unitary A,
      ‖(𝒜 u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : A) - 1‖ :=
    ⟨_, by positivity, selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b
      (fun x y ↦ congrArg Complex.re (htr x y)) hb⟩
  obtain ⟨B, δ', ϱA, δ₀, εA, νA, ε₀, hε₀, C, hC, hB, hδ', hδ₀, hεA, HA⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_projection_sub_le_zpow (ι := ι) (κ := κ) hL
      ha hγ R
  obtain ⟨CP, lamP, ϱP, εP, νP, hCP, hlamP, hεP, HP⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ hC₀ hCρ hρ hL ha p
  have hLsq : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  obtain ⟨εs, εr, hεs, hεr0, hεr, hεa₁, hεP₁, hεA₁, hε₀₁, hδ₁⟩ : ∃ εs εr : ℝ, 0 < εs ∧
      0 ≤ εr ∧ Cρ * εs ≤ εr ∧ εs ≤ ε₁ ∧ εs ≤ εP ∧ εr ≤ εA ∧ (L : ℝ) ^ 2 * εr ≤ ε₀ ∧
      C₀ * εs ≤ δ₀ := by
    set m : ℝ := min (min ε₁ εP) (min (εA / (Cρ + 1)) (min (ε₀ / ((L : ℝ) ^ 2 * (Cρ + 1)))
      (δ₀ / (C₀ + 1)))) with hm
    have hm0 : 0 < m := lt_min (lt_min hε₁ hεP) (lt_min (div_pos hεA (by linarith))
      (lt_min (div_pos hε₀ (by positivity)) (div_pos hδ₀ (by linarith))))
    have hm1 : m ≤ εA / (Cρ + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have hm2 : m ≤ ε₀ / ((L : ℝ) ^ 2 * (Cρ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm3 : m ≤ δ₀ / (C₀ + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hCm : Cρ * m ≤ (Cρ + 1) * m := mul_le_mul_of_nonneg_right (by linarith) hm0.le
    refine ⟨m, Cρ * m, hm0, by positivity, le_rfl, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_, ?_, ?_⟩
    · exact hCm.trans ((le_div_iff₀' (by linarith)).1 hm1)
    · calc (L : ℝ) ^ 2 * (Cρ * m) ≤ (L : ℝ) ^ 2 * (Cρ + 1) * m := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hCm hLsq.le
        _ ≤ ε₀ := (le_div_iff₀' (by positivity)).1 hm2
    · calc C₀ * m ≤ (C₀ + 1) * m := mul_le_mul_of_nonneg_right (by linarith) hm0.le
        _ ≤ δ₀ := (le_div_iff₀' (by linarith)).1 hm3
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ p.natAbs := Nat.cast_nonneg _
  obtain ⟨ϱ₀, hϱ₀A, hϱ₀P, hϱ₀a, hϱ₀r, hϱ₀1, hϱ₀rate⟩ : ∃ ϱ₀ : ℝ, ϱA ≤ ϱ₀ ∧ ϱP ≤ ϱ₀ ∧ ϱ₁ ≤ ϱ₀ ∧
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ₀ ∧
      1 ≤ ϱ₀ ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
        ((p.natAbs : ℝ) + 2 * Fintype.card ι) * Real.log L ≤ δ' / 4 * (ϱ - 1) := by
    have hX : 0 ≤ ((p.natAbs : ℝ) + 2 * Fintype.card ι) * Real.log L / (δ' / 4) := by
      positivity
    refine ⟨max (max (max ϱA ϱP) (max ϱ₁
        (2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L)))
        (1 + ((p.natAbs : ℝ) + 2 * Fintype.card ι) * Real.log L / (δ' / 4)),
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      le_trans (by linarith) (le_max_right _ _), fun ϱ hϱ ↦ ?_⟩
    have h1 : ((p.natAbs : ℝ) + 2 * Fintype.card ι) * Real.log L / (δ' / 4) ≤ ϱ - 1 := by
      have := (le_max_right _ _).trans hϱ
      linarith
    rw [div_le_iff₀ (by positivity)] at h1
    exact h1.trans_eq (mul_comm _ _)
  refine ⟨fun β lam ↦
      ((32 / (1 - β) * ((1 + a * B) +
          2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * εr)) * (B * L) +
          (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * εr)) +
            Fintype.card ι * (C * ((L : ℝ) ^ 2 * εr) ^ 2) +
            3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * εr)) ^ 2) * (B * (L : ℝ) ^ 2)) +
        2 * (C * ((L : ℝ) ^ 2 * εr)) * (B * L) +
        ((C * ((L : ℝ) ^ 2 * εr)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β)) +
            6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * εr)) +
          (Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι) *
            ((L : ℝ) ^ 2 * εr + 12 * (C * ((L : ℝ) ^ 2 * εr)) ^ 2))) * (B * (L : ℝ) ^ 2)) +
        2 * (B * L)) *
      (Real.exp (δ' * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
        L + 2 * Fintype.card ι)) * Real.exp (δ' * Fintype.card ι)) *
      ((L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + δ' / 2) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ' / 2) * (1 + CP)),
    min lamP (δ' / 4), ϱ₀, εs, max (max νA νP) M₀, lt_min hlamP (by positivity), hεs,
    fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep o ho ho' F hF W hW Q' hQ' D hD Rℓ hRℓ P hP lam hlam hlamle
        c₀ t A' ht
      β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ μ x w ↦ ?_⟩
  subst hQ' hD hRℓ hP
  have hsep' {r : ℝ} (hr : r ≤ ϱ) := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hM₀L : M₀ ≤ L * N :=
    ((le_max_right _ _).trans hN).trans (le_mul_of_one_le_left (Nat.zero_le N) (by omega))
  obtain ⟨hM, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀L (hsep' (hϱ₀a.trans hϱ)) o ho ho' F hF W εs hεs.le
    hεa₁ hW
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          εr / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ 𝒜 (W l)) pl =
        𝒜 (plaquetteHolonomy (Pi.single · 1) W pl) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ 𝒜 _ _).symm
    rw [he]
    calc _ ≤ Cρ * ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ := hρ _
      _ ≤ Cρ * (εs / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hW pl) hCρ
      _ = Cρ * εs / layerScale L k Ω pl.site ^ 2 := by ring
      _ ≤ εr / layerScale L k Ω pl.site ^ 2 :=
          div_le_div_of_nonneg_right hεr (sq_nonneg _)
  have hνk : νA * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc νA * L ^ k ≤ N * L ^ K :=
          Nat.mul_le_mul ((le_max_left _ _).trans ((le_max_left _ _).trans hN))
            (Nat.pow_le_pow_right (NeZero.pos L) hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hϱ1 : 0 ≤ ϱ - 1 := by linarith
  have hR1 := hϱ₀rate ϱ hϱ
  have hlam4 : lam ≤ δ' / 4 := hlamle.trans (min_le_right _ _)
  have hrate1 : (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - δ' / 2) * (ϱ - 1) :=
    calc (p.natAbs : ℝ) * Real.log L ≤ ((p.natAbs : ℝ) + 2 * Fintype.card ι) * Real.log L :=
          mul_le_mul_of_nonneg_right (by linarith) hlog
      _ ≤ δ' / 4 * (ϱ - 1) := hR1
      _ ≤ (δ' - lam - δ' / 2) * (ϱ - 1) := mul_le_mul_of_nonneg_right (by linarith) hϱ1
  have hrate2 : 2 * Fintype.card ι * Real.log L ≤ δ' / 2 / 2 * (ϱ - 1) :=
    calc 2 * (Fintype.card ι : ℝ) * Real.log L ≤
          ((p.natAbs : ℝ) + 2 * Fintype.card ι) * Real.log L := by
          nlinarith [mul_nonneg hp0 hlog]
      _ ≤ δ' / 4 * (ϱ - 1) := hR1
      _ = δ' / 2 / 2 * (ϱ - 1) := by ring
  have hA' : 0 ≤ A' := by
    have h1 := (norm_nonneg _).trans (ht 0)
    rw [mul_assoc] at h1
    exact nonneg_of_mul_nonneg_left h1
      (mul_pos (zpow_pos (layerScale_pos (NeZero.pos L) 0) p) (Real.exp_pos _))
  have key := HA (towerSize L N K) k Ω ϱ hgeom hνk (hϱ₀A.trans hϱ) (hϱ₀r.trans hϱ) hsep
    o ho ho' (fun l ↦ 𝒜 (W l)) (fun c z ↦ Φ N K F W (layer k Ω c) z) _ hM
    (mul_nonneg hC₀ hεs.le) hδ₁ hQ εr hεr0 hεA₁ hε₀₁ hUρ p lam
    (δ' / 2) hlam (by positivity) hrate1 hrate2 c₀
    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ Φ N K F W (layer k Ω c) z)) a) CP hCP
    (fun t' A'' ht' q ↦ (HP N K k Ω hgeom hkK hM₀L
      ((le_max_right _ _).trans ((le_max_left _ _).trans hN)) (hsep' (hϱ₀P.trans hϱ)) o ho ho' F hF
          W
      εs hεs.le hεP₁ hW lam hlam
      (hlamle.trans (min_le_left _ _)) c₀ t' A'' ht' q).1)
    (fun q ↦ t ⟨q, mem_univ _⟩) A' hA' ht β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ μ x w
  have e : ∀ X E Lp e2 S c A'' Zs l v lp D' : ℝ,
      X * Zs * l * v * E * (Lp * e2 * S * (c * A'') * lp * D') =
        X * E * (Lp * e2 * S * c) * Zs * l * v * (A'' * lp * D') :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ by ring
  exact key.trans_eq (e _ _ _ _ _ _ _ _ _ _ _ _)

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of
    `exists_norm_pathHolonomy_smul_covariantDiff_inv_landau_sub_le_of_plaquette`. -/
example [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (R : ℕ) (p : ℤ) :
    ∃ Cf : ℝ → ℝ → ℝ, ∃ lam₀ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < lam₀ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω pl.site ^ 2) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (t : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) (A' : ℝ),
        (∀ q, ‖euclideanField (fun q' : (ι → ZMod (towerSize L N K)) × κ ↦ t ⟨q', mem_univ _⟩)
          q‖ ≤ A' * layerScale L k Ω q ^ p * Real.exp (-(lam * layerDist
            (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω q c₀))) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (μ : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (P *ᵥ t)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ)) -
          ζ x • euclideanField (P *ᵥ t) (x, μ)‖ ≤
        Cf β lam * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist
            (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨Cf, lam₀, ϱ₀, εs, ν₀, hlam₀, hεs, H⟩ :=
      exists_norm_pathHolonomy_smul_covariantDiff_inv_landau_sub_le_of_plaquette b τ
    htr hb hL ha hΦ hγ hε₁ hC R p
  exact ⟨Cf, lam₀, ϱ₀, εs, ν₀, hlam₀, hεs, fun N K _ hN k Ω hkK hgeom ϱ hϱ hsep W hW ↦
    H N K hN k Ω hkK hgeom ϱ hϱ hsep univ.toList (nodup_toList _)
        (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily W hW⟩

/-- **The transported Hölder bound of a cut component of `T⁻¹ ∇_U* J` for a uniformly averaging
frame and rows in the class**: for `Φ` uniformly averaging at `Ad`, `L ≥ 2`, `a > 0`, an
observation radius `R`, a row radius `R_q` and `K_Q ≥ 0` there are `C(β)`, `δ₀ > 0`, `ε_* > 0`,
`ϱ_*`, `q₀ > 0` and `ν_*` such that on every multiscale geometry `(k, Ω)` of the tower torus with
`k ≤ K`, `N ≥ ν_*`, separated at `ϱ ≥ ϱ_*`, at every background `W` with
`‖W(∂p) - 1‖ ≤ ε_* ℓ(p)⁻²`, for every order, contour choice and `Qb` in `IsLevelBondRows` at the
kernel of `Φ`, `R_q`, `|q| ≤ q₀` and `K_Q`: `T = G⁻¹(Qb) + Δ'` (`Δ'` the local part
`hessianCurlDefect`, (3.10) of T. Bałaban, CMP 99 (1985), 389) is invertible, and for every corner
`c`, source `J` on the bonds based in the cell of `c` with colour vectors of norm at most `H`,
`u = T⁻¹ ∇_U* J`, `0 ≤ β < 1`, observation site `y`, cutoff `ζ` (`|ζ| ≤ Z`, support within
`R ℓ(y)` of `y`, Hölder constant `Z_β` at the scale `ℓ(y)`), direction `ν'`, site `x` and word `w`:
`‖T_w (ζ u_ν')(x_w) - (ζ u_ν')(x)‖ ≤ C(β) H (Z_β + Z) ℓ(y)^{1-β} |w|^β e^{-δ₀ D(r(y), c)}`.
Proof: `IsUniformAveragingFrame.exists_norm_pathHolonomy_smul_inv_codiff_add_le_local_of_rows`
with the rows at the comparison parameter `q₀` of `exists_pos_rowsBudget_smallness`
(`IsLevelBondRows.mono`), `Δ'` Hermitian with its sup form
(`norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette`), and the linearity in `H`
(`codiff_holder_bound_eq_mul`). -/
theorem exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_codiff_sub_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀) (R Rq : ℕ) {KQ : ℝ}
    (hKQ : 0 ≤ KQ) :
    ∃ Cβ : ℝ → ℝ, ∃ δ₀ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          εs / layerScale L k Ω p.site ^ 2) →
    ∀ q : ℝ, |q| ≤ q₀ →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a Rq q KQ Qb →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x))
          Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        let u : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun q ↦ (T⁻¹ *ᵥ
          (((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
              (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
            if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
              Matrix _ _ ℂ).submatrix id (Subtype.val : BondOn (univ : Finset
                (ι → ZMod (towerSize L N K))) κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))ᴴ *ᵥ
            J)) ⟨q, Or.inl (mem_univ _)⟩
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (fun s ↦ u ((s.1, ν'), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
          ζ x • euclideanField (fun s ↦ u ((s.1, ν'), s.2)) x‖ ≤
        Cβ β * H * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
  have hL2 : 2 ≤ L := by omega
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  have hR2 : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  obtain ⟨Cρ, hCρ, hρ⟩ : ∃ Cρ : ℝ, 0 ≤ Cρ ∧ ∀ u : unitary A,
      ‖(𝒜 u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ Cρ * ‖(u : A) - 1‖ :=
    ⟨_, by positivity, selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b
      (fun x y ↦ congrArg Complex.re (htr x y)) hb⟩
  obtain ⟨K₃, c_p, δ, c_g, c_K, lam, lamK, ϱK, εK, ε₀, C, B_s, δ_s, ν₀, hK₃, hcp, hδ, hcg, hcK,
    hlam, hlamK, hϱK1, hεK, hε₀, -, -, hδs, HC⟩ :=
    hΦ.exists_norm_pathHolonomy_smul_inv_codiff_add_le_local_of_rows hγ hε₁ hC₀ hCρ
      hρ hL2 ha R
  obtain ⟨ν, ϱν, hν, hνl, hνK, -, Hν⟩ := exists_rate_forall_log_div_sub_one_le hd hL1 hlam hlamK
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  obtain ⟨cΔ, hcΔ⟩ : ∃ cΔ : ℝ, cΔ = 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      (1 + (L : ℝ) ^ 2) * (Fintype.card κ * (Fintype.card ι * (Real.exp 1 *
        4 ^ Fintype.card ι * 2 ^ Fintype.card ι))) := ⟨_, rfl⟩
  have hcΔ0 : 0 ≤ cΔ := by
    rw [hcΔ]
    positivity
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ, Γ = L * √(Fintype.card κ) * Real.exp (2 * ν *
      (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
      layerSumConst (Fintype.card ι) L ν := ⟨_, rfl⟩
  have hΓ0 : 0 ≤ Γ := by
    rw [hΓ]
    positivity
  obtain ⟨q₂, ε₃, B₀, hq₂, -, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * (((Rq : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) hΓ0 (inv_pos.2 hK₃) hcΔ0 le_rfl one_pos
  obtain ⟨εB, hεB⟩ : ∃ εB : ℝ,
      εB = min εK (min ε₃ (ε₀ / ((L : ℝ) ^ 2 * Cρ + 1))) := ⟨_, rfl⟩
  have hεB0 : 0 < εB := by
    rw [hεB]
    exact lt_min hεK (lt_min hε₃ (div_pos hε₀ (by positivity)))
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := K₃⁻¹ / 4) (ε₀ := εB) (e₀ := cΔ * εB) (β := 4 * Fintype.card ι * (L : ℝ) ^ 2)
    (C := Cρ) (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * (((Rq : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν (div_pos (inv_pos.2 hK₃) four_pos) hεB0.le
    (mul_nonneg hcΔ0 hεB0.le) (by positivity) hCρ (by positivity) (by positivity)
    (by positivity) (by positivity) hκν
  obtain ⟨μ, hμ_def⟩ : ∃ μ : ℝ, μ = min t (min (δ / 8) (min (ν / 2) (4 * δ_s))) := ⟨_, rfl⟩
  have hμ : 0 < μ := by
    rw [hμ_def]
    exact lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (by positivity)))
  have hμt : μ ≤ t := by
    rw [hμ_def]
    exact min_le_left _ _
  have hμδ : μ ≤ δ / 8 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hμν : μ ≤ ν / 2 := by
    rw [hμ_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμs : μ ≤ 4 * δ_s := by
    rw [hμ_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ϱs, hϱs⟩ : ∃ ϱs : ℝ, ϱs = max (max (max ϱK ϱν)
      (max (2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L) (4 * L)))
      (max (max (2 * ((Rq : ℝ) + 1) * L)
        (2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L))
        (1 + 16 * Fintype.card ι * Real.log L / μ)) := ⟨_, rfl⟩
  have hϱm := hϱs.ge
  simp only [max_le_iff] at hϱm
  obtain ⟨⟨⟨hϱKs, hϱνs⟩, hϱRs2, hϱ4s⟩, ⟨hϱRqs, hϱRs⟩, hϱμs⟩ := hϱm
  have hϱ1s : 1 < ϱs := hϱK1.trans_le hϱKs
  obtain ⟨hrl, hrc⟩ := Hν ϱs hϱνs
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμs
  have hκμ4 := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  obtain ⟨X₄, hX₄⟩ : ∃ X₄ : ℝ, X₄ = c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) *
      (Fintype.card ι * (L : ℝ) ^ 2 * Cρ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
        Fintype.card κ * (√(Fintype.card κ) * (L : ℝ) ^ 2 * cΔ) * L *
          Real.exp (Real.log L / (ϱs - 1) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
            2 * Fintype.card ι)) *
          Real.exp (μ / 4 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
            2 * Fintype.card ι))) := ⟨_, rfl⟩
  have hX₄0 : 0 ≤ X₄ := by
    rw [hX₄]
    positivity
  obtain ⟨εs, hεs⟩ : ∃ εs : ℝ, εs = min εB (1 / (2 * (X₄ + 1))) := ⟨_, rfl⟩
  have hεs0 : 0 < εs := by
    rw [hεs]
    exact lt_min hεB0 (by positivity)
  have hεsB : εs ≤ εB := by
    rw [hεs]
    exact min_le_left _ _
  have hεs4 : εs ≤ 1 / (2 * (X₄ + 1)) := by
    rw [hεs]
    exact min_le_right _ _
  have hεsK : εs ≤ εK := hεsB.trans (by
    rw [hεB]
    exact min_le_left _ _)
  have hεs3 : εs ≤ ε₃ := hεsB.trans (by
    rw [hεB]
    exact (min_le_right _ _).trans (min_le_left _ _))
  have hεs0' : εs ≤ ε₀ / ((L : ℝ) ^ 2 * Cρ + 1) := hεsB.trans (by
    rw [hεB]
    exact (min_le_right _ _).trans (min_le_right _ _))
  have hLεs : (L : ℝ) ^ 2 * (Cρ * εs) ≤ ε₀ := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) ^ 2 * Cρ + 1)).1 hεs0'
    linarith only [h1, hεs0.le]
  have hX₄εs : X₄ * εs ≤ 1 / 2 := by
    have h2 := mul_le_mul_of_nonneg_left hεs4 hX₄0
    have h3 : X₄ * (1 / (2 * (X₄ + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith only [hX₄0]
    exact h2.trans h3
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = L * √(Fintype.card κ) * (cΔ * εs) * Real.exp (2 * ν *
      (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L + 2 * Fintype.card ι)) *
      layerSumConst (Fintype.card ι) L ν := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = √(Fintype.card κ) * (L : ℝ) ^ 2 * (cΔ * εs) := ⟨_, rfl⟩
  obtain ⟨Rl, hRl⟩ : ∃ Rl : ℝ, Rl = ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * L +
      2 * Fintype.card ι := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by
    rw [he]
    positivity
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : ℝ → ℝ, Q₁ = fun β ↦
      Fintype.card ι * (32 / (1 - β)) * (2 * (C * ((L : ℝ) ^ 2 * (Cρ * εs))) + 2 * 1) + 6 * (1 + 2 *
      Fintype.card ι + Fintype.card ι * (C * ((L : ℝ) ^ 2 * (Cρ * εs)) ^ 2 + (C * ((L : ℝ) ^ 2 * (Cρ
      * εs))) ^ 2) + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * (Cρ * εs)))) + C * ((L : ℝ) ^ 2 *
      (Cρ * εs))
    := ⟨_, rfl⟩
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂ : ℝ → ℝ, Q₂ = fun β ↦
      Fintype.card ι * (32 / (1 - β)) + 6 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * (Cρ * εs)) + 1)
    := ⟨_, rfl⟩
  obtain ⟨FA, hFA⟩ : ∃ FA : ℝ, FA =
      2 * (√(1 + (((√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) * Real.exp ((ν + ν) *
      (((Rq : ℝ) + 1) * L + Fintype.card ι)) * ((1 + 2 * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L ν)) ^ 2 + (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2
      * (c_K * layerSumConst (Fintype.card ι) L ν) + e₀) + Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * εs))
      / K₃⁻¹) + √(Fintype.card ι) * Real.exp 1 * t / √K₃⁻¹) / √K₃⁻¹ * Real.exp (2 * Fintype.card ι *
      t) * (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp (2 * μ * (((Rq : ℝ) + 1) * L + Fintype.card ι)) * (2
      * Fintype.card ι * layerSumConst (Fintype.card ι) L ν * Real.exp (ν * (((Rq : ℝ) + 1) * L
      + Fintype.card ι))) + c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
      (c_K * layerSumConst (Fintype.card ι) L ν) * (c_g * L * layerSumConst (Fintype.card ι) L ν) *
      layerSumConst (Fintype.card ι) L μ ^ 2 + a) * layerSumConst (Fintype.card ι) L (μ / 2) * √((L
      : ℝ) ^ Fintype.card ι)
    := ⟨_, rfl⟩
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : ℝ, P₁ =
      c_p * L * layerSumConst (Fintype.card ι) L (μ / 4)
    := ⟨_, rfl⟩
  obtain ⟨P₂, hP₂⟩ : ∃ P₂ : ℝ, P₂ =
      Fintype.card κ * e * L * Real.exp (Real.log L / (ϱs - 1) * Rl) * Real.exp (μ / 4 * Rl) + a
    := ⟨_, rfl⟩
  obtain ⟨P₃, hP₃⟩ : ∃ P₃ : ℝ, P₃ =
      Fintype.card ι * (L : ℝ) ^ 2 * (Cρ * εs) * Real.exp (μ / 4 * (2 * Fintype.card ι + 2))
    := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℝ, E₁ =
      Real.exp (μ / 4 * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L +
      2 * Fintype.card ι))
    := ⟨_, rfl⟩
  refine ⟨fun β ↦ (((Q₁ β * (2 * (B_s * 1 + P₁ * (FA * (Fintype.card ι * 1))) * L) + Q₂ β * 1) +
      6 * ((FA * (Fintype.card ι * 1) + P₂ * (2 * (B_s * 1 + P₁ * (FA * (Fintype.card ι * 1)))) +
        P₃ * (2 * (B_s * 1 + P₁ * (FA * (Fintype.card ι * 1))))) * L)) +
      2 * (2 * (B_s * 1 + P₁ * (FA * (Fintype.card ι * 1))) * L)) * E₁, μ / 4, εs, ϱs, q₂,
    max (max ν₀ M₀) (12 * L + 16 * Fintype.card ι + 16), by positivity, hεs0, hq₂,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W hW q hq Qb hQb ↦ ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₀, hN₂⟩, hN₃⟩ := hN
  have hV := le_towerSize_of_twelve_mul_add_le (L := L) (N := N) (Fintype.card ι) hkK hN₃
  have hM₀ : M₀ ≤ L * N := hN₂.trans (le_mul_of_one_le_left (Nat.zero_le N) (by omega))
  have hsep_s : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱs * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun j hj hjk x hx y hy ↦ (mul_le_mul_of_nonneg_right hϱ (by positivity)).trans_lt
      (hsep j hj hjk x hx y hy)
  have hr := hQb.mono (q' := q₂) (hq.trans (le_abs_self q₂))
  have hSup : ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ)
      (x : (ι → ZMod (towerSize L N K)) × ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) x‖ ≤
        cΔ * εs / layerScale L k Ω x.1 ^ 2 *
          ⨆ y : {y : (ι → ZMod (towerSize L N K)) × ι //
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist y.1 x.1 : ℝ) ≤
              ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * layerScale L k Ω x.1},
            ‖euclideanField v y.1‖ := fun v x ↦
    (norm_euclideanField_hessianCurlDefect_mulVec_le_iSup_of_plaquette L k Ω b τ htr hb W
      (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) hεs0.le (by omega) hgeom.nested hsep_s
      hϱ4s (by exact_mod_cast hR2) hW v x).trans_eq (by rw [hcΔ]; ring)
  have hHerm := isHermitian_hessianCurlDefect b τ htr hb W
  have hE₀ := (blockSchurNorm_scale_mul_scale_le_of_norm_euclideanField_mulVec_le_iSup
    (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) (e := cΔ * εs) hgeom hϱ1s hsep_s
    (Nat.cast_nonneg _) hϱRs2 (mul_nonneg hcΔ0 hεs0.le) hν hrc _ hHerm hSup).trans_eq he₀.symm
  have key := HC N K k Ω hgeom hkK hM₀ hV.2.2.1 hN₀ ϱs hϱKs hϱRs hsep_s o ho ho' F hF W εs
    hεs0.le hεsK hLεs hW ν hν hνl hνK hrl hrc Rq hϱRqs ν hν hrc Qb q₂ KQ hKQ hr.read hr.near
    hr.entry e₀ t
    (by
      rw [he₀]
      exact le_of_eq_of_le (by rw [hΓ]; ring) (HQ εs 0 hεs0.le hεs3 le_rfl hB₀.le))
    ht0.le ht1 htν
    (by
      rw [he₀]
      exact HB εs (cΔ * εs) hεs0.le hεsB (mul_nonneg hcΔ0 hεs0.le)
        (mul_le_mul_of_nonneg_left hεsB hcΔ0))
    (hessianCurlDefect b τ htr hb W) hHerm hE₀ Rl e he0
    (fun q q' h ↦ (layerDist_layerCorner_le_of_norm_euclideanField_mulVec_le_iSup
      (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) hgeom hsep_s (Nat.cast_nonneg _) hϱRs2 _
      hSup q q' h).trans_eq hRl.symm)
    (fun q ↦ (sum_norm_apply_mul_layerScale_sq_le_of_norm_euclideanField_mulVec_le_iSup
      (R := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) hgeom.one_le hgeom.nested hsep_s
      (Nat.cast_nonneg _) hϱRs2 (mul_nonneg hcΔ0 hεs0.le) _ hSup q).trans_eq he.symm)
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (by linarith only [hμs]) (le_of_eq_of_le (by rw [he, hRl, hX₄]; ring) hX₄εs)
  intro T
  refine ⟨key.1, fun c hc J hJ H hJH β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν' x w ↦ ?_⟩
  have h := key.2 c hc J hJ H hJH β hβ0 hβ1 y ζ Z Zβ hZβ hζZ hζy hζβ ν' x w
  subst hQ₁ hQ₂ hFA hP₁ hP₂ hP₃ hE₁
  exact h.trans_eq (codiff_holder_bound_eq_mul _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- The (0.4) instance of `exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_codiff_sub_le`. -/
example [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) :
    ∃ Cβ : ℝ → ℝ, ∃ δ₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          εs / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      IsUnit T ∧
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ J : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ,
      (∀ q, J q ≠ 0 → layerCorner L k Ω q.2.1.1 = c) →
      ∀ H : ℝ, (∀ (η : ι) p, ‖euclideanField (fun s ↦ J (η, s)) p‖ ≤ H) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        let u : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ := fun q ↦ (T⁻¹ *ᵥ
          (((of fun (r : ι × (((ι → ZMod (towerSize L N K)) × ι) × κ))
              (q' : ((ι → ZMod (towerSize L N K)) × ι) × κ) ↦
            if r.1 = q'.1.2 then torusDiffMatrix (fun l ↦ 𝒜 (W l)) r.2 (q'.1.1, q'.2) else 0 :
              Matrix _ _ ℂ).submatrix id (Subtype.val : BondOn (univ : Finset
                (ι → ZMod (towerSize L N K))) κ → ((ι → ZMod (towerSize L N K)) × ι) × κ))ᴴ *ᵥ
            J)) ⟨q, Or.inl (mem_univ _)⟩
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (fun s ↦ u ((s.1, ν'), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
          ζ x • euclideanField (fun s ↦ u ((s.1, ν'), s.2)) x‖ ≤
        Cβ β * H * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            (layerCorner L k Ω y) c)) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨Cβ, δ₀, εs, ϱs, q₀, νs, hδ₀, hεs, hq₀, H⟩ :=
    exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_codiff_sub_le b τ htr hb
      (by omega) ha hΦ hγ hε₁ hC R (2 * (Fintype.card ι + 1) * L) hKQ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨Cβ, δ₀, min εs α₁, max ϱs ϱ₂, νs + ν₁, hδ₀, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W hW Qb hQb ↦ ?_⟩
  have hrows := HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Qb hQb
  exact H N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) q₀
    (abs_of_pos hq₀).le Qb hrows

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_landau_sub_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_landau_sub_le_of_plaquette

/-- info: 'LatticeGauge.Multiscale.codiff_holder_bound_eq_mul' depends on axioms: [propext,
Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.codiff_holder_bound_eq_mul

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_codiff_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_inv_hessianCurlDefect_codiff_sub_le
