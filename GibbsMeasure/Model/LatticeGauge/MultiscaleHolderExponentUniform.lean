/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledGreen

/-!
# The transported Hölder lifts at one constant for all exponents up to `β₀`

T. Bałaban, CMP 99 (1985), 389, Theorem 3.1, p. 397, states the Hölder entries of (3.43), p. 398,
with ONE constant `B₀(β₀)` for all exponents `0 ≤ β ≤ β₀ < 1`. The two lifts of the transported
Hölder seminorm (3.40), p. 397, on which the Hölder entries of this library rest have constants that
are explicit and affine, with nonnegative coefficients, in `G = 32 / (1 - β)`, and `G` increases on
`[0, 1)`. This file states both lifts at the constant of any larger exponent `β₀`.

* `covariantDiff_holder_const_le`: the constant of the lifts is monotone in `G`;
* `exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le_of_le`: the lift of a component of
  a `1`-form (`exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le`) for
  `0 ≤ γ ≤ γ₀ < 1` with the constant at `γ₀`;
* `exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow_of_le`: the cut covariant gradient
  of the scalar Green operator at the sources of `Y_p`
  (`exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow`) for `0 ≤ β ≤ β₀ < 1` with the
  constant at `β₀`.

Both are REDUCTIONS with the premises of the theorems they restate (the torus, unit spacing, the
plaquettes only in the place of (3.35)); the Hölder entries at the print's objects that consume them
state the print's constant `B₀(β₀)` in their `_of_le` forms.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40), p. 397, (3.43), p. 398.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The constant of the transported Hölder lifts is monotone in `G = 32 / (1 - β)`**: the constant
`Q(G)` of `exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le` and of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow` (`d` the dimension, `κ₀` the
plaquette constant, `C` its constant, `X` the first slot, `N₁`, `N₂` the bounds of the gradient and
of the field) is affine in `G` with nonnegative coefficients at nonnegative data, so `G ≤ G'` gives
`Q(G) ≤ Q(G')`. -/
theorem covariantDiff_holder_const_le {d L κ₀ C X N₁ N₂ G G' : ℝ} (hd : 0 ≤ d) (hL : 0 ≤ L)
    (hκ₀ : 0 ≤ κ₀) (hC : 0 ≤ C) (hX : 0 ≤ X) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) (hG : G ≤ G') :
    G * (X + 2 * d * (1 + C * (L ^ 2 * κ₀)) * (N₁ * L) +
      (1 + 2 * d + 2 * d * 1 * (C * (L ^ 2 * κ₀)) + d * (C * (L ^ 2 * κ₀) ^ 2) +
        3 * d * (C * (L ^ 2 * κ₀)) ^ 2) * (N₂ * L ^ 2)) +
      2 * (C * (L ^ 2 * κ₀)) * (N₁ * L) +
      ((C * (L ^ 2 * κ₀)) ^ 2 + ((2 * d * G + 6 * (1 + 2 * d)) * (C * (L ^ 2 * κ₀)) +
        (d * G + 6 * d) * (L ^ 2 * κ₀ + 12 * (C * (L ^ 2 * κ₀)) ^ 2))) * (N₂ * L ^ 2) +
      2 * (N₁ * L) ≤
    G' * (X + 2 * d * (1 + C * (L ^ 2 * κ₀)) * (N₁ * L) +
      (1 + 2 * d + 2 * d * 1 * (C * (L ^ 2 * κ₀)) + d * (C * (L ^ 2 * κ₀) ^ 2) +
        3 * d * (C * (L ^ 2 * κ₀)) ^ 2) * (N₂ * L ^ 2)) +
      2 * (C * (L ^ 2 * κ₀)) * (N₁ * L) +
      ((C * (L ^ 2 * κ₀)) ^ 2 + ((2 * d * G' + 6 * (1 + 2 * d)) * (C * (L ^ 2 * κ₀)) +
        (d * G' + 6 * d) * (L ^ 2 * κ₀ + 12 * (C * (L ^ 2 * κ₀)) ^ 2))) * (N₂ * L ^ 2) +
      2 * (N₁ * L) := by
  gcongr

/-- **The transported Hölder bound of a cut covariant gradient of a component of a `1`-form, with
one constant for all exponents up to `γ₀`** (the form of
`exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le` with one constant for
`0 ≤ γ ≤ γ₀ < 1`, as the constant `B₀(β₀)` of T. Bałaban, CMP 99 (1985), 389, (3.43), p. 398;
a REDUCTION with the premises of that theorem): with its constants `ε₀`, `C`, chosen before `L`,
`γ₀` and `γ`, under the same hypotheses and for `0 ≤ γ ≤ γ₀ < 1`, the bound holds with
`32 / (1 - γ₀)` in the place of `32 / (1 - γ)` in its constant `Q`, the cutoff, the scale and the
word read at the exponent `γ`. Proof: that theorem at `γ`, and `covariantDiff_holder_const_le` at
`32 / (1 - γ) ≤ 32 / (1 - γ₀)`. -/
theorem exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le_of_le [Nonempty ι] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ (L : ℕ) (γ₀ γ : ℝ), 0 ≤ γ → γ ≤ γ₀ → γ₀ < 1 →
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → (∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (κ₀ : ℝ), 0 ≤ κ₀ →
        (L : ℝ) ^ 2 * κ₀ ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            κ₀ / layerScale L k Ω p.site ^ 2) →
      ∀ (u : ((ι → ZMod n) × ι) × κ → ℂ) (c : ι → ZMod n) (r N₀ N₁ N₂ : ℝ), 0 ≤ r →
        0 ≤ N₁ → 0 ≤ N₂ →
        (∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N₂ * layerScale L k Ω z ^ 2 *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
        (∀ z ν μ, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (z, μ)‖ ≤
          N₁ * layerScale L k Ω z * Real.exp (-(r * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
              (layerCorner L k Ω z) c))) →
        (∀ z ν, ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
            covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ) *ᵥ
          u) (z, ν)‖ ≤ N₀ * Real.exp (-(r * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
              (layerCorner L k Ω z) c))) →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ γ * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ γ) →
      ∀ (ν μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          ζ x • euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (x, μ)‖ ≤
        ((32 / (1 - γ₀) * ((N₀ + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
              Real.exp (r * (2 * Fintype.card ι + 2)) * N₂) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * κ₀)) * (N₁ * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * κ₀)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2) * (N₂ * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * κ₀)) * (N₁ * L) +
          ((C * ((L : ℝ) ^ 2 * κ₀)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - γ₀)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * κ₀)) +
            (Fintype.card ι * (32 / (1 - γ₀)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * κ₀ + 12 * (C * ((L : ℝ) ^ 2 * κ₀)) ^ 2))) * (N₂ * (L : ℝ) ^ 2)) +
          2 * (N₁ * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - γ) * (w.length : ℝ) ^ γ *
          (Real.exp (r * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) *
          Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c))) := by
  obtain ⟨ε₀, hε₀, C, hC, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le (κ := κ) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun L γ₀ γ hγ0 hγγ hγ1 n _ k Ω ϱ hgeom hadj hϱ hsep U κ₀ hκ₀ hLκ hU u c
    r N₀ N₁ N₂ hr hN₁ hN₂ hu hDu hΔ y ζ Z Zβ hZβ hζZ hζy hζβ ν μ x w ↦ ?_⟩
  have hN₀ : 0 ≤ N₀ := le_of_mul_le_mul_right
    (by rw [zero_mul]; exact (norm_nonneg _).trans (hΔ y ν)) (Real.exp_pos _)
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ x)
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  refine (H L γ hγ0 (hγγ.trans_lt hγ1) n k Ω ϱ hgeom hadj hϱ hsep U κ₀ hκ₀ hLκ hU u c r N₀ N₁ N₂
    hr hN₁ hN₂ hu hDu hΔ y ζ Z Zβ hZβ hζZ hζy hζβ ν μ x w).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (covariantDiff_holder_const_le (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) hκ₀ hC (by positivity) hN₁ hN₂ ?_) (add_nonneg hZβ hZ))
    (Real.rpow_nonneg hℓ.le _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  exact div_le_div_of_nonneg_left (by norm_num) (sub_pos.2 hγ1) (sub_le_sub_left hγγ 1)

/-- **The transported Hölder bound of the cut covariant gradient of the scalar Green operator at the
sources of `Y_p`, with one constant for all exponents up to `β₀`** (the form of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow` with one constant for
`0 ≤ β ≤ β₀ < 1`, as the constant `B₀(β₀)` of T. Bałaban, CMP 99 (1985), 389, Theorem 3.1, (3.43),
p. 398; a REDUCTION with the premises of that theorem): with its constants chosen first, under the
same hypotheses and for `0 ≤ β ≤ β₀ < 1`, the bound holds with `32 / (1 - β₀)` in the place of
`32 / (1 - β)` in its constant, the cutoff, the scale and the word read at the exponent `β`. Proof:
that theorem at `β`, and `covariantDiff_holder_const_le` at `32 / (1 - β) ≤ 32 / (1 - β₀)`. -/
theorem exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow_of_le [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) (R : ℕ) :
    ∃ B δ' ϱ₀ δ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, ∃ ε₀ > 0, ∃ C ≥ 0, 0 ≤ B ∧ 0 < δ' ∧ 0 < δ₀ ∧ 0 < ε₁ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ),
      IsMultiscaleGeometry L k Ω → ν₀ * L ^ k ≤ n → ϱ₀ ≤ ϱ →
      2 * ((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
        (M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼) (δ : ℝ),
        IsAveragingKernel o L k Ω U M δ → 0 ≤ δ → δ ≤ δ₀ →
        IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ → (L : ℝ) ^ 2 * ε ≤ ε₀ →
        (∀ p : LatticePlaquette (ι → ZMod n) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
            ε / layerScale L k Ω p.site ^ 2) →
      ∀ (p : ℤ) (lam b : ℝ), 0 ≤ lam → 0 < b →
        (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) →
        2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1) →
      ∀ (c₀ : ι → ZMod n) (f : (ι → ZMod n) × κ → ℂ) (A : ℝ), 0 ≤ A →
        (∀ q, ‖euclideanField f q‖ ≤ A * layerScale L k Ω q ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω q c₀))) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod n) (ζ : (ι → ZMod n) → ℂ) (Z Zβ : ℝ), 0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
              euclideanField (torusDiffMatrix U *ᵥ
                ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
          ζ x • euclideanField (torusDiffMatrix U *ᵥ
            ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        ((32 / (1 - β₀) * ((1 + a * B) +
            2 * Fintype.card ι * (1 + C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
            (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ((L : ℝ) ^ 2 * ε)) +
              Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε) ^ 2) +
              3 * Fintype.card ι * (C * ((L : ℝ) ^ 2 * ε)) ^ 2) * (B * (L : ℝ) ^ 2)) +
          2 * (C * ((L : ℝ) ^ 2 * ε)) * (B * L) +
          ((C * ((L : ℝ) ^ 2 * ε)) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - β₀)) +
              6 * (1 + 2 * Fintype.card ι)) * (C * ((L : ℝ) ^ 2 * ε)) +
            (Fintype.card ι * (32 / (1 - β₀)) + 6 * Fintype.card ι) *
              ((L : ℝ) ^ 2 * ε + 12 * (C * ((L : ℝ) ^ 2 * ε)) ^ 2))) * (B * (L : ℝ) ^ 2)) +
          2 * (B * L)) *
          (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (Real.exp (δ' * (((Fintype.card ι * (3 * (Fintype.card ι * (R + 3) + 6) + 2) : ℕ) : ℝ) *
            L + 2 * Fintype.card ι)) * Real.exp (δ' * Fintype.card ι)) *
          ((L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
            layerSumConst (Fintype.card ι) L b * A * layerScale L k Ω y ^ p *
            Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) := by
  obtain ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, ε₀, hε₀, C, hC, hB, hδ', hδ₀, hε₁, H⟩ :=
    exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow (ι := ι) (κ := κ) hL ha hγ R
  refine ⟨B, δ', ϱ₀, δ₀, ε₁, ν₀, ε₀, hε₀, C, hC, hB, hδ', hδ₀, hε₁, fun n _ k Ω ϱ hgeom hn hϱ₀
    hϱR hsep o ho ho' U M δ hM hδ hδδ hQ ε hε0 hε hLε hU p lam b hlam hb hrate hsum c₀ f A hA hf
    β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ μ x w ↦ ?_⟩
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ x)
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  refine (H n k Ω ϱ hgeom hn hϱ₀ hϱR hsep o ho ho' U M δ hM hδ hδδ hQ ε hε0 hε hLε hU p lam b
    hlam hb hrate hsum c₀ f A hA hf β hβ0 (hββ₀.trans_lt hβ₀1) y ζ Z Zβ hZβ hζZ hζy hζβ μ x
    w).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (covariantDiff_holder_const_le
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hε0 hC (by positivity) hB hB ?_)
      (add_nonneg hZβ hZ)) (Real.rpow_nonneg hℓ.le _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le) (layerSumConst_nonneg _ _ _)) hA)
      (zpow_nonneg hℓ.le _)) (Real.exp_pos _).le)
  exact div_le_div_of_nonneg_left (by norm_num) (sub_pos.2 hβ₀1) (sub_le_sub_left hββ₀ 1)

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.covariantDiff_holder_const_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.covariantDiff_holder_const_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_component_sub_le_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_covariantDiff_inv_sub_le_zpow_of_le
