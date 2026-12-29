/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineEnergyCompare
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowEntryBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowEntryCoeff
public import GibbsMeasure.Model.LatticeGauge.MultiscaleTowerGaugeInvariance
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedGreenDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness

/-!
# The rows of the print's line sums at every bond of the levels

At a bond `(j, y, μ)` of the levels of a nested multiscale geometry `(k, Ω)` (`IsLevelBond`) the
two blocks of the bond have layers at most `j` and one of its two corners has layer `j`, but the
corner `y` itself may have layer below `j`. The carrier's row theorems stated at a row of a layer
(premise `K - j(y) ≤ i`) then do not apply at `(k, Ω)`. They apply at the constant geometry of
depth `j` (`Ω' = fun _ ↦ univ`, `layer_const_univ`), where every corner has layer `j` and the
scale is `L^j`; their plaquette premise there, `‖U(∂p) - 1‖ ≤ ε₀ L^{-2j}` near `y`, follows from
the bound `ε₁ ℓ(p)⁻²` on the geometry `(k, Ω)` separated at `ϱ ≥ (R + 1) L`, with `ε₀ = L² ε₁`
(`norm_plaquetteHolonomy_sub_one_le_of_isLevelBond`). The rows are those of the print's line sums
on the bonds of the levels (CMP 99 (1985), 389, (3.16)), read as the carrier's block-sum averages
over the block average (0.4) of CMP 109.

* `norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ`: that premise;
* `exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_isLevelBond`: one unitary
  per row against the covariant line sums, by the support sum of the two blocks;
* `exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond`: the entry bound of a row;
* `exists_towerBlockSumAverage_gaugeDirection_apply_of_isLevelBond`: (3.115) at a row;
* `exists_hasFDerivAt_towerNewCoord_apply_of_isLevelBond`: the row is the derivative at `0` of the
  new-average coordinate;
* `exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_plaquette`: (3.115) on
  `N(Q')` on a domain, under the plaquette bound of the geometry;
* `exists_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_plaquette`:
  `Q₁ D G' R = 0` on the torus;
* `isLevelBond_neg_smul_single_blockOfOrigin`,
  `exists_towerBlockSumAverage_rows_of_isLevelBond_witness`: an interface bond (corner of layer
  `0`, bond of level `1`) of a two-layer geometry, and every hypothesis of the four row theorems
  at it, at a non-abelian, non-flat background.
* `exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_isLevelBond_coeff`,
  `exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond_of_coeff`,
  `exists_towerBlockSumAverage_rows_of_isLevelBond_coeff_witness`: the two bounds at every `L ≥ 2`,
  with a coefficient `ρ` under `(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L` (the count `2 - L⁻¹` of
  CMP 98 (154)), and the joint witness of their hypotheses and of those of the coefficient forms at
  a row of a layer, with `ρ = 4`, at every `L ≥ 2`; the statements at `L ≥ 3` are the instances
  `ρ = 3`.
-/

@[expose] public section

open Finset
open scoped Real Matrix

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

omit [Fintype κ] [DecidableEq κ] in
/-- **The plaquette premise of a row at the constant geometry, from a separated geometry**: for a
bond `(j, y, μ)` of the levels of a nested geometry `(k, Ω)` separated at `ϱ ≥ (R + 1) L`, the
bound `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²` on every plaquette gives, within `R ℓ'(y)` of `y`,
`‖U(∂p) - 1‖ ≤ ε₀ ℓ'(y)⁻²` for every `ε₀ ≥ L² ε₁`, where `ℓ' ≡ L^j` is the scale of the constant
geometry of depth `j` (`norm_plaquetteHolonomy_sub_one_le_of_isLevelBond`, `layer_const_univ`). -/
theorem norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)} {ϱ : ℝ}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hL : 1 ≤ L) {R : ℝ} (hR : 0 ≤ R) (hϱ : (R + 1) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {ε₁ ε₀ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hε : (L : ℝ) ^ 2 * ε₁ ≤ ε₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2)
    {j : ℕ} {y : ι → ZMod n} {μ : ι} (hb : IsLevelBond S L k Ω j y μ)
    (p : LatticePlaquette (ι → ZMod n) ι)
    (hp : torusDist p.site y ≤ R * layerScale L j (fun _ ↦ (univ : Finset (ι → ZMod n))) y) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      ε₀ / layerScale L j (fun _ ↦ (univ : Finset (ι → ZMod n))) y ^ 2 := by
  rw [layerScale, layer_const_univ] at hp ⊢
  exact (norm_plaquetteHolonomy_sub_one_le_of_isLevelBond hΩ hsep hL hR hϱ hε₁ hU hb p hp).trans
    (div_le_div_of_nonneg_right hε (by positivity))

/-- **One row against one unitary times the covariant row, at every bond of the levels, every
`L ≥ 2`, with a coefficient `ρ`**: as
`exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_isLevelBond`, with `2 ≤ L` in the place
of `3 ≤ L`, `e₀ = 2 χ (1 + ρ E) ∑_a ‖b_a‖` in the place of `2 χ (1 + 3 E) ∑_a ‖b_a‖`, and the
hypotheses `0 ≤ ρ` and `(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L` in the place of `d E ≤ 1`: the
statement at the constant geometry of depth `j`, from
`exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum_coeff`. -/
theorem exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_isLevelBond_coeff
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
    (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    ∀ {ρ : ℝ}, 0 ≤ ρ →
    (2 - (L : ℝ)⁻¹) * ρ + 1 + 2 * ρ * (Fintype.card ι * E) * (L : ℝ)⁻¹ ≤ ρ * L →
    ∀ {j : ℕ}, j ≤ K → ∀ {S : Finset (ι → ZMod (towerSize L N K))}
    {y : ι → ZMod (towerSize L N K)} {μ : ι}, IsLevelBond S L k Ω j y μ →
    ∀ {o : List ι}, o.Nodup → (∀ μ, μ ∈ o) →
    ∃ W : unitary (𝔼 →L[ℂ] 𝔼),
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
        ‖((L : ℝ) ^ (Fintype.card ι * j)) • WithLp.toLp 2 (fun a ↦ (b.repr
            (towerBlockSumAverage contourFamily U (K - j) Y ⟨towerIndex L N K (K - j) y, μ⟩) a :
              ℂ)) -
          (W : 𝔼 →L[ℂ] 𝔼) (levelLineSum o L j
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
            (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) y μ)‖ ^ 2 ≤
          (2 * (Fintype.card κ *
              (χ * (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
                Real.exp (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                    ε₀))) * ∑ a', ‖b a'‖) *
              (2 * χ * (1 + ρ * E) * ∑ a', ‖b a'‖)) +
            2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
              ((Fintype.card ι + 1) *
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                  ε₀))) ^ 2) * (L : ℝ) ^ ((Fintype.card ι + 2) * j) *
            blockPairSum (towerIndex L N K (K - j))
              (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2)
              ⟨towerIndex L N K (K - j) y, μ⟩ := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum_coeff (ι := ι)
      (A := A) (κ := κ) hL b hτ hb
  refine ⟨χ, hχ, r, hr, fun N K _ hN k Ω ϱ hΩ hsep U ε₁ hε₁ hU ε₀ hε hC hρ hεr s hs hsN hϱ E hE
    ρ hρ0 hcoef j hjK S y μ hb o ho ho' ↦ ?_⟩
  have hε₀ : 0 ≤ ε₀ := (mul_nonneg (by positivity) hε₁).trans hε
  have hR : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) := by positivity
  set c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι := ⟨towerIndex L N K (K - j) y, μ⟩
    with hcdef
  have hcs : towerCorner L N K (K - j) c.site = y :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j)
      (by rw [Nat.sub_sub_self hjK]; exact hb.1)
  have hcd : c.dir = μ := rfl
  have hc : IsLevelBond S L k Ω j (towerCorner L N K (K - j) c.site) c.dir := by
    rw [hcs, hcd]
    exact hb
  obtain ⟨W, hW⟩ := H N K hN hjK (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) U hε₀
    hC hρ hεr hs hsN hE hρ0 hcoef (Nat.sub_le K j) c (by simp only [layer_const_univ, le_refl])
    (fun p hp ↦ norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ hΩ hsep
      (by omega) hR hϱ hε₁ hε hU hc p hp) ho ho'
  refine ⟨W, fun Y ↦ ?_⟩
  have h := hW Y
  rw [Nat.sub_sub_self hjK, hcs, hcd] at h
  refine h.trans (le_of_eq ?_)
  rw [show (L : ℝ) ^ ((Fintype.card ι + 2) * j) = ((L : ℝ) ^ j) ^ (Fintype.card ι + 2) by
    rw [← pow_mul, Nat.mul_comm]]
  ring

/-- Said first: as
`exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum` (the carrier's
block-sum averages over the block average (0.4) of CMP 109, a READING of `Q_j(U)` of CMP 99
(1985), 389, against the covariant model of the line sums, ANOTHER OBJECT; NO PRINTED
COUNTERPART for the comparison; `L ≥ 3`); here the hypothesis is the plaquette bound
`ε₁ ℓ(p)⁻²` of a nested geometry separated at `ϱ ≥ ((d + 1)(3 s + 5 L + 2) + 1) L`, in the place
of CMP 99 (3.35); `χ` depends on `b`, `r` on the colour algebra and `L`.

**One row against one unitary times the covariant row, at every bond of the levels**: at a bond
`(j, y, μ)` of the levels, whose corner `y` may have layer below `j` (so that the theorem above
does not apply at `(k, Ω)`), with `L² ε₁ ≤ ε₀` and the smallness and volume hypotheses of that
theorem, there is ONE unitary `W` with, for every field `Y`, `c = (towerIndex y, μ)` the link of
level `K - j` of the bond and `S` the support sum of its two blocks,
`‖L^{dj} Q^B_{K-j}(U) Y (c) - W (Q_j(R ∘ U) v)(y, μ)‖² ≤
(2 |κ| R₀ e₀ + 2 (C_R (d + 1) c_s ε₀)²) L^{(d+2) j} S`
(`R₀ = χ Θ e^Θ ∑_a ‖b_a‖`, `Θ = blockSumCompareConst ι A L ε₀ (c_s ε₀)`,
`e₀ = 2 χ (1 + 3 E) ∑_a ‖b_a‖`, `C_R = 4 ∑_{a,a'} ‖τ‖ ‖b_a‖ ‖b_{a'}‖`,
`c_s = 2 d (s + 1) + 8 π (d + 1)²`). It is
that theorem at the constant geometry of depth `j`, where the corner has layer `j` and both scale
ratios are `1`; its plaquette premise there is
`norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ`. -/
theorem exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_isLevelBond
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
    (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 → ∀ {j : ℕ}, j ≤ K → ∀ {S : Finset (ι → ZMod (towerSize L N K))}
    {y : ι → ZMod (towerSize L N K)} {μ : ι}, IsLevelBond S L k Ω j y μ →
    ∀ {o : List ι}, o.Nodup → (∀ μ, μ ∈ o) →
    ∃ W : unitary (𝔼 →L[ℂ] 𝔼),
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
        ‖((L : ℝ) ^ (Fintype.card ι * j)) • WithLp.toLp 2 (fun a ↦ (b.repr
            (towerBlockSumAverage contourFamily U (K - j) Y ⟨towerIndex L N K (K - j) y, μ⟩) a :
              ℂ)) -
          (W : 𝔼 →L[ℂ] 𝔼) (levelLineSum o L j
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
            (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) y μ)‖ ^ 2 ≤
          (2 * (Fintype.card κ *
              (χ * (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
                Real.exp (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                    ε₀))) * ∑ a', ‖b a'‖) *
              (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖)) +
            2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
              ((Fintype.card ι + 1) *
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                  ε₀))) ^ 2) * (L : ℝ) ^ ((Fintype.card ι + 2) * j) *
            blockPairSum (towerIndex L N K (K - j))
              (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2)
              ⟨towerIndex L N K (K - j) y, μ⟩ := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_isLevelBond_coeff (ι := ι)
      (A := A) (κ := κ) (by omega : 2 ≤ L) b hτ hb
  exact ⟨χ, hχ, r, hr, fun N K _ hN k Ω ϱ hΩ hsep U ε₁ hε₁ hU ε₀ hε hC hρ hεr s hs hsN hϱ E hE
    hdE j hjK S y μ hb o ho ho' ↦ H N K hN hΩ hsep U hε₁ hU hε hC hρ hεr hs hsN hϱ hE (by norm_num)
      (two_sub_inv_mul_three_add_one_add_le_of_three_le (by exact_mod_cast hL) hdE) hjK hb ho ho'⟩

omit [Fintype κ] [DecidableEq κ] in
/-- **The entry bound of a row at every bond of the levels, every `L ≥ 2`, with a coefficient
`ρ`**: as `exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond`, with `2 ≤ L` in the
place of `3 ≤ L`, the coefficient `ρ E` in the place of `3 E`, and the hypotheses `0 ≤ ρ` and
`(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L` in the place of `d E ≤ 1`: the bound (143) of CMP 98 at
every `L ≥ 2` (`exists_norm_towerBlockSumAverageNormalized_le_of_layer_of_coeff`) at the constant
geometry of depth `j`. -/
theorem exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond_of_coeff {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
    (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 2 * Fintype.card ι + 3 ≤ s → 2 * (s + 1) ≤ N →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    ∀ {ρ : ℝ}, 0 ≤ ρ →
    (2 - (L : ℝ)⁻¹) * ρ + 1 + 2 * ρ * (Fintype.card ι * E) * (L : ℝ)⁻¹ ≤ ρ * L →
    ∀ {j : ℕ}, j ≤ K → ∀ {S : Finset (ι → ZMod (towerSize L N K))}
    {y : ι → ZMod (towerSize L N K)} {μ : ι}, IsLevelBond S L k Ω j y μ →
    ∀ Y : FineField ι A L N K,
      ‖(towerBlockSumAverageNormalized contourFamily U (K - j) Y
          ⟨towerIndex L N K (K - j) y, μ⟩ : A)‖ ≤
        ((L : ℝ) ^ ((Fintype.card ι + 1) * j))⁻¹ *
            Multiscale.blockLineSum L j (fun μ x ↦ ‖Y ⟨x, μ⟩‖) μ y +
          ρ * E * (((L : ℝ) ^ (Fintype.card ι * j))⁻¹ *
            blockPairSum (towerIndex L N K (K - j)) (fun l ↦ ‖Y l‖)
              ⟨towerIndex L N K (K - j) y, μ⟩) := by
  obtain ⟨r, hr, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_le_of_layer_of_coeff (ι := ι) (A := A) hL
  refine ⟨r, hr, fun N K _ hN k Ω ϱ hΩ hsep U ε₁ hε₁ hU ε₀ hε hC hρ hεr s hs hsN hϱ E hE ρ hρ0
    hcoef j hjK S y μ hb Y ↦ ?_⟩
  have hε₀ : 0 ≤ ε₀ := (mul_nonneg (by positivity) hε₁).trans hε
  have hR : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) := by positivity
  set c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι := ⟨towerIndex L N K (K - j) y, μ⟩
    with hcdef
  have hcs : towerCorner L N K (K - j) c.site = y :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j)
      (by rw [Nat.sub_sub_self hjK]; exact hb.1)
  have hcd : c.dir = μ := rfl
  have hc : IsLevelBond S L k Ω j (towerCorner L N K (K - j) c.site) c.dir := by
    rw [hcs, hcd]
    exact hb
  have h := H N K hN hjK (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) U hε₀ hC hρ hεr
    hs hsN hE hρ0 hcoef (Nat.sub_le K j) c (by simp only [layer_const_univ, le_refl])
    (fun p hp ↦ norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ hΩ hsep
      (by omega) hR hϱ hε₁ hε hU hc p hp) Y
  have hL0 : (L : ℝ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [Nat.sub_sub_self hjK, hcs, hcd, layerScale, layer_const_univ, div_self hL0, mul_one] at h
  exact h

omit [Fintype κ] [DecidableEq κ] in
/-- Said first: as `exists_norm_towerBlockSumAverageNormalized_le_of_layer` (the carrier's
normalised block-sum averages, a READING of `Q_j(U₀)` of CMP 98 (1985), 17, over (42); WEAKER than
(143) in the same ways: the coefficient `3 E` is linear in the scale, `3 ≤ L`); here the hypothesis
is the plaquette bound `ε₁ ℓ(p)⁻²` of a nested geometry separated at
`ϱ ≥ ((d + 1)(3 s + 5 L + 2) + 1) L`, in the place of CMP 99 (3.35).

**The entry bound of a row at every bond of the levels**: at a bond `(j, y, μ)` of the levels
(its corner may have layer below `j`), with `L² ε₁ ≤ ε₀` and the hypotheses of that theorem,
`|Q_{K-j}(U) Y (c)| ≤ L^{-(d+1) j} Q_j |Y| (y, μ) + 3 E L^{-dj} Q''_{K-j} |Y| (c)` for every `Y`,
`c = (towerIndex y, μ)`: that theorem at the constant geometry of depth `j`, where its coefficient
`L^{K-i} / ℓ(z₀)` is `1`. -/
theorem exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
    (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 2 * Fintype.card ι + 3 ≤ s → 2 * (s + 1) ≤ N →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 → ∀ {j : ℕ}, j ≤ K → ∀ {S : Finset (ι → ZMod (towerSize L N K))}
    {y : ι → ZMod (towerSize L N K)} {μ : ι}, IsLevelBond S L k Ω j y μ →
    ∀ Y : FineField ι A L N K,
      ‖(towerBlockSumAverageNormalized contourFamily U (K - j) Y
          ⟨towerIndex L N K (K - j) y, μ⟩ : A)‖ ≤
        ((L : ℝ) ^ ((Fintype.card ι + 1) * j))⁻¹ *
            Multiscale.blockLineSum L j (fun μ x ↦ ‖Y ⟨x, μ⟩‖) μ y +
          3 * E * (((L : ℝ) ^ (Fintype.card ι * j))⁻¹ *
            blockPairSum (towerIndex L N K (K - j)) (fun l ↦ ‖Y l‖)
              ⟨towerIndex L N K (K - j) y, μ⟩) := by
  obtain ⟨r, hr, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond_of_coeff (ι := ι) (A := A)
      (by omega : 2 ≤ L)
  exact ⟨r, hr, fun N K _ hN k Ω ϱ hΩ hsep U ε₁ hε₁ hU ε₀ hε hC hρ hεr s hs hsN hϱ E hE hdE j
    hjK S y μ hb Y ↦ H N K hN hΩ hsep U hε₁ hU hε hC hρ hεr hs hsN hϱ hE (by norm_num)
      (two_sub_inv_mul_three_add_one_add_le_of_three_le (by exact_mod_cast hL) hdE) hjK hb Y⟩

omit [Fintype κ] [DecidableEq κ] in
/-- Said first: as `exists_towerBlockSumAverage_gaugeDirection_apply_of_layer` (a READING of CMP 99
(3.114)–(3.115) over CMP 98 (42)); here the hypothesis is the plaquette bound `ε₁ ℓ(p)⁻²` of a
nested geometry separated at `ϱ ≥ ((d + 1)(3 s + 5 L + 2) + 1) L`, in the place of CMP 99 (3.35);
`r` depends on the colour algebra and is chosen after `L`.

**CMP 99 (3.115) at every bond of the levels**: at a bond `(j, y, μ)` of the levels (its corner
may have layer below `j`), with `L² ε₁ ≤ ε₀` and the smallness and volume hypotheses of that
theorem, `Q^B_{K-j}(U) D(U) ω = D(Ū^{K-j}(U)) Q'_{K-j}(U) ω` at the link `c = (towerIndex y, μ)` of
level `K - j` of the bond, for every real gauge function `ω` and every choice of contours: that
theorem at the constant geometry of depth `j`. -/
theorem exists_towerBlockSumAverage_gaugeDirection_apply_of_isLevelBond {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
    (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F →
    ∀ {s : ℕ}, Fintype.card ι + 1 ≤ s →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ →
    ∀ {j : ℕ}, j ≤ K → ∀ {S : Finset (ι → ZMod (towerSize L N K))}
    {y : ι → ZMod (towerSize L N K)} {μ : ι}, IsLevelBond S L k Ω j y μ →
    ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      towerBlockSumAverage F U (K - j) (gaugeDirection (Pi.single · 1) U ω)
          ⟨towerIndex L N K (K - j) y, μ⟩ =
        gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (K - j))
          (towerGaugeAverage F U (K - j) ω) ⟨towerIndex L N K (K - j) y, μ⟩ := by
  obtain ⟨r, hr, H⟩ := exists_towerBlockSumAverage_gaugeDirection_apply_of_layer (ι := ι)
    (A := A) hL
  refine ⟨r, hr, fun N K _ hN k Ω ϱ hΩ hsep U ε₁ hε₁ hU ε₀ hε hC hεr F hF s hs hϱ j hjK S y μ hb
    ω ↦ ?_⟩
  have hε₀ : 0 ≤ ε₀ := (mul_nonneg (by positivity) hε₁).trans hε
  have hR : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) := by positivity
  set c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι := ⟨towerIndex L N K (K - j) y, μ⟩
    with hcdef
  have hcs : towerCorner L N K (K - j) c.site = y :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j)
      (by rw [Nat.sub_sub_self hjK]; exact hb.1)
  have hc : IsLevelBond S L k Ω j (towerCorner L N K (K - j) c.site) c.dir := by
    rw [hcs]
    exact hb
  exact H N K hN hjK (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) U hε₀ hC hεr hF
    (Nat.sub_le K j) c (by simp only [layer_const_univ, le_refl]) hs
    (fun p hp ↦ norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ hΩ hsep
      (by omega) hR hϱ hε₁ hε hU hc p hp) ω

omit [Fintype κ] [DecidableEq κ] in
/-- Said first: as `exists_hasFDerivAt_towerNewCoord_apply_of_layer` (the carrier's new averages
and block-sum averages over the block average (0.4) of CMP 109, a READING of CMP 99 (1985), 389,
(3.13)–(3.15) over CMP 98 (42); on Hermitian fields; `r` depends on the colour algebra and is
chosen after `L`); here the hypothesis is the plaquette bound `ε₁ ℓ(p)⁻²` of a nested geometry
separated at `ϱ ≥ ((d + 1)(3 s + 5 L + 2) + 1) L`, in the place of CMP 99 (3.35).

**The row of the print's line sums is the derivative of the new coordinate, at every bond of the
levels**: at a bond `(j, y, μ)` of the levels (its corner may have layer below `j`), with
`L² ε₁ ≤ ε₀` and the smallness and volume hypotheses of that theorem, `Y ↦ Q_{K-j}(U, Y)(c)` has
at `0` the derivative `Y ↦ Q^B_{K-j}(U) Y (c)`, `c = (towerIndex y, μ)`: that theorem at the
constant geometry of depth `j`. -/
theorem exists_hasFDerivAt_towerNewCoord_apply_of_isLevelBond {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
    (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F →
    ∀ {s : ℕ}, Fintype.card ι + 1 ≤ s →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ →
    ∀ {j : ℕ}, j ≤ K → ∀ {S : Finset (ι → ZMod (towerSize L N K))}
    {y : ι → ZMod (towerSize L N K)} {μ : ι}, IsLevelBond S L k Ω j y μ →
    ∃ f : FineField ι A L N K →L[ℝ] selfAdjoint A,
      HasFDerivAt (fun Y ↦ towerNewCoord F U (K - j) Y ⟨towerIndex L N K (K - j) y, μ⟩) f 0 ∧
        ∀ Y, f Y = towerBlockSumAverage F U (K - j) Y ⟨towerIndex L N K (K - j) y, μ⟩ := by
  obtain ⟨r, hr, H⟩ := exists_hasFDerivAt_towerNewCoord_apply_of_layer (ι := ι) (A := A) hL
  refine ⟨r, hr, fun N K _ hN k Ω ϱ hΩ hsep U ε₁ hε₁ hU ε₀ hε hC hεr F hF s hs hϱ j hjK S y μ
    hb ↦ ?_⟩
  have hε₀ : 0 ≤ ε₀ := (mul_nonneg (by positivity) hε₁).trans hε
  have hR : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) := by positivity
  set c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι := ⟨towerIndex L N K (K - j) y, μ⟩
    with hcdef
  have hcs : towerCorner L N K (K - j) c.site = y :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j)
      (by rw [Nat.sub_sub_self hjK]; exact hb.1)
  have hc : IsLevelBond S L k Ω j (towerCorner L N K (K - j) c.site) c.dir := by
    rw [hcs]
    exact hb
  exact H N K hN hjK (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) U hε₀ hC hεr hF
    (Nat.sub_le K j) c (by simp only [layer_const_univ, le_refl]) hs
    (fun p hp ↦ norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ hΩ hsep
      (by omega) hR hϱ hε₁ hε hU hc p hp)

/-- Said first: as `exists_mulVec_torusDiffMatrix_eq_zero_of_averageOn_gaugeAverage_eq_zero` (the
print's averages `Q_j(U)`, `Q'_j(U)` of CMP 99 (1985), 389, (3.15), (3.18)–(3.19), read as the
carrier's tower averages with the contour family; on a domain `S` that is a union of cells;
WEAKER THAN THE PRINT: the kernel consequence of (3.115), not the identity); here the hypothesis on
the background is the plaquette bound `ε₁ ℓ(p)⁻²` of the geometry, separated at
`ϱ ≥ ((d + 1)(3 s + 5 L + 2) + 1) L`, in the place of `TowerLoopsNear` and of (3.35).

**CMP 99 (3.115) on `N(Q')` on a domain, under the plaquette bound**: there is `r > 0` (after `L`
and the colour algebra) such that for `L² ε₁ ≤ ε₀` small, every gauge function `v` on the fields
of `S` whose cell averages vanish has line sums of its covariant differences at `Ad U` equal to
`0`, at every row of the levels meeting `S`
(`mulVec_torusDiffMatrix_eq_zero_of_averageOn_gaugeAverage_eq_zero_of_rows` with the rows of
`exists_towerBlockSumAverage_gaugeDirection_apply_of_isLevelBond`). -/
theorem exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_plaquette
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ}, k ≤ K →
    IsMultiscaleGeometry L k Ω →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, Fintype.card ι + 1 ≤ s →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ →
    ∀ {S : Finset (ι → ZMod (towerSize L N K))}, (∀ x ∈ S, layerCorner L k Ω x ∈ S) →
    ∀ {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ},
    Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ))) →
    ∀ v : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → ℂ,
    averageOn S L k Ω (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
      contourFamily k Ω U c z (selfAdjoint.adjointColour b τ hτ hb))) *ᵥ v = 0 →
    Q.submatrix id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) *ᵥ
      ((torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))).submatrix
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} →
          (ι → ZMod (towerSize L N K)) × κ) *ᵥ v) = 0 := by
  obtain ⟨r, hr, H⟩ := exists_towerBlockSumAverage_gaugeDirection_apply_of_isLevelBond (ι := ι)
    (A := A) hL
  refine ⟨r, hr, fun N K _ hN k Ω ϱ hkK hgeom hsep U ε₁ hε₁ hU ε₀ hε hC hεr s hs hϱ S hS Q hQ v
    hv ↦ ?_⟩
  exact mulVec_torusDiffMatrix_eq_zero_of_averageOn_gaugeAverage_eq_zero_of_rows b hτ hb U hkK
    hgeom hS hQ (fun ω ρ ↦ H N K hN hgeom.nested hsep U hε₁ hU hε hC hεr
      isContourChoice_contourFamily hs hϱ ((Nat.le_of_lt_succ ρ.1.1.1.2).trans hkK) ρ.2 ω) v hv

/-- Said first: on the whole torus (`S = univ`) with the hypotheses of
`exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_plaquette`, and
`Q' G'² Q'*` invertible (`hK`, the premise of
`averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection`).

**The print's line sums annihilate `D G' R`**: `Q₁ D G' R = 0`, `Q₁` the print's line sums on
the bonds of the levels, `D` the covariant differences at `Ad U`, `G'` the inverse of the
multiscale operator and `R` the Landau projection of the cell averages of the contour family at
`a`: the columns of `G' R` lie in `N(Q')` (`Q' G' R = 0`), where the line sums of their covariant
differences vanish by the kernel form. -/
theorem exists_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_plaquette
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ}, k ≤ K →
    IsMultiscaleGeometry L k Ω →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, Fintype.card ι + 1 ≤ s →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ →
    ∀ {Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ},
    Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ))) →
    ∀ a : ℝ, IsUnit (cornerGreenSq univ L k Ω (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))
      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
        (selfAdjoint.adjointColour b τ hτ hb))) a) →
    Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
        ((ι → ZMod (towerSize L N K)) × ι) × κ) *
      (torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
          ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} →
            (ι → ZMod (towerSize L N K)) × κ) *
      (multiscaleOperatorOn univ L k Ω (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
          (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *
      multiscaleLandauProjection univ L k Ω (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
          (selfAdjoint.adjointColour b τ hτ hb))) a = 0 := by
  obtain ⟨r, hr, H⟩ :=
    exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_plaquette (ι := ι)
      (A := A) hL b hτ hb
  refine ⟨r, hr, fun N K _ hN k Ω ϱ hkK hgeom hsep U ε₁ hε₁ hU ε₀ hε hC hεr s hs hϱ Q hQ a hK ↦ ?_⟩
  have h0 := averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ
    (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
      (selfAdjoint.adjointColour b τ hτ hb))) a hK
  refine Matrix.ext_iff_mulVec.2 fun w ↦ ?_
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine H N K hN hkK hgeom hsep U hε₁ hU hε hC hεr hs hϱ (fun x _ ↦ mem_univ _) hQ _ ?_
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]

section Witness

open scoped Matrix.Norms.L2Operator

/-- **An interface bond of the geometry of the block of the origin**: on a torus of side `n > L`
with `L ∣ n`, for the geometry of depth `1` whose first domain is the block of side `L` of the
origin (`isMultiscaleGeometry_blockOfOrigin`), `(1, -L e_μ, μ)` is a bond of the levels whose
corner `-L e_μ` has layer `0`; its other corner is the origin, of layer `1`
(`layer_blockOfOrigin`). -/
theorem isLevelBond_neg_smul_single_blockOfOrigin {n L : ℕ} [NeZero n] (hL : 1 ≤ L)
    (hLn : L ∣ n) (hLlt : L < n) [Nonempty ι] (μ : ι) :
    IsLevelBond (univ : Finset (ι → ZMod n)) L 1 (fun j ↦ if j = 1 then univ.filter
        (fun x : ι → ZMod n ↦ blockCorner L 1 x = 0) else univ) 1
        (-((L ^ 1) • (Pi.single μ 1 : ι → ZMod n))) μ ∧
      layer 1 (fun j ↦ if j = 1 then univ.filter
        (fun x : ι → ZMod n ↦ blockCorner L 1 x = 0) else univ)
        (-((L ^ 1) • (Pi.single μ 1 : ι → ZMod n))) = 0 := by
  have hLn' : L ^ 1 ∣ n := by simpa using hLn
  have h0 : blockCorner L 1 (0 : ι → ZMod n) = 0 := by
    funext ν
    simp [blockCorner]
  have hy : blockCorner L 1 (-((L ^ 1) • (Pi.single μ 1 : ι → ZMod n))) =
      -((L ^ 1) • (Pi.single μ 1 : ι → ZMod n)) := by
    have h := blockCorner_add_pow_smul_single (by omega : 0 < L) hLn'
      (-((L ^ 1) • (Pi.single μ 1 : ι → ZMod n))) μ
    rw [neg_add_cancel, h0] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hy0 : -((L ^ 1) • (Pi.single μ 1 : ι → ZMod n)) ≠ 0 := by
    intro h
    have h2 := congrFun h μ
    simp only [Pi.neg_apply, Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, neg_eq_zero] at h2
    rw [pow_one, nsmul_eq_mul, mul_one] at h2
    have h3 := (ZMod.natCast_eq_zero_iff L n).1 h2
    exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)
  have hl1 := (layer_blockOfOrigin (ι := ι) hL hLlt).1
  refine ⟨⟨hy, fun x _ ↦ layer_le _ _ _, fun x _ ↦ layer_le _ _ _, Or.inr ?_,
    Or.inl (mem_univ _)⟩, ?_⟩
  · rw [neg_add_cancel]
    exact hl1
  · refine Nat.findGreatest_eq_iff.2 ⟨Nat.zero_le _, fun h ↦ absurd rfl h, ?_⟩
    intro k hk hk'
    obtain rfl : k = 1 := by omega
    simp only [↓reduceIte, mem_filter, mem_univ, true_and]
    rw [hy]
    exact hy0

/-- **Joint witness of the hypotheses of the four row theorems at an interface bond and a
non-abelian, non-flat background**: of
`exists_towerBlockSumAverage_gaugeDirection_apply_of_isLevelBond`,
`exists_hasFDerivAt_towerNewCoord_apply_of_isLevelBond` (the same premises),
`exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond` and
`exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_isLevelBond`, at `A` the
`2 × 2` matrices (`L²` operator norm). For `L ≥ 3`, `2 ((2 d + 3) L + 1) ≤ L N`,
`2 (s + 1) ≤ N` with `s = 8 d + 6`, directions `μ₀ < ν₀` and every `r > 0` (whichever radius a
theorem provides), on the tower of depth `K = 1` with the geometry `Ω` of depth `1` of the block of
the origin, the bond `(1, y, μ₀)`, `y = -L e_{μ₀}`, and a field `U` constant along each direction
(`exists_const_plaquetteHolonomy_le_and_ne`), there are `ε₁ = ε₀ / L²`, `ε₀ > 0` and
`E = C_B (2 + c_s) ε₀ L^d L⁻¹` such that every premise holds: the geometry is nested and separated
at every `ϱ` (vacuously, depth `1`), the plaquette bound `ε₁ ℓ(p)⁻²`, `L² ε₁ ≤ ε₀`, the smallness
conditions at `r` and at `stepCompareRadius`, the conditions on `E`, the volume, the bond, a
trace-orthonormal basis of the Hermitian matrices (`√2 · hermitianBasis`, `Re tr / 2`) and a
complete list of directions without repetition. The premises `d + 1 ≤ s`, `2 d + 3 ≤ s`,
`8 d + 6 ≤ s` hold at `s = 8 d + 6`, the bound on `ϱ` at `ϱ = ((d + 1)(3 s + 5 L + 2) + 1) L`, and
the contour family is a contour choice (`isContourChoice_contourFamily`).

Exercises: (i) premise satisfiability of the four theorems (jointly, for every `r > 0`); (iii)
non-degeneracy, in the same example: the values along `μ₀` and `ν₀` do not commute and the
plaquette `(μ₀, ν₀)` is not `1` at any site, and the corner `y` of the bond has layer `0 < 1`, so
at this bond the premise `K - j(y) ≤ K - 1` of the row theorems stated at a row of a layer
(`exists_towerBlockSumAverage_gaugeDirection_apply_of_layer` and its siblings), applied at the
geometry `(1, Ω)` itself, fails (`K = 1`). Not (ii). -/
theorem exists_towerBlockSumAverage_rows_of_isLevelBond_witness [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {r : ℝ} (hr : 0 < r) (N : ℕ)
    [NeZero N] (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (hsN : 2 * (8 * Fintype.card ι + 6 + 1) ≤ N) :
    let Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)) := fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0) else univ
    let y : ι → ZMod (towerSize L N 1) :=
      -((L ^ 1) • (Pi.single μ₀ 1 : ι → ZMod (towerSize L N 1)))
    let s : ℕ := 8 * Fintype.card ι + 6
    ∃ (U : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε₁ ε₀ E : ℝ),
      IsMultiscaleGeometry L 1 Ω ∧ (∀ j, 1 ≤ j → j < 1 → Ω (j + 1) ⊆ Ω j) ∧
      (∀ (ϱ : ℝ) (j : ℕ), 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ z ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))).dist x z : ℝ)) ∧
      0 ≤ ε₁ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε₁ / layerScale L 1 Ω p.site ^ 2) ∧
      (L : ℝ) ^ 2 * ε₁ ≤ ε₀ ∧
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 ∧
      2 * ε₀ < stepCompareRadius ι (Matrix (Fin 2) (Fin 2) ℂ) L ∧
      8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r ∧
      stepBlockSumConst ι (Matrix (Fin 2) (Fin 2) ℂ) L *
          (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
            ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E ∧
      Fintype.card ι * E ≤ 1 ∧ 2 * (s + 1) ≤ N ∧
      IsLevelBond (univ : Finset (ι → ZMod (towerSize L N 1))) L 1 Ω 1 y μ₀ ∧
      layer 1 Ω y < 1 ∧
      (∃ (b : Module.Basis (Fin 2 × Fin 2) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
        (τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ), (∀ X Y, τ (X * Y) = τ (Y * X)) ∧
          ∀ a a', τ ((b a : Matrix (Fin 2) (Fin 2) ℂ) * b a') = if a = a' then 1 else 0) ∧
      (∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o) ∧
      (∀ x, ((U ⟨x, μ₀⟩ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
        U ⟨x, ν₀⟩ ≠ U ⟨x, ν₀⟩ * U ⟨x, μ₀⟩) ∧
      ∀ x, plaquetteHolonomy (Pi.single · 1) U ⟨x, μ₀, ν₀, hμν⟩ ≠ 1 := by
  intro Ω y s
  have hn : towerSize L N 1 = L * N := by rw [towerSize_eq, pow_one]
  have hL1 : 1 ≤ L := by omega
  have hdL : L ≤ (2 * Fintype.card ι + 3) * L := Nat.le_mul_of_pos_left L (by omega)
  have hLn : L ∣ towerSize L N 1 := by
    rw [hn]
    exact dvd_mul_right L N
  have hLlt : L < towerSize L N 1 := by
    rw [hn]
    exact lt_of_lt_of_le (by omega : L < 2 * ((2 * Fintype.card ι + 3) * L + 1)) hN
  have hgeom := isMultiscaleGeometry_blockOfOrigin (ι := ι) hL1 hLn
  obtain ⟨hb, hly⟩ := isLevelBond_neg_smul_single_blockOfOrigin (ι := ι) hL1 hLn hLlt μ₀
  have hc : (0 : ℝ) < π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := by positivity
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hρ := stepCompareRadius_pos (ι := ι) (A := Matrix (Fin 2) (Fin 2) ℂ) L
  have hCB := stepBlockSumConst_nonneg (ι := ι) (A := Matrix (Fin 2) (Fin 2) ℂ) L
  have hX : 0 ≤ (Fintype.card ι : ℝ) * (stepBlockSumConst ι (Matrix (Fin 2) (Fin 2) ℂ) L *
      (2 + (2 * Fintype.card ι * ((s : ℝ) + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) *
        ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹)) := by positivity
  set X : ℝ := (Fintype.card ι : ℝ) * (stepBlockSumConst ι (Matrix (Fin 2) (Fin 2) ℂ) L *
      (2 + (2 * Fintype.card ι * ((s : ℝ) + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) *
        ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹)) with hXdef
  set ε₀ : ℝ := min (min (1 / (3 * (432 * (π * (Fintype.card ι + 1) *
      (2 * Fintype.card ι + 3)) ^ 2))) (r / (16 * (Fintype.card ι + 1) ^ 2)))
    (min (stepCompareRadius ι (Matrix (Fin 2) (Fin 2) ℂ) L / 4) (1 / (X + 1))) with hε₀def
  have hε₀ : 0 < ε₀ :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have h1 : ε₀ ≤ 1 / (3 * (432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2)) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h2 : ε₀ ≤ r / (16 * (Fintype.card ι + 1) ^ 2) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h3 : ε₀ ≤ stepCompareRadius ι (Matrix (Fin 2) (Fin 2) ℂ) L / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h4 : ε₀ ≤ 1 / (X + 1) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨U, hU, hnc, hnf⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1))) hμν
    (η := ε₀ / (L : ℝ) ^ 2 / (L : ℝ) ^ 2) (by positivity)
  refine ⟨U, ε₀ / (L : ℝ) ^ 2, ε₀, stepBlockSumConst ι (Matrix (Fin 2) (Fin 2) ℂ) L *
      (2 + (2 * Fintype.card ι * ((s : ℝ) + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
        ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹), hgeom, fun j h1 h2 ↦ absurd h2 (by omega),
    fun ϱ j h1 h2 ↦ absurd h2 (by omega), by positivity, fun p ↦ ?_, ?_, ?_, ?_, ?_, le_rfl, ?_,
    hsN, hb, lt_of_eq_of_lt hly Nat.zero_lt_one, ?_,
    ⟨(univ : Finset ι).toList, nodup_toList _, fun μ ↦ mem_toList.2 (mem_univ μ)⟩,
    hnc, hnf⟩
  · have hls0 : 0 < layerScale L 1 Ω p.site := layerScale_pos (by omega) _
    have hls : layerScale L 1 Ω p.site ≤ L := by
      unfold layerScale
      calc (L : ℝ) ^ layer 1 Ω p.site ≤ (L : ℝ) ^ 1 :=
            pow_le_pow_right₀ (by exact_mod_cast hL1) (layer_le _ _ _)
        _ = L := pow_one _
    exact (hU p).trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hls0 2)
      (pow_le_pow_left₀ hls0.le hls 2))
  · exact le_of_eq (mul_div_cancel₀ _ hL0.ne')
  · calc 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤
        432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
          (1 / (3 * (432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 3 := by field_simp
  · linarith
  · calc 8 * (Fintype.card ι + 1) ^ 2 * ε₀ ≤ 8 * (Fintype.card ι + 1) ^ 2 *
        (r / (16 * (Fintype.card ι + 1) ^ 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = r / 2 := by field_simp; ring
      _ < r := by linarith
  · calc (Fintype.card ι : ℝ) * (stepBlockSumConst ι (Matrix (Fin 2) (Fin 2) ℂ) L *
        (2 + (2 * Fintype.card ι * ((s : ℝ) + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) *
          ε₀ * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹)) = X * ε₀ := by rw [hXdef]; ring
      _ ≤ X * (1 / (X + 1)) := mul_le_mul_of_nonneg_left h4 hX
      _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        linarith
  · exact ⟨(Matrix.hermitianBasis (n := Fin 2)).unitsSMul (fun _ ↦ Units.mk0
      (Real.sqrt (Fintype.card (Fin 2))) (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'),
      (Fintype.card (Fin 2) : ℝ)⁻¹ • reTrace (Fin 2), normalized_reTrace_mul_comm (Fin 2),
      fun p q ↦ normalized_reTrace_hermitianBasis_mul (Fin 2) p q⟩

/-- **Joint witness of the hypotheses of the row theorems with a coefficient `ρ`, at every
`L ≥ 2`, at an interface bond and a non-abelian, non-flat background**: of
`exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond_of_coeff` and
`exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_isLevelBond_coeff` at the bond
`(1, y, μ₀)` of the geometry `Ω` of `exists_towerBlockSumAverage_rows_of_isLevelBond_witness`, and
of the theorems at a row of a layer
(`exists_norm_towerBlockSumAverageNormalized_le_of_layer_of_coeff`,
`exists_towerBlockSumAverageNormalized_pair_and_single_le_of_layer_coeff`,
`exists_toMatrix_towerBlockSumAverageNormalized_sub_frame_le_of_layer_coeff`,
`exists_norm_sq_toLp_towerBlockSumAverage_sub_frame_le_of_layer_coeff`,
`exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_layer_coeff`,
`exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_blockPairSum_coeff`) at the
row `c = (towerIndex y, μ₀)` of level `0` of the constant geometry of depth `1`, all with the
coefficient `ρ = 4`. As that witness, with `2 ≤ L` in the place of `3 ≤ L` (so `L = 2` is
included) and `d E ≤ 1/4` in the place of `d E ≤ 1`, hence
`(2 - L⁻¹) 4 + 1 + 2 · 4 · d E L⁻¹ ≤ 4 L` (`two_sub_inv_mul_four_add_one_add_le_of_two_le`); in
addition, for the constant geometry, the layer condition `1 - j(y) ≤ 0` and the plaquette bound
`ε₀ ℓ(y)⁻²` at every plaquette. The premises `k ≤ K`, `i ≤ K`, `2 d + 3 ≤ s`, `8 d + 6 ≤ s` hold at
`k = K = 1`, `i = 0`, `s = 8 d + 6`, and `0 ≤ ρ` at `ρ = 4`.

Exercises: (i) premise satisfiability of these theorems (jointly, for every `r > 0`, at every
`L ≥ 2`, in particular at `L = 2`); (iii) non-degeneracy, in the same example: the values along
`μ₀` and `ν₀` do not commute and the plaquette `(μ₀, ν₀)` is not `1` at any site. Not (ii). -/
theorem exists_towerBlockSumAverage_rows_of_isLevelBond_coeff_witness [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {r : ℝ} (hr : 0 < r) (N : ℕ)
    [NeZero N] (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (hsN : 2 * (8 * Fintype.card ι + 6 + 1) ≤ N) :
    let Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)) := fun j ↦ if j = 1 then univ.filter
      (fun x : ι → ZMod (towerSize L N 1) ↦ blockCorner L 1 x = 0) else univ
    let y : ι → ZMod (towerSize L N 1) :=
      -((L ^ 1) • (Pi.single μ₀ 1 : ι → ZMod (towerSize L N 1)))
    let s : ℕ := 8 * Fintype.card ι + 6
    ∃ (U : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
      (ε₁ ε₀ E : ℝ),
      IsMultiscaleGeometry L 1 Ω ∧ (∀ j, 1 ≤ j → j < 1 → Ω (j + 1) ⊆ Ω j) ∧
      (∀ (ϱ : ℝ) (j : ℕ), 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ z ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))).dist x z : ℝ)) ∧
      0 ≤ ε₁ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε₁ / layerScale L 1 Ω p.site ^ 2) ∧
      (L : ℝ) ^ 2 * ε₁ ≤ ε₀ ∧
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 ∧
      2 * ε₀ < stepCompareRadius ι (Matrix (Fin 2) (Fin 2) ℂ) L ∧
      8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r ∧
      stepBlockSumConst ι (Matrix (Fin 2) (Fin 2) ℂ) L *
          (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
            ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E ∧
      (2 - (L : ℝ)⁻¹) * 4 + 1 + 2 * 4 * (Fintype.card ι * E) * (L : ℝ)⁻¹ ≤ 4 * L ∧
      2 * (s + 1) ≤ N ∧
      IsLevelBond (univ : Finset (ι → ZMod (towerSize L N 1))) L 1 Ω 1 y μ₀ ∧
      layer 1 Ω y < 1 ∧
      1 - layer 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1))))
        (towerCorner L N 1 0 (towerIndex L N 1 0 y)) ≤ 0 ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε₀ / layerScale L 1
            (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1))))
            (towerCorner L N 1 0 (towerIndex L N 1 0 y)) ^ 2) ∧
      (∃ (b : Module.Basis (Fin 2 × Fin 2) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
        (τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ), (∀ X Y, τ (X * Y) = τ (Y * X)) ∧
          ∀ a a', τ ((b a : Matrix (Fin 2) (Fin 2) ℂ) * b a') = if a = a' then 1 else 0) ∧
      (∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o) ∧
      (∀ x, ((U ⟨x, μ₀⟩ : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) *
        U ⟨x, ν₀⟩ ≠ U ⟨x, ν₀⟩ * U ⟨x, μ₀⟩) ∧
      ∀ x, plaquetteHolonomy (Pi.single · 1) U ⟨x, μ₀, ν₀, hμν⟩ ≠ 1 := by
  intro Ω y s
  have hn : towerSize L N 1 = L * N := by rw [towerSize_eq, pow_one]
  have hL1 : 1 ≤ L := by omega
  have hdL : L ≤ (2 * Fintype.card ι + 3) * L := Nat.le_mul_of_pos_left L (by omega)
  have hLn : L ∣ towerSize L N 1 := by
    rw [hn]
    exact dvd_mul_right L N
  have hLlt : L < towerSize L N 1 := by
    rw [hn]
    exact lt_of_lt_of_le (by omega : L < 2 * ((2 * Fintype.card ι + 3) * L + 1)) hN
  have hgeom := isMultiscaleGeometry_blockOfOrigin (ι := ι) hL1 hLn
  obtain ⟨hb, hly⟩ := isLevelBond_neg_smul_single_blockOfOrigin (ι := ι) hL1 hLn hLlt μ₀
  have hc : (0 : ℝ) < π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := by positivity
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hρ := stepCompareRadius_pos (ι := ι) (A := Matrix (Fin 2) (Fin 2) ℂ) L
  have hCB := stepBlockSumConst_nonneg (ι := ι) (A := Matrix (Fin 2) (Fin 2) ℂ) L
  have hX : 0 ≤ (Fintype.card ι : ℝ) * (stepBlockSumConst ι (Matrix (Fin 2) (Fin 2) ℂ) L *
      (2 + (2 * Fintype.card ι * ((s : ℝ) + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) *
        ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹)) := by positivity
  set X : ℝ := (Fintype.card ι : ℝ) * (stepBlockSumConst ι (Matrix (Fin 2) (Fin 2) ℂ) L *
      (2 + (2 * Fintype.card ι * ((s : ℝ) + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) *
        ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹)) with hXdef
  set ε₀ : ℝ := min (min (1 / (3 * (432 * (π * (Fintype.card ι + 1) *
      (2 * Fintype.card ι + 3)) ^ 2))) (r / (16 * (Fintype.card ι + 1) ^ 2)))
    (min (stepCompareRadius ι (Matrix (Fin 2) (Fin 2) ℂ) L / 4) (1 / (4 * X + 1))) with hε₀def
  have hε₀ : 0 < ε₀ :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have h1 : ε₀ ≤ 1 / (3 * (432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2)) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have h2 : ε₀ ≤ r / (16 * (Fintype.card ι + 1) ^ 2) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have h3 : ε₀ ≤ stepCompareRadius ι (Matrix (Fin 2) (Fin 2) ℂ) L / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h4 : ε₀ ≤ 1 / (4 * X + 1) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨U, hU, hnc, hnf⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1))) hμν
    (η := ε₀ / (L : ℝ) ^ 2 / (L : ℝ) ^ 2) (by positivity)
  refine ⟨U, ε₀ / (L : ℝ) ^ 2, ε₀, stepBlockSumConst ι (Matrix (Fin 2) (Fin 2) ℂ) L *
      (2 + (2 * Fintype.card ι * ((s : ℝ) + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
        ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹), hgeom, fun j h1 h2 ↦ absurd h2 (by omega),
    fun ϱ j h1 h2 ↦ absurd h2 (by omega), by positivity, fun p ↦ ?_, ?_, ?_, ?_, ?_, le_rfl, ?_,
    hsN, hb, lt_of_eq_of_lt hly Nat.zero_lt_one, ?_, ?_, ?_,
    ⟨(univ : Finset ι).toList, nodup_toList _, fun μ ↦ mem_toList.2 (mem_univ μ)⟩,
    hnc, hnf⟩
  · have hls0 : 0 < layerScale L 1 Ω p.site := layerScale_pos (by omega) _
    have hls : layerScale L 1 Ω p.site ≤ L := by
      unfold layerScale
      calc (L : ℝ) ^ layer 1 Ω p.site ≤ (L : ℝ) ^ 1 :=
            pow_le_pow_right₀ (by exact_mod_cast hL1) (layer_le _ _ _)
        _ = L := pow_one _
    exact (hU p).trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hls0 2)
      (pow_le_pow_left₀ hls0.le hls 2))
  · exact le_of_eq (mul_div_cancel₀ _ hL0.ne')
  · calc 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤
        432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
          (1 / (3 * (432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 3 := by field_simp
  · linarith
  · calc 8 * (Fintype.card ι + 1) ^ 2 * ε₀ ≤ 8 * (Fintype.card ι + 1) ^ 2 *
        (r / (16 * (Fintype.card ι + 1) ^ 2)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = r / 2 := by field_simp; ring
      _ < r := by linarith
  · have hdE : (Fintype.card ι : ℝ) * (stepBlockSumConst ι (Matrix (Fin 2) (Fin 2) ℂ) L *
        (2 + (2 * Fintype.card ι * ((s : ℝ) + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) *
          ε₀ * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹)) ≤ 1 / 4 :=
      calc (Fintype.card ι : ℝ) * (stepBlockSumConst ι (Matrix (Fin 2) (Fin 2) ℂ) L *
          (2 + (2 * Fintype.card ι * ((s : ℝ) + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) *
            ε₀ * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹)) = X * ε₀ := by rw [hXdef]; ring
        _ ≤ X * (1 / (4 * X + 1)) := mul_le_mul_of_nonneg_left h4 hX
        _ ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
    exact two_sub_inv_mul_four_add_one_add_le_of_two_le (by exact_mod_cast hL) hdE
  · rw [layer_const_univ]
  · intro p
    rw [layerScale, layer_const_univ, pow_one]
    exact (hU p).trans (div_le_self (by positivity)
      (one_le_pow₀ (by exact_mod_cast hL1 : (1 : ℝ) ≤ L)))
  · exact ⟨(Matrix.hermitianBasis (n := Fin 2)).unitsSMul (fun _ ↦ Units.mk0
      (Real.sqrt (Fintype.card (Fin 2))) (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'),
      (Fintype.card (Fin 2) : ℝ)⁻¹ • reTrace (Fin 2), normalized_reTrace_mul_comm (Fin 2),
      fun p q ↦ normalized_reTrace_hermitianBasis_mul (Fin 2) p q⟩

end Witness

end LatticeGauge.Multiscale

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ

/-- info:
'LatticeGauge.Multiscale.exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_isLevelBond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_isLevelBond

/-- info:
'LatticeGauge.Multiscale.exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond

/-- info:
'LatticeGauge.Multiscale.exists_towerBlockSumAverage_gaugeDirection_apply_of_isLevelBond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_towerBlockSumAverage_gaugeDirection_apply_of_isLevelBond

/-- info:
'LatticeGauge.Multiscale.exists_hasFDerivAt_towerNewCoord_apply_of_isLevelBond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_hasFDerivAt_towerNewCoord_apply_of_isLevelBond

/-- info:
'LatticeGauge.Multiscale.exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_plaquette

/-- info:
'LatticeGauge.Multiscale.isLevelBond_neg_smul_single_blockOfOrigin'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isLevelBond_neg_smul_single_blockOfOrigin

/-- info:
'LatticeGauge.Multiscale.exists_towerBlockSumAverage_rows_of_isLevelBond_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_towerBlockSumAverage_rows_of_isLevelBond_witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_isLevelBond_coeff'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.Multiscale in
#print axioms exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_isLevelBond_coeff

/-- info:
'LatticeGauge.Multiscale.exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond_of_coeff'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.Multiscale in
#print axioms exists_norm_towerBlockSumAverageNormalized_le_of_isLevelBond_of_coeff

/-- info:
'LatticeGauge.Multiscale.exists_towerBlockSumAverage_rows_of_isLevelBond_coeff_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_towerBlockSumAverage_rows_of_isLevelBond_coeff_witness
