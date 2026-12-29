/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleTowerLineMassRows
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowsNear

/-!
# The rows of the line mass of the print's line sums from the plaquettes near the layers

The support bound of the rows of the print's line sums and the row-to-cell bound of `S Qᴴ W Q S`
of `MultiscaleTowerLineMassRows`, at a field whose plaquettes are small within `rP ℓ(y)` of the
sites `y` of positive layer only: a row of level `0` reads its own link (the block-sum average of
the finest level is the identity).

* `norm_towerBlockSumAverageNormalized_le_blockPairSum_of_eq_zero`;
* `exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond_of_near`;
* `exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le_of_near`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ]

/-- **A row of level `0` of the print's line sums reads its own link**: at `j = 0` the normalised
block-sum average is the identity and the support sum of a link contains the link. -/
theorem norm_towerBlockSumAverageNormalized_le_blockPairSum_of_eq_zero {L N K : ℕ} [NeZero L]
    [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ}
    (hj : j = 0) (y : ι → ZMod (towerSize L N K)) (μ : ι)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) :
    ‖(towerBlockSumAverageNormalized contourFamily U (K - j) Y
        ⟨towerIndex L N K (K - j) y, μ⟩ : A)‖ ≤
      ((L : ℝ) ^ (Fintype.card ι * j))⁻¹ * blockPairSum (towerIndex L N K (K - j))
        (fun l ↦ ‖Y l‖) ⟨towerIndex L N K (K - j) y, μ⟩ := by
  subst hj
  change ‖(towerBlockSumAverageNormalized contourFamily U K Y ⟨towerIndex L N K K y, μ⟩ : A)‖ ≤
    ((L : ℝ) ^ (Fintype.card ι * 0))⁻¹ * blockPairSum (towerIndex L N K K)
      (fun l ↦ ‖Y l‖) ⟨towerIndex L N K K y, μ⟩
  rw [towerBlockSumAverageNormalized_self, LinearMap.id_apply, mul_zero, pow_zero, inv_one,
    one_mul, blockPairSum_apply]
  refine single_le_sum (f := fun l ↦ ‖Y l‖) (fun l _ ↦ norm_nonneg _)
    (mem_filter.2 ⟨mem_univ _, ?_⟩)
  simp [towerIndex_self]

/-- **The support bound of every row of the print's line sums from the plaquettes near the positive
layers**: the conclusion of `exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond` at a
field whose plaquettes are within `ε₁ ℓ(p)⁻²` of `1` only within `rP ℓ(y)` of the sites `y` of
positive layer, `rP ≥ (d + 1) (3 s + 5 L + 2) + 1`. -/
theorem exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond_of_near {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) {ϱ : ℝ},
    (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ {s : ℕ}, 2 * Fintype.card ι + 3 ≤ s → 2 * (s + 1) ≤ N →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    ∀ {rP : ℝ}, ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1 ≤ rP →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε₁) ≤ 1 / 3 →
    2 * ((L : ℝ) ^ 2 * ε₁) < stepCompareRadius ι A L →
    8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * ε₁) < r →
    ∀ {E : ℝ}, stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * Real.pi * (Fintype.card ι + 1) ^ 2))) *
          ((L : ℝ) ^ 2 * ε₁) * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 →
    ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A),
      ‖(towerBlockSumAverageNormalized contourFamily U (K - c.1.1.1) Y
          ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩ : A)‖ ≤
        (1 + 3 * E) * (((L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ)))⁻¹ *
          blockPairSum (towerIndex L N K (K - c.1.1.1)) (fun l ↦ ‖Y l‖)
            ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩) := by
  obtain ⟨r, hr, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_le_pair_and_single_le_of_layer (ι := ι) (A := A) hL
  refine ⟨r, hr, fun N K _ hN k hkK Ω ϱ hΩ hsep s hs hsN hϱ U ε₁ hε₁ rP hrP hU hC hρ hεr E hE
    hdE c Y ↦ ?_⟩
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (mul_nonneg
    (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity))
      (mul_nonneg (sq_nonneg _) hε₁)) (by positivity)) hE
  rcases Nat.eq_zero_or_pos (c.1.1.1 : ℕ) with hc0 | hc0
  · exact (norm_towerBlockSumAverageNormalized_le_blockPairSum_of_eq_zero U hc0 c.1.1.2 c.1.2
      Y).trans (le_mul_of_one_le_left (mul_nonneg (inv_nonneg.2 (by positivity))
        (blockPairSum_nonneg _ (fun _ ↦ norm_nonneg _) _)) (by linarith only [hE0]))
  have hL1 : 1 ≤ L := by omega
  have hjK : (c.1.1.1 : ℕ) ≤ K := (Nat.le_of_lt_succ c.1.1.1.2).trans hkK
  have hKj : K - (K - (c.1.1.1 : ℕ)) = c.1.1.1 := Nat.sub_sub_self hjK
  have hm0 : ((L : ℝ) ^ (c.1.1.1 : ℕ)) ≠ 0 := (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _).ne'
  have hls : ∀ x : ι → ZMod (towerSize L N K), layerScale L c.1.1.1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) x = (L : ℝ) ^ (c.1.1.1 : ℕ) :=
    fun x ↦ by rw [layerScale, layer_const_univ]
  have hcorner : towerCorner L N K (K - c.1.1.1) (towerIndex L N K (K - c.1.1.1) c.1.1.2) =
      c.1.1.2 :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K _) (by rw [hKj]; exact c.2.1)
  have hR0 : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) := by positivity
  have hc : IsLevelBond univ L k Ω c.1.1.1
      (towerCorner L N K (K - c.1.1.1) (towerIndex L N K (K - c.1.1.1) c.1.1.2)) c.1.2 := by
    rw [hcorner]
    exact c.2
  have h := (H N K hN hjK (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) U
    (ε₀ := (L : ℝ) ^ 2 * ε₁) (mul_nonneg (sq_nonneg _) hε₁) hC hρ hεr hs hsN hE hdE
    (Nat.sub_le K _) ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩
    (by simp only [layer_const_univ, le_refl])
    (fun p hp ↦ norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ_of_near hΩ hsep hL1
      hR0 hϱ hε₁ le_rfl hrP hU hc0 hc p hp)).1 Y
  rw [hKj, hls, div_self hm0, mul_one] at h
  exact h

open scoped Matrix.Norms.L2Operator in
attribute [local instance] instDecidableEqLevelBondRows in
/-- **The row-to-cell bound of the line mass of the print's line sums from the plaquettes near the
positive layers**: the conclusion of
`exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le` at a field whose plaquettes are
within `ε₁ ℓ(p)⁻²` of `1` only within `rP ℓ(y)` of the sites `y` of positive layer,
`rP ≥ (d + 1) (3 s + 5 L + 2) + 1`: the row of `S Qᴴ W Q S` at `(x, ν)` maps `w` to a colour
vector of norm at most `4 d β₁ β₂ e^{μ (4 d L + 2 d)} ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖`. -/
theorem exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le_of_near {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) {χ : ℝ} (hχ : 0 ≤ χ)
    (hb : ∀ z : selfAdjoint A, ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) {ϱ : ℝ},
    IsMultiscaleGeometry L k Ω →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ {s : ℕ}, 2 * Fintype.card ι + 3 ≤ s → 2 * (s + 1) ≤ N →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    ∀ {rP : ℝ}, ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1 ≤ rP →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 *
      ((L : ℝ) ^ 2 * ε₁) ≤ 1 / 3 →
    2 * ((L : ℝ) ^ 2 * ε₁) < stepCompareRadius ι A L →
    8 * (Fintype.card ι + 1) ^ 2 * ((L : ℝ) ^ 2 * ε₁) < r →
    ∀ {E : ℝ}, stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * Real.pi * (Fintype.card ι + 1) ^ 2))) *
          ((L : ℝ) ^ 2 * ε₁) * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 →
    ∀ (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ),
    Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ {a : ℝ}, 0 ≤ a → ∀ {μ : ℝ}, 0 ≤ μ →
    ∀ (w : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField ((diagonal (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          (layerScale L k Ω p.1.1 : ℂ)) *
          (Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q) *
          diagonal (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω p.1.1 : ℂ))) *ᵥ w) (x, ν)‖ ≤
        ((4 * Fintype.card ι : ℕ) : ℝ) *
          (√a * χ * (1 + 3 * E) * √(Fintype.card κ * ∑ a', ‖b a'‖ ^ 2)) *
          (χ * (1 + 3 * E) * √(2 * Fintype.card ι * Fintype.card κ * a * ∑ a', ‖b a'‖ ^ 2)) *
          Real.exp (μ * (4 * Fintype.card ι * L + 2 * Fintype.card ι)) *
          (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
                (layerCorner L k Ω x) z)) *
            √(∑ p ∈ univ.filter (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              layerCorner L k Ω p.1.1 = z), ‖w p‖ ^ 2) := by
  obtain ⟨r, hr, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond_of_near (ι := ι) (A := A) hL
  refine ⟨r, hr, fun N K _ hN k hkK Ω ϱ hgeom hsep s hs hsN hϱ U ε₁ hε₁ rP hrP hU hC hρ hεr E hE
    hdE Q hQ a ha μ hμ w x ν ↦ ?_⟩
  have hrow := H N K hN hkK Ω hgeom.nested hsep hs hsN hϱ U hε₁ hrP hU hC hρ hεr hE hdE
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (mul_nonneg
    (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity))
      (mul_nonneg (sq_nonneg _) hε₁)) (by positivity)) hE
  have hΛ : 0 ≤ 1 + 3 * E := by linarith
  have hϱ4 : 4 * Fintype.card ι * L ≤ ϱ := by
    have hs' : (2 * Fintype.card ι + 3 : ℝ) ≤ s := by exact_mod_cast hs
    have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have h2 : (3 * s + 5 * L + 2 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) :=
      le_mul_of_one_le_left (by linarith) (by linarith)
    have h1 : (4 * Fintype.card ι : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1 := by
      linarith
    calc (4 * Fintype.card ι * L : ℝ) = (4 * Fintype.card ι : ℝ) * L := rfl
      _ ≤ (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L :=
          mul_le_mul_of_nonneg_right h1 hL0
      _ ≤ ϱ := hϱ
  exact norm_euclideanField_scale_lineMass_scale_mulVec_le_of_rows Q (4 * Fintype.card ι) ha
    (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hχ) hΛ) (Real.sqrt_nonneg _))
    (mul_nonneg (mul_nonneg hχ hΛ) (Real.sqrt_nonneg _)) hμ
    (fun x ν ↦ exists_card_le_and_mem_of_towerLevelLineSumMatrix_ne_zero b hkK hgeom hϱ4 hsep U Q
      hQ x ν)
    (fun c x ν ↦ blockNorm_towerLineMass_bond_le b hkK U Q hQ a hχ hΛ hb c (hrow c) x ν)
    (fun c z ↦ blockNorm_towerLineMass_cell_le b hkK U Q hQ ha hχ hΛ hb c (hrow c) z)
    (fun r p r' p' hr' h h' ↦ layerDist_layerCorner_le_of_towerLevelLineSumMatrix_ne_zero b hkK
      hgeom hϱ4 hsep U Q hQ r r' p p' hr' h h') w x ν

/-- info:
'LatticeGauge.Multiscale.norm_towerBlockSumAverageNormalized_le_blockPairSum_of_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_towerBlockSumAverageNormalized_le_blockPairSum_of_eq_zero

/-- info:
'LatticeGauge.Multiscale.exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_towerBlockSumAverageNormalized_le_pair_of_levelBond_of_near

/-- info:
'LatticeGauge.Multiscale.exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_euclideanField_scale_towerLineMass_scale_mulVec_le_of_near

end LatticeGauge.Multiscale
