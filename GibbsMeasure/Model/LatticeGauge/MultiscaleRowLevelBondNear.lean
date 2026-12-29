/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowLevelBond
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowsNear

/-!
# The rows of the print's line sums on a domain, from the plaquettes near positive layers

T. Bałaban, CMP 99 (1985), 389, (3.115) on `Ω₀ = S` under (3.35) on the plaquettes of `Ω₀` only
(p. 396): the identity, its kernel form and the field `ward` of `IsLevelBondRowsOn S` for the
print's line sums (the carrier's tower block-sum averages of the contour family), when the
plaquette bound holds only near the sites of positive layer. A row of level `0` reads no plaquette.

* `exists_towerBlockSumAverage_gaugeDirection_apply_of_isLevelBond_of_near`: the identity;
* `exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_near`: its kernel form on `S`;
* `exists_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_near`: `Q₁ D G' R = 0` on `S`.
-/

@[expose] public section

open Finset
open scoped Real Matrix

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- **CMP 99 (3.115) at every bond of the levels, from the plaquettes near the sites of positive
layer**: the identity of `exists_towerBlockSumAverage_gaugeDirection_apply_of_isLevelBond` when
the plaquette bound `ε₁ ℓ(p)⁻²` holds only at the plaquettes within `rP ℓ(y)` of a site `y` of
positive layer, `rP ≥ (d + 1) (3 s + 5 L + 2) + 1`. At level `0` the identity reads no plaquette
(`towerBlockSumAverage_self`, `towerGaugeAverage_self`, `levelFieldN_self`). -/
theorem exists_towerBlockSumAverage_gaugeDirection_apply_of_isLevelBond_of_near {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
    (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F →
    ∀ {s : ℕ}, Fintype.card ι + 1 ≤ s →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ →
    ∀ {rP : ℝ}, ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1 ≤ rP →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    ∀ {j : ℕ}, j ≤ K → ∀ {S : Finset (ι → ZMod (towerSize L N K))}
    {y : ι → ZMod (towerSize L N K)} {μ : ι}, IsLevelBond S L k Ω j y μ →
    ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      towerBlockSumAverage F U (K - j) (gaugeDirection (Pi.single · 1) U ω)
          ⟨towerIndex L N K (K - j) y, μ⟩ =
        gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (K - j))
          (towerGaugeAverage F U (K - j) ω) ⟨towerIndex L N K (K - j) y, μ⟩ := by
  obtain ⟨r, hr, H⟩ := exists_towerBlockSumAverage_gaugeDirection_apply_of_layer (ι := ι)
    (A := A) hL
  refine ⟨r, hr, fun N K _ hN k Ω ϱ hΩ hsep U ε₁ hε₁ ε₀ hε hC hεr F hF s hs hϱ rP hrP hU j hjK S
    y μ hb ω ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · change towerBlockSumAverage F U K (gaugeDirection (Pi.single · 1) U ω)
        ⟨towerIndex L N K K y, μ⟩ =
      gaugeDirection (Pi.single · 1) (levelFieldN A L N K U K) (towerGaugeAverage F U K ω)
        ⟨towerIndex L N K K y, μ⟩
    rw [towerBlockSumAverage_self F U, towerGaugeAverage_self F U, levelFieldN_self]
    rfl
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
    (fun p hp ↦ norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ_of_near hΩ hsep
      (by omega) hR hϱ hε₁ hε hrP hU hj hc p hp) ω

/-- **CMP 99 (3.115) on `N(Q')` on a domain, from the plaquettes near the sites of positive
layer**: the kernel form of
`exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_plaquette` when the plaquette
bound `ε₁ ℓ(p)⁻²` holds only within `rP ℓ(y)` of the sites `y` of positive layer,
`rP ≥ (d + 1) (3 s + 5 L + 2) + 1` (the rows of
`exists_towerBlockSumAverage_gaugeDirection_apply_of_isLevelBond_of_near`). -/
theorem exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_near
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
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, Fintype.card ι + 1 ≤ s →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ →
    ∀ {rP : ℝ}, ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1 ≤ rP →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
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
  obtain ⟨r, hr, H⟩ := exists_towerBlockSumAverage_gaugeDirection_apply_of_isLevelBond_of_near
    (ι := ι) (A := A) hL
  refine ⟨r, hr, fun N K _ hN k Ω ϱ hkK hgeom hsep U ε₁ hε₁ ε₀ hε hC hεr s hs hϱ rP hrP hU S hS Q
    hQ v hv ↦ ?_⟩
  exact mulVec_torusDiffMatrix_eq_zero_of_averageOn_gaugeAverage_eq_zero_of_rows b hτ hb U hkK
    hgeom hS hQ (fun ω ρ ↦ H N K hN hgeom.nested hsep U hε₁ hε hC hεr
      isContourChoice_contourFamily hs hϱ hrP hU ((Nat.le_of_lt_succ ρ.1.1.1.2).trans hkK) ρ.2 ω)
    v hv

/-- **The print's line sums annihilate `D G' R` on a domain, from the plaquettes near the sites of
positive layer**: for a domain `S` containing the corners of its sites, with `Q' G'² Q'*` on `S`
invertible (`hK`), `Q₁ D G' R = 0` on `S` (the matrix form of CMP 99 (3.115), the field `ward` of
`IsLevelBondRowsOn S`): the columns of `G' R` lie in the kernel of the cell averages on `S`
(`averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection`), where
`exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_near` applies. -/
theorem exists_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_near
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
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, Fintype.card ι + 1 ≤ s →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ →
    ∀ {rP : ℝ}, ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1 ≤ rP →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    ∀ {S : Finset (ι → ZMod (towerSize L N K))}, (∀ x ∈ S, layerCorner L k Ω x ∈ S) →
    ∀ {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ},
    Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ))) →
    ∀ a : ℝ, IsUnit (cornerGreenSq S L k Ω (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))
      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
        (selfAdjoint.adjointColour b τ hτ hb))) a) →
    Q.submatrix id (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ) *
      (torusDiffMatrix (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))).submatrix
        (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L N K)) × ι) × κ)
        (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} →
          (ι → ZMod (towerSize L N K)) × κ) *
      (multiscaleOperatorOn S L k Ω (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
          (selfAdjoint.adjointColour b τ hτ hb))) a)⁻¹ *
      multiscaleLandauProjection S L k Ω (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
          (selfAdjoint.adjointColour b τ hτ hb))) a = 0 := by
  obtain ⟨r, hr, H⟩ := exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_near
    (ι := ι) (κ := κ) hL b hτ hb
  refine ⟨r, hr, fun N K _ hN k Ω ϱ hkK hgeom hsep U ε₁ hε₁ ε₀ hε hC hεr s hs hϱ rP hrP hU S hS Q
    hQ a hK ↦ ?_⟩
  have h0 := averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection S
    (fun e ↦ selfAdjoint.adjointColour b τ hτ hb (U e))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω U c z
      (selfAdjoint.adjointColour b τ hτ hb))) a hK
  refine Matrix.ext_iff_mulVec.2 fun w ↦ ?_
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine H N K hN hkK hgeom hsep U hε₁ hε hC hεr hs hϱ hrP hU hS hQ _ ?_
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_towerBlockSumAverage_gaugeDirection_apply_of_isLevelBond_of_near

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_mulVec_torusDiffMatrix_eq_zero_of_gaugeAverage_eq_zero_of_near

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms exists_mul_torusDiffMatrix_mul_inv_mul_landau_eq_zero_of_near

end LatticeGauge.Multiscale
