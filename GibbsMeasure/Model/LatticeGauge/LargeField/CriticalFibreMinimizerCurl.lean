/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauMinimizerCovariantLaplacian

/-!
# The curl of the constrained minimizer

T. Bałaban, CMP 102 (1985), 277, (129)–(136), (140), pp. 297–299. On the full torus at
`η = 1`, use the normalized tower averages of `CriticalFibreMinimizer`. The identity (135)
controls `(D*D + D R D*) H₀ B` in weight `-3`. In the Landau gauge this is `D*D H₀ B`.
The operator in (129) uses `Δ`, while the chart lift in (45) uses `Δ_π`.

## Main results

* `exists_norm_half_curl_add_landau_constrainedMinimizer_le` bounds the sum and
  specializes to the curl in Landau gauge.
* `exists_norm_half_curl_add_constrainedMinimizer_le` applies (133) to the remainder
  and cancels the gauge contributions on the critical field.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

attribute [local instance] instDecidableEqLevelBondRows

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- The sum in (140) at `H₀ B`, with the gauge term retained. The second estimate applies
whenever the datum gives a field in Landau gauge. -/
theorem exists_norm_half_curl_add_landau_constrainedMinimizer_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      let v := fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩
      let U := fun l ↦ 𝒜 (W l)
      let D := (torusDiffMatrix U).submatrix id
        (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ // z.1 ∈ univ} → _)
      let R := multiscaleLandauProjection univ L k Ω U
        (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a
      let C := covariantCurlMatrix (Pi.single · 1) U
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField (((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) + D * R * Dᴴ) *ᵥ v) (x, ν)‖ ≤
          Kc * (layerScale L k Ω x ^ 3)⁻¹ * β ∧
        ((R * Dᴴ) *ᵥ v = 0 →
          ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ v) (x, ν)‖ ≤
            Kc * (layerScale L k Ω x ^ 3)⁻¹ * β) := by
  obtain ⟨Kl, hl, εl, ϱl, νl, hεl, Hl⟩ :=
    exists_norm_laplacian_constrainedMinimizer_normalized_le_of_sup b τ htr hb (ι := ι) hL ha
  obtain ⟨Kp, hp, εp, ϱp, νp, hεp, Hp⟩ :=
    exists_norm_one_sub_landau_constrainedMinimizer_normalized_le_of_sup b τ htr hb (ι := ι) hL ha
  obtain ⟨Kv, hv, εv, ϱv, νv, hεv, Hv⟩ :=
    exists_norm_constrainedMinimizer_normalized_le_of_sup b τ htr hb (ι := ι) hL ha
  let c := Fintype.card ι * ((L : ℝ) * Real.exp (Real.log L)) *
    ((L : ℝ) ^ 3 * Real.exp (3 * Real.log L)) *
    ((4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) * εv)
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨Kl + c * Kv + Kp, add_nonneg (add_nonneg hl (mul_nonneg hc hv)) hp,
    min εl (min εp εv), max (max ϱl ϱp) (max ϱv 2), max νl (max νp νv),
    lt_min hεl (lt_min hεp hεv), ?_⟩
  intro N K _ k Ω hg hk hN ϱ hϱ hs W ε hε he hW Qb hb' Qp hp' B β hβ hB v U D R C x ν
  obtain ⟨hNl, hNp, hNv⟩ := (show νl ≤ N ∧ νp ≤ N ∧ νv ≤ N by simpa only [max_le_iff] using hN)
  simp only [le_min_iff] at he
  simp only [max_le_iff] at hϱ
  have hlx := Hl N K k Ω hg hk hNl ϱ hϱ.1.1 hs W ε hε he.1 hW Qb hb' Qp hp' B β hβ hB x ν
  have hpx := Hp N K k Ω hg hk hNp ϱ hϱ.1.2 hs W ε hε he.2.1 hW Qb hb' Qp hp' B β hβ hB x ν
  have hvx := Hv N K k Ω hg hk hNv ϱ hϱ.2.1 hs W ε hε he.2.2 hW Qb hb' Qp hp' B β hβ hB
  have hK := norm_euclideanField_curvatureTerm_adjointColour_le_of_inv b τ htr hb hg hϱ.2.2 hs W
    hεv.le (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right he.2.2 (sq_nonneg _)))
    (mul_nonneg hv hβ) v (fun y μ ↦ (hvx y μ).trans_eq (mul_right_comm _ _ _)) x ν
  let M := (torusDiffMatrix U)ᴴ * torusDiffMatrix U
  have hM : ‖euclideanField (M *ᵥ fun r ↦ v ((r.1, ν), r.2)) x‖ ≤
      Kl * (layerScale L k Ω x ^ 3)⁻¹ * β := by
    have hz : ‖euclideanField (M *ᵥ fun _ ↦ 0) x‖ ≤ 0 := by
      rw [show (fun _ : (ι → ZMod (towerSize L N K)) × κ ↦ (0 : ℂ)) = 0 from rfl, mulVec_zero]
      change ‖(0 : EuclideanSpace ℂ κ)‖ ≤ 0
      exact (norm_zero).le
    simpa only [zero_add] using
      norm_euclideanField_mulVec_add_le_of_componentwise M 0 v x ν hz hlx
  have hid : euclideanField (((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) + D * R * Dᴴ) *ᵥ v) (x, ν) =
      euclideanField (M *ᵥ fun r ↦ v ((r.1, ν), r.2)) x +
        euclideanField (curvatureTerm (Pi.single · 1) U (fun μ r ↦ v ((r.1, μ), r.2)) ν) x -
        euclideanField ((D * (1 - R) * Dᴴ) *ᵥ v) (x, ν) := by
    ext i
    have h := half_curl_add_add_torusDiff_landau_mulVec_apply (L := L) (k := k) (Ω := Ω)
      U (cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a 0 v x ν i
    rw [add_zero, zero_sub, neg_mulVec, Pi.neg_apply, ← sub_eq_add_neg] at h
    exact h
  have bound := (congrArg norm hid).trans_le (((norm_sub_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)).trans (add_le_add (add_le_add hM hK) hpx))
  have h := bound.trans_eq (show _ = (Kl + c * Kv + Kp) * (layerScale L k Ω x ^ 3)⁻¹ * β
    from by unfold c; ring)
  refine ⟨h, fun hr ↦ ?_⟩
  rwa [add_mulVec, Matrix.mul_assoc D R, ← mulVec_mulVec, hr, mulVec_zero, add_zero] at h

/-- Reduction of the curl bound for `A′₁ = A₀ + H₀ B` to (133), its source estimate,
and the value bound for `A₀`. Only the sum needs to obey the Landau condition (21).
The gauge contributions cancel before taking norms. The rate on the source and field
is retained, with rate zero giving the weighted sup estimate. -/
theorem exists_norm_half_curl_add_constrainedMinimizer_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ Kc Ka : ℝ, 0 ≤ Kc ∧ 0 ≤ Ka ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
    ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b K)
        (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      let v := fun b' ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
          (Qp.submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)
          ⟨b', Or.inl (mem_univ _)⟩
      let U := fun l ↦ 𝒜 (W l)
      let D := (torusDiffMatrix U).submatrix id
        (Subtype.val : {z : (ι → ZMod (towerSize L N K)) × κ // z.1 ∈ univ} → _)
      let R := multiscaleLandauProjection univ L k Ω U
        (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a
      let C := covariantCurlMatrix (Pi.single · 1) U
      ∀ c₀ : ι → ZMod (towerSize L N K),
      let w := fun y ↦ Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))
      ∀ (A₀ F : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (α φ : ℝ), 0 ≤ α →
        (torusHessianMatrix b τᵣ W + D * R * Dᴴ) *ᵥ A₀ = F →
        (∀ y, ‖euclideanField F y‖ ≤ φ * (layerScale L k Ω y.1 ^ 3)⁻¹ * w y.1) →
        (∀ y, ‖euclideanField A₀ y‖ ≤ α * (layerScale L k Ω y.1)⁻¹ * w y.1) →
        (R * Dᴴ) *ᵥ (A₀ + v) = 0 →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ (A₀ + v)) (x, ν)‖ ≤
          (φ + Ka * α) * (layerScale L k Ω x ^ 3)⁻¹ * w x +
            Kc * (layerScale L k Ω x ^ 3)⁻¹ * β := by
  obtain ⟨Kc, hc, εs, ϱs, νs, hεs, H⟩ :=
    exists_norm_half_curl_add_landau_constrainedMinimizer_le b τ htr hb (ι := ι) hL ha
  let Ka := 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * εs *
    (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
      2 ^ Fintype.card ι))) * ((L : ℝ) * Real.exp (2 * L * (Real.log L + lam)))
  have ha' : 0 ≤ Ka := by unfold Ka; positivity
  refine ⟨Kc, Ka, hc, ha', εs, max ϱs (4 * L), νs, hεs, ?_⟩
  intro N K _ k Ω hg hk hN ϱ hϱ hs W ε hε he hW Qb hQb Qp hQp B β hβ hB v U D R C
    c₀ w A₀ F α φ hα hEq hF hA hR x ν
  obtain ⟨hϱs, hϱL⟩ := max_le_iff.1 hϱ
  have hv := (H N K k Ω hg hk hN ϱ hϱs hs W ε hε he hW Qb hQb Qp hQp B β hβ hB x ν).1
  let J := ((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)
  let E := hessianCurlDefect b τ htr hb W
  have hd : ‖euclideanField (E *ᵥ A₀) (x, ν)‖ ≤
      Ka * α * (layerScale L k Ω x ^ 3)⁻¹ * w x := by
    have d := norm_euclideanField_hessianCurlDefect_mulVec_le_of_decay b τ htr hb hg hϱL hs W
      hεs.le (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right he (sq_nonneg _))) (-1)
      hlam hα c₀ A₀ (fun y ↦ by rw [_root_.zpow_neg_one]; exact hA y) (x, ν)
    rw [show (-1 : ℤ) - 2 = -((3 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast,
      show (-1 : ℤ).natAbs = 1 by decide, pow_one, Nat.cast_one, one_mul] at d
    exact d
  have hH : torusHessianMatrix b τᵣ W = J + E := (add_sub_cancel _ _).symm
  have hA₀ : (J + D * R * Dᴴ) *ᵥ A₀ = F - E *ᵥ A₀ := by
    rw [← hEq, hH, add_right_comm J E, add_mulVec _ E,
      add_sub_cancel_right]
  have hid : J *ᵥ (A₀ + v) = F - E *ᵥ A₀ + (J + D * R * Dᴴ) *ᵥ v := by
    rw [← hA₀, ← mulVec_add, add_mulVec, Matrix.mul_assoc D R, ← mulVec_mulVec, hR,
      mulVec_zero, add_zero]
  change ‖euclideanField (J *ᵥ (A₀ + v)) (x, ν)‖ ≤ _
  have hsub : euclideanField (F - E *ᵥ A₀) (x, ν) =
      euclideanField F (x, ν) - euclideanField (E *ᵥ A₀) (x, ν) := rfl
  rw [hid, euclideanField_add, hsub]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hF (x, ν)) hd)) hv)).trans_eq (by ring)

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_norm_half_curl_add_landau_constrainedMinimizer_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_half_curl_add_landau_constrainedMinimizer_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_half_curl_add_constrainedMinimizer_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_half_curl_add_constrainedMinimizer_le
