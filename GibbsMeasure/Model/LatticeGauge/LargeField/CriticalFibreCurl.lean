/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreSplitting

/-!
# `D*D A₀` from the equation (133) in the Landau gauge

T. Bałaban, CMP 102 (1985), 277, (133)–(136), p. 298: the conditions (19) on p. 281 bound both
`|D*D A|_{(-3)}` and `|Δ_{U₀} A|_{(-3)}`, while (136) states the second only. In the Landau gauge
`R D* v = 0` ((21); `R D* H = 0` by (45)), (133) gives `D*D v = F - Δ' v`, `F` its right-hand
side: `D*D v` is bounded with neither the curvature term nor `D P D*`. Readings of
`CriticalFibreSplitting`.

## Main results

* `half_curl_mulVec_eq_sub_of_hessian_landau_mulVec_eq`: `D*D v = F - Δ' v` if `R D* v = 0`.
* `norm_half_curl_mulVec_le_of_hessian_landau_mulVec_eq_of_decay`: the weighted bound on one
  geometry.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

section PrintObjects

open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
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

/-- **`D*D v = F - Δ' v` in the Landau gauge**: if `(Δ + D R D*) v = F` ((133)) and `R D* v = 0`,
then `½ Cᴴ C v = F - Δ' v`, `Δ' = Δ - ½ Cᴴ C`. -/
theorem half_curl_mulVec_eq_sub_of_hessian_landau_mulVec_eq (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    {v F : ((ι → ZMod n) × ι) × κ → ℂ}
    (hEq : (torusHessianMatrix b τᵣ W +
      (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ) *ᵥ v = F)
    (hR : (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
      ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          (ι → ZMod n) × κ))ᴴ) *ᵥ v = 0) :
    (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ v =
      F - hessianCurlDefect b τ htr hb W *ᵥ v := by
  have hH : torusHessianMatrix b τᵣ W =
      ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l))) +
        hessianCurlDefect b τ htr hb W :=
    (add_sub_cancel _ _).symm
  rw [Matrix.add_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hR, Matrix.mulVec_zero,
    add_zero, hH, Matrix.add_mulVec] at hEq
  exact eq_sub_of_add_eq hEq

/-- One geometry: on a geometry separated at `ϱ ≥ 4 L`, at plaquettes within `ε ℓ(p)⁻²` of `1`
(`0 ≤ ε ≤ ε₁`), if `(Δ + D R D*) v = F`, `R D* v = 0`, and `F`, `v` are bounded by `B ℓ⁻³`,
`B ℓ⁻¹` with decay `e^{-λ D(·, c₀)}`, `0 ≤ λ ≤ λ₁`, then
`‖(D*D v)(x, ν)‖ ≤ (1 + K₂) B ℓ(x)⁻³ e^{-λ D(x, c₀)}`, `K₂` the constant of `Δ'`. -/
theorem norm_half_curl_mulVec_le_of_hessian_landau_mulVec_eq_of_decay {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (W : LatticeLink (ι → ZMod n) ι → unitary A) {ε ε₁ : ℝ} (hε : 0 ≤ ε) (hεε₁ : ε ≤ ε₁)
    (hW : ∀ pl : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
        ε / layerScale L k Ω pl.site ^ 2)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) {lam lam₁ B : ℝ}
    (hlam : 0 ≤ lam) (hlam₁ : lam ≤ lam₁) (hB : 0 ≤ B) (c₀ : ι → ZMod n)
    {v F : ((ι → ZMod n) × ι) × κ → ℂ}
    (hEq : (torusHessianMatrix b τᵣ W +
      (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ) *
        multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
          (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
            (ι → ZMod n) × κ))ᴴ) *ᵥ v = F)
    (hF : ∀ y : (ι → ZMod n) × ι, ‖euclideanField F y‖ ≤
      B * layerScale L k Ω y.1 ^ (-3 : ℤ) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y.1 c₀)))
    (hv : ∀ y : (ι → ZMod n) × ι, ‖euclideanField v y‖ ≤
      B * layerScale L k Ω y.1 ^ (-1 : ℤ) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y.1 c₀)))
    (hR : (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
      ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} →
          (ι → ZMod n) × κ))ᴴ) *ᵥ v = 0)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ v) (x, ν)‖ ≤
      (1 + 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε₁ *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) * ((L : ℝ) * Real.exp (2 * L * (Real.log L + lam₁)))) * B *
        layerScale L k Ω x ^ (-3 : ℤ) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hε₁ : 0 ≤ ε₁ := hε.trans hεε₁
  have hℓE : 0 ≤ B * layerScale L k Ω x ^ (-3 : ℤ) *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)) :=
    mul_nonneg (mul_nonneg hB (zpow_nonneg (layerScale_pos (by omega) x).le _))
      (Real.exp_pos _).le
  have hℓ3 : layerScale L k Ω x ^ ((-1 : ℤ) - 2) = layerScale L k Ω x ^ (-3 : ℤ) := by
    norm_num
  have e1 : (-1 : ℤ).natAbs = 1 := by decide
  have hFx : ‖euclideanField F (x, ν)‖ ≤ B * layerScale L k Ω x ^ (-3 : ℤ) *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)) := hF (x, ν)
  have hD0 : ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) (x, ν)‖ ≤
      4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε *
        (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
          2 ^ Fintype.card ι))) *
        ((L : ℝ) ^ (-1 : ℤ).natAbs *
          Real.exp (2 * L * ((-1 : ℤ).natAbs * Real.log L + lam))) * B *
        layerScale L k Ω x ^ ((-1 : ℤ) - 2) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)) :=
    norm_euclideanField_hessianCurlDefect_mulVec_le_of_decay b τ htr hb hgeom hϱ hsep W hε hW
      (-1) hlam hB c₀ v hv (x, ν)
  rw [hℓ3] at hD0
  have hcD : (L : ℝ) ^ (-1 : ℤ).natAbs *
      Real.exp (2 * L * ((-1 : ℤ).natAbs * Real.log L + lam)) ≤
      (L : ℝ) * Real.exp (2 * L * (Real.log L + lam₁)) := by
    rw [e1, pow_one, Nat.cast_one, one_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (add_le_add_right hlam₁ _) (by positivity))) hL0
  have hP0 : (0 : ℝ) ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) := by
    positivity
  have hPκ : (0 : ℝ) ≤ Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
      2 ^ Fintype.card ι)) := by
    positivity
  have hmD := mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεε₁ hP0) hPκ)
    hcD (mul_nonneg (pow_nonneg hL0 _) (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg hP0 hε₁) hPκ)
  have hD := hD0.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right hmD hℓE))
  have hid : euclideanField ((((1 / 2 : ℝ) : ℂ) •
      ((covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))ᴴ *
        covariantCurlMatrix (Pi.single · 1) (fun l ↦ 𝒜 (W l)))) *ᵥ v) (x, ν) =
      euclideanField F (x, ν) - euclideanField (hessianCurlDefect b τ htr hb W *ᵥ v) (x, ν) := by
    rw [half_curl_mulVec_eq_sub_of_hessian_landau_mulVec_eq b τ htr hb L k Ω W Q' a hEq hR]
    ext i
    rfl
  rw [hid]
  refine (norm_sub_le _ _).trans ((add_le_add hFx hD).trans (le_of_eq ?_))
  ring

end PrintObjects

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.half_curl_mulVec_eq_sub_of_hessian_landau_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.half_curl_mulVec_eq_sub_of_hessian_landau_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.norm_half_curl_mulVec_le_of_hessian_landau_mulVec_eq_of_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_half_curl_mulVec_le_of_hessian_landau_mulVec_eq_of_decay
