/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FlatHessian
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeRegular
public import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Periodic scalar Landau bounds for normalized unitary matrix data

The invariant trace is `Re Tr / card n`, hence has value one on the identity.
Scaling the native Hermitian basis by `sqrt (card n)` supplies its orthonormal basis.
The periodic scalar O-3 / (44.5) endpoints therefore require no trace or basis hypotheses.
For `U(n)` the self-adjoint convention for its Lie algebra is the full Hermitian space,
by `Unitary.mem_lieAlgebra_top_iff`; its complexification is the full matrix algebra by
`Unitary.complexLieAlgebra_top`.
For a proper compact matrix subgroup these ambient estimates apply to fields in its
invariant Lie subspace by inclusion; preservation of that subspace is a separate assertion.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

/-- The real matrix trace divided by the dimension is normalized on the identity. -/
theorem normalized_reTrace_one (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    let τ := (Fintype.card n : ℝ)⁻¹ • LatticeGauge.reTrace n
    τ 1 = 1 := by
  simp [LatticeGauge.reTrace_apply, Matrix.trace_one,
    Fintype.card_ne_zero]

/-- Scaling the native Hermitian basis by the square root of the dimension makes it
orthonormal for the normalized real trace. -/
theorem normalized_reTrace_hermitianBasis_mul
    (n : Type*) [Fintype n] [LinearOrder n] [Nonempty n] (p q : n × n) :
    let r : ℝˣ := Units.mk0 (Real.sqrt (Fintype.card n))
      (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
    let b := (Matrix.hermitianBasis (n := n)).unitsSMul (fun _ ↦ r)
    let τ := (Fintype.card n : ℝ)⁻¹ • LatticeGauge.reTrace n
    τ ((b p : Matrix n n ℂ) * b q) = if p = q then 1 else 0 := by
  dsimp only
  rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply]
  simp only [selfAdjoint.val_smul, Units.smul_def, Units.val_mk0,
    smul_mul_assoc, mul_smul_comm,
    map_smul, _root_.smul_apply, smul_eq_mul]
  rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_mul,
    LatticeGauge.reTrace_apply, Matrix.re_trace_hermitianBasis_mul]

/-- Cyclicity of the normalized real trace follows from cyclicity of the matrix trace. -/
theorem normalized_reTrace_mul_comm (n : Type*) [Fintype n]
    (X Y : Matrix n n ℂ) :
    ((Fintype.card n : ℝ)⁻¹ • reTrace n) (X * Y) =
      ((Fintype.card n : ℝ)⁻¹ • reTrace n) (Y * X) := by
  exact congrArg (fun r : ℝ ↦ (Fintype.card n : ℝ)⁻¹ * r) (reTrace_mul_comm X Y)

/-- Both periodic scalar O-3 bounds for `U(n)`, with normalized trace and the
scaled native Hermitian basis. All trace and orthonormality hypotheses are derived. -/
theorem exists_landau_unitaryMatrix_algebra_bounds_explicit_of_plaquette
    (ι n : Type*) [Fintype ι] [LinearOrder ι] [Fintype n] [LinearOrder n] [Nonempty n]
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let r : ℝˣ := Units.mk0 (Real.sqrt (Fintype.card n))
      (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
    let b := (Matrix.hermitianBasis (n := n)).unitsSMul (fun _ ↦ r)
    let τ := (Fintype.card n : ℝ)⁻¹ • reTrace n
    let ρ := selfAdjoint.adjointColour b τ (normalized_reTrace_mul_comm n)
      (normalized_reTrace_hermitianBasis_mul n)
    ∃ t₀ K₂ C_G₀ C_G₂ C_J ϱ ε₁ : ℝ,
      0 < t₀ ∧ 0 ≤ K₂ ∧ 0 ≤ C_G₀ ∧ 0 ≤ C_G₂ ∧ 0 ≤ C_J ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix n n ℂ)) : (Matrix n n ℂ)) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ w : (ι → ZMod (towerSize L N K)) → ℝ,
      (∀ y z, |w y - w z| ≤ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z) →
      ∀ (Y : ((ι → ZMod (towerSize L N K)) × ι) → selfAdjoint (Matrix n n ℂ)) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖(Y (z, μ) : (Matrix n n ℂ))‖ ≤ H * Real.exp (-(t * w z))) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        layerScale L k Ω p.site ^ 2 *
          ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : (Matrix n n ℂ))) p‖ ≤
            H * Real.exp (-(t * w p.site))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × (n × n) ↦
        (b.repr (Y p.1) p.2 : ℂ)
      let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
      let G := (multiscaleOperatorW (ρ ∘ U) Q (balabanCellWeight L k Ω a))⁻¹
      let R := multiscaleLandauProjection univ L k Ω (ρ ∘ U) Q a
      let u := G *ᵥ (fun p ↦ (R *ᵥ
        (fun y ↦ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h) y.1)) ⟨p, mem_univ _⟩)
      let φ := fun z ↦ ∑ i, u (z, i) • (b i : (Matrix n n ℂ))
      let d := Fintype.card ι
      let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
      let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
        (1 + a) * (1 + H_d) * (1 + K₂) *
          Real.exp (t * ((4 * d + 5) * (L : ℝ)))
      let C_q := 2 * C₀ * (Fintype.card (n × n) : ℝ) ^ 3 * Real.exp (2 * t * d)
      let A₀ := 2 * C₀ + C_G₀ * C_G₂ * C_q * C_J
      Real.exp (t * w x) * ‖φ x‖ ≤ A₀ * H ∧
        ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
          ‖unitaryConj (U ⟨x, μ⟩) (φ (x + Pi.single μ 1)) - φ x‖ ≤ A₀ * H := by
  exact exists_landau_balaban_algebra_bounds_explicit_of_plaquette ι (n × n)
    ((Matrix.hermitianBasis (n := n)).unitsSMul (fun _ ↦
      Units.mk0 (Real.sqrt (Fintype.card n))
        (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'))
    ((Fintype.card n : ℝ)⁻¹ • reTrace n) (normalized_reTrace_mul_comm n)
    (normalized_reTrace_hermitianBasis_mul n) hL ha

/-- Both periodic scalar O-3 bounds for `U(n)`, with normalized trace and the
scaled native Hermitian basis. All trace and orthonormality hypotheses are derived. -/
theorem exists_landau_unitaryMatrix_algebra_bounds_of_mem_domainRegularSet
    (ι n : Type*) [Fintype ι] [LinearOrder ι] [Fintype n] [LinearOrder n] [Nonempty n]
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let r : ℝˣ := Units.mk0 (Real.sqrt (Fintype.card n))
      (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
    let b := (Matrix.hermitianBasis (n := n)).unitsSMul (fun _ ↦ r)
    let τ := (Fintype.card n : ℝ)⁻¹ • reTrace n
    let ρ := selfAdjoint.adjointColour b τ (normalized_reTrace_mul_comm n)
      (normalized_reTrace_hermitianBasis_mul n)
    ∃ t₀ K₂ C_G₀ C_G₂ C_J ϱ₀ ε₁ : ℝ,
      0 < t₀ ∧ 0 ≤ K₂ ∧ 0 ≤ C_G₀ ∧ 0 ≤ C_G₂ ∧ 0 ≤ C_J ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k M : ℕ) (ϱ : ℝ)
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K M ϱ Ω → k ≤ K → ϱ₀ ≤ ϱ →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (ε εl : ℕ → ℝ) (ε₀ : ℝ),
      0 ≤ ε₀ → ε₀ ≤ ε₁ → (∀ j ≤ k, ε j ≤ ε₀) →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ),
      U ∈ domainRegularSet (Pi.single · 1)
        (current (Pi.single · 1) (ContinuousLinearMap.id ℂ _) 1) L ε εl Ω k Set.univ →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ v : ι → ZMod (towerSize L N K),
      let w := fun z : ι → ZMod (towerSize L N K) ↦ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z v
      ∀ (Y : ((ι → ZMod (towerSize L N K)) × ι) → selfAdjoint (Matrix n n ℂ)) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖(Y (z, μ) : (Matrix n n ℂ))‖ ≤ H * Real.exp (-(t * w z))) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        layerScale L k Ω p.site ^ 2 *
          ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : (Matrix n n ℂ))) p‖ ≤
            H * Real.exp (-(t * w p.site))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × (n × n) ↦
        (b.repr (Y p.1) p.2 : ℂ)
      let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
      let G := (multiscaleOperatorW (ρ ∘ U) Q (balabanCellWeight L k Ω a))⁻¹
      let R := multiscaleLandauProjection univ L k Ω (ρ ∘ U) Q a
      let u := G *ᵥ (fun p ↦ (R *ᵥ
        (fun y ↦ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h) y.1)) ⟨p, mem_univ _⟩)
      let φ := fun z ↦ ∑ i, u (z, i) • (b i : (Matrix n n ℂ))
      let d := Fintype.card ι
      let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
      let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
        (1 + a) * (1 + H_d) * (1 + K₂) *
          Real.exp (t * ((4 * d + 5) * (L : ℝ)))
      let C_q := 2 * C₀ * (Fintype.card (n × n) : ℝ) ^ 3 * Real.exp (2 * t * d)
      let A₀ := 2 * C₀ + C_G₀ * C_G₂ * C_q * C_J
      Real.exp (t * w x) * ‖φ x‖ ≤ A₀ * H ∧
        ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
          ‖unitaryConj (U ⟨x, μ⟩) (φ (x + Pi.single μ 1)) - φ x‖ ≤ A₀ * H := by
  obtain ⟨t₀, K₂, C₀, C₂, J, r₀, ε₁, ht₀, hK₂, hC₀, hC₂, hJ, hε₁, hmain⟩ :=
    exists_landau_balaban_algebra_bounds_of_mem_domainRegularSet ι (n × n)
      ((Matrix.hermitianBasis (n := n)).unitsSMul (fun _ ↦
        Units.mk0 (Real.sqrt (Fintype.card n))
          (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'))
      ((Fintype.card n : ℝ)⁻¹ • reTrace n) (normalized_reTrace_mul_comm n)
      (normalized_reTrace_hermitianBasis_mul n) hL ha
  refine ⟨t₀, K₂, C₀, C₂, J, r₀, ε₁, ht₀, hK₂, hC₀, hC₂, hJ, hε₁,
    fun N K _ k M ϱ Ω hΩ hkK hϱ o ho ho' F hF ↦ ?_⟩
  exact hmain N K k M ϱ Ω hΩ hkK hϱ o ho ho' F hF (ContinuousLinearMap.id ℂ _)

/-- Periodic scalar O-3 / (44.5) for `U(n)` with its normalized trace and the
corresponding scaled Hermitian basis; no trace or basis assumptions remain. -/
theorem exists_landauGaugeFix_unitaryMatrix_covariantCurlScaling_bounds_of_mem_domainRegularSet
    (ι n : Type*) [Fintype ι] [LinearOrder ι] [Fintype n] [LinearOrder n] [Nonempty n]
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let r : ℝˣ := Units.mk0 (Real.sqrt (Fintype.card n))
      (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
    let b := (Matrix.hermitianBasis (n := n)).unitsSMul (fun _ ↦ r)
    let τ := (Fintype.card n : ℝ)⁻¹ • reTrace n
    let ρ := selfAdjoint.adjointColour b τ (normalized_reTrace_mul_comm n)
      (normalized_reTrace_hermitianBasis_mul n)
    ∃ t₀ K₂ C_G₀ C_G₂ C_J ϱ₀ ε₁ : ℝ,
      0 < t₀ ∧ 0 ≤ K₂ ∧ 0 ≤ C_G₀ ∧ 0 ≤ C_G₂ ∧ 0 ≤ C_J ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k M : ℕ) (ϱ : ℝ)
        (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K M ϱ Ω → k ≤ K → ϱ₀ ≤ ϱ →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (ε εl : ℕ → ℝ) (ε₀ : ℝ),
      0 ≤ ε₀ → ε₀ ≤ ε₁ → (∀ j ≤ k, ε j ≤ ε₀) →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ),
      U ∈ domainRegularSet (Pi.single · 1)
        (current (Pi.single · 1) (ContinuousLinearMap.id ℂ _) 1) L ε εl Ω k Set.univ →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ v : ι → ZMod (towerSize L N K),
      let w := fun z : ι → ZMod (towerSize L N K) ↦ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z v
      ∀ Y : ((ι → ZMod (towerSize L N K)) × ι) → selfAdjoint (Matrix n n ℂ),
      let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
      let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × (n × n) ↦
        (b.repr (Y p.1) p.2 : ℂ)
      let u := fun p ↦ (multiscaleLandauGauge univ L k Ω (ρ ∘ U) Q a *ᵥ h) ⟨p, mem_univ _⟩
      let φ := fun x ↦ ∑ i, u (x, i) • (b i : (Matrix n n ℂ))
      let sc := fun x ↦ (layerScale L k Ω x)⁻¹
      let S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) (Matrix n n ℂ) :=
        { covariantCurlScaling (Pi.single · 1) U sc
          (fun x ↦ inv_pos.2 (layerScale_pos (by omega) x)) with
        weight := fun l ↦ Real.exp (t * w l.site) / sc l.site
        weight_pos := fun l ↦ div_pos (Real.exp_pos _) (inv_pos.2 (layerScale_pos (by omega) _))
        derWeight := fun p ↦ Real.exp (t * w p.site) / sc p.site ^ 2
        derWeight_nonneg := fun p ↦
          div_nonneg (Real.exp_pos (t * w p.site)).le (sq_nonneg (sc p.site)) }
      let d := Fintype.card ι
      let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
      let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
        (1 + a) * (1 + H_d) * (1 + K₂) *
          Real.exp (t * ((4 * d + 5) * (L : ℝ)))
      let C_q := 2 * C₀ * (Fintype.card (n × n) : ℝ) ^ 3 * Real.exp (2 * t * d)
      let A₀ := 2 * C₀ + C_G₀ * C_G₂ * C_q * C_J
      ‖ScaledSup.ofFun S (fun l ↦ (Y (l.site, l.dir) : (Matrix n n ℂ)) -
        (unitaryConj (U l) (φ (l.target (Pi.single · 1))) - φ l.site))‖ ≤
          max (1 + A₀) (1 + 2 * ε₀ * A₀) *
            ‖ScaledSup.ofFun S (fun l ↦ (Y (l.site, l.dir) : (Matrix n n ℂ)))‖ := by
  obtain ⟨t₀, K₂, C₀, C₂, J, r₀, ε₁, ht₀, hK₂, hC₀, hC₂, hJ, hε₁, hmain⟩ :=
    exists_landauGaugeFix_covariantCurlScaling_bounds_of_mem_domainRegularSet ι (n × n)
      ((Matrix.hermitianBasis (n := n)).unitsSMul (fun _ ↦
        Units.mk0 (Real.sqrt (Fintype.card n))
          (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'))
      ((Fintype.card n : ℝ)⁻¹ • reTrace n) (normalized_reTrace_mul_comm n)
      (normalized_reTrace_hermitianBasis_mul n) hL ha
  refine ⟨t₀, K₂, C₀, C₂, J, r₀, ε₁, ht₀, hK₂, hC₀, hC₂, hJ, hε₁,
    fun N K _ k M ϱ Ω hΩ hkK hϱ o ho ho' F hF ↦ ?_⟩
  exact hmain N K k M ϱ Ω hΩ hkK hϱ o ho ho' F hF (ContinuousLinearMap.id ℂ _)

end LatticeGauge.Multiscale
