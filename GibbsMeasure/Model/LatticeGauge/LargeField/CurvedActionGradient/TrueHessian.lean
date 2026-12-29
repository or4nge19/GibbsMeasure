/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.FunctionalGradient
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauMinimizerLinearizingBound
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ConstrainedGreenWard

/-!
# The Hessian `Δ` in the gradient of the chart functional

T. Bałaban, CMP 102 (1985), 277, (127)–(128), p. 297: the critical equation (128) is that of the
functional with `Δ`, not `Δ_π`, and its source is `J - Δ^{(2)} A′ + V′(A′)`, the gradient of
`𝔉(B) = 𝒜(T (B - H D(B)))` minus `Δ A′`. On the Landau gauge this is the gradient (98) of the
functional (80) at `Δ_π`, plus `J`, minus the second jet of the current, minus `⟨Δ'_π H D(A′), ·⟩`.

## Main results

* `fderiv_fderiv_wilsonActionC_zero_apply_eq_dotProduct_torusHessianMatrix`:
  `𝒜″(0) Z Z′ = v(Z) ⬝ Δ v(Z′)` for complex fields.
* `fderiv_weightedWilsonActionC_comp_sub_eq_remainderFunctional_add`: `𝔉′ - Δ` through the
  functional (80) at any symmetric `P`.
* `exists_norm_hessianGaugeDefect_retainedLift_le`,
  `exists_norm_hessianGaugeDefect_linearizingMap_le_sq`: the first bound of (139) at the lift of
  `H_π` and at `B = D(A′)`.
* `dotProduct_hessianGaugeDefect_mulVec_eq_zero_of_mulVec_eq`: `⟨u, Δ'_π v⟩ = 0` on the Landau
  gauge; `one_sub_mul_multiscaleLandauGauge_mulVec_eq_self_of_landau`,
  `one_sub_mul_multiscaleLandauGauge_mulVec_retainedLift_eq`: `R D* v = 0` and the lift
  of `H_π` are fixed by the Landau pullback.
* `fderiv_comp_sub_sub_hessian_eq_of_landau`: the source of (128) on the Landau gauge.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge

/-- **The Hessian of the action at `0` is the Hessian matrix on the complex coordinates**: at a
unitary background, `𝒜″(0) Z Z′ = v(Z) ⬝ H v(Z′)` for all complex fields `Z`, `Z′`, `v` the
coordinates of `b.ofSelfAdjoint` and `H` the Hessian matrix at the real part of `τ`. -/
theorem fderiv_fderiv_wilsonActionC_zero_apply_eq_dotProduct_torusHessianMatrix
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) (Z Z' : LatticeLink (ι → ZMod n) ι → A) :
    fderiv ℂ (fderiv ℂ (wilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W)) 0 Z Z' =
      (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (torusHessianMatrix b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))) W *ᵥ
          fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2) := by
  have hτstar : ∀ z, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star z) =
      starRingEnd ℂ ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) z) :=
    map_star_of_forall_mul_star_nonneg _ fun z ↦ map_nonneg τ (mul_star_self_nonneg z)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : (LatticeLink (ι → ZMod n) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] ℂ, Δ = fderiv ℂ (fderiv ℂ (wilsonActionC
        (Pi.single · 1) (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W)) 0 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      M = torusHessianMatrix b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))) W := ⟨_, rfl⟩
  rw [← hΔ, ← hM]
  have hs : ∀ f : ((ι → ZMod n) × ι) × κ → ℝ,
      star (fun r ↦ (f r : ℂ)) = fun r ↦ (f r : ℂ) := fun f ↦ funext fun r ↦ by simp
  have hreal : ∀ Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A,
      (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
        (M *ᵥ fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      Δ (fun l ↦ (Y l : A)) (fun l ↦ (Y l : A)) := fun Y ↦ by
    have h1 := star_dotProduct_torusHessianMatrix_mulVec b (Complex.reCLM.comp
      (ContinuousLinearMap.restrictScalars ℝ
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))) W Y
    have h2 := fderiv_fderiv_wilsonActionC_zero_apply_coe_eq_backgroundHessian (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) hτstar W Y
    rw [hs, ← hM] at h1
    rw [hΔ]
    exact h1.trans h2.symm
  have hc : ∀ Z : LatticeLink (ι → ZMod n) ι → A,
      (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) =
        (fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (realPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) +
        Complex.I • fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ) := fun Z ↦ funext fun r ↦ by
    rw [Module.Basis.ofSelfAdjoint_repr_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hquad : ∀ Z : LatticeLink (ι → ZMod n) ι → A,
      (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (M *ᵥ fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) =
      Δ Z Z := fun Z ↦ by
    have e1 := hreal (fun l ↦ realPart (Z l))
    have e2 := hreal (fun l ↦ imaginaryPart (Z l))
    have e3 := hreal (fun l ↦ realPart (Z l) + imaginaryPart (Z l))
    have hc3 : (fun r : ((ι → ZMod n) × ι) × κ ↦
        ((b.repr (realPart (Z ⟨r.1.1, r.1.2⟩) + imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) :
          ℂ)) =
        (fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (realPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) +
          fun r : ((ι → ZMod n) × ι) × κ ↦
            ((b.repr (imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ) := by
      funext r
      simp
    have hf3 : (fun l ↦ ((realPart (Z l) + imaginaryPart (Z l) : selfAdjoint A) : A)) =
        (fun l ↦ ((realPart (Z l) : selfAdjoint A) : A)) +
          fun l ↦ ((imaginaryPart (Z l) : selfAdjoint A) : A) := by
      funext l
      simp
    have hZ : ((fun l ↦ ((realPart (Z l) : selfAdjoint A) : A)) +
        Complex.I • fun l ↦ ((imaginaryPart (Z l) : selfAdjoint A) : A)) = Z := by
      funext l
      simp [realPart_add_I_smul_imaginaryPart]
    beta_reduce at e1 e2 e3
    rw [hc3, hf3] at e3
    have key := add_I_smul_dotProduct_mulVec_eq_of_add M Δ e1 e2 e3
    rw [hZ] at key
    rw [hc Z]
    exact key
  have hsymΔ : ∀ Z₁ Z₂ : LatticeLink (ι → ZMod n) ι → A, Δ Z₁ Z₂ = Δ Z₂ Z₁ := by
    have h := ((analyticAt_wilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W 0).contDiffAt
        (n := ⊤)).isSymmSndFDerivAt_of_omega
    rw [hΔ]
    exact fun Z₁ Z₂ ↦ h Z₁ Z₂
  have hsymM : M.IsSymm := by
    rw [hM]
    exact (isHermitian_torusHessianMatrix b _ W).isSymm_of_map_starRingEnd
      (map_starRingEnd_torusHessianMatrix b _ W)
  have hadd : (fun r : ((ι → ZMod n) × ι) × κ ↦
      b.ofSelfAdjoint.repr ((Z + Z') ⟨r.1.1, r.1.2⟩) r.2) =
      (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) +
        fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2 := by
    funext r
    simp only [Pi.add_apply, map_add, Finsupp.add_apply]
  have hZZ := hquad (Z + Z')
  have hZ1 := hquad Z
  have hZ2 := hquad Z'
  have hcomm := hsymM.dotProduct_mulVec_comm
    (x := fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2)
    (y := fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)
  have hΔc := hsymΔ Z Z'
  rw [hadd, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct] at hZZ
  simp only [map_add, _root_.add_apply] at hZZ
  linear_combination (-1 / 2 : ℂ) * hZZ + (1 / 2 : ℂ) * hZ1 + (1 / 2 : ℂ) * hZ2 -
    (1 / 2 : ℂ) * hcomm + (1 / 2 : ℂ) * hΔc

/-- **The gradient of `𝒜(T (B - H D(B)))` minus the Hessian term, through the functional (80) at
any symmetric `P`**: with `Δ = 𝒜″(0)` and `V_P` the functional (80) at `P`,
`𝔉′(B) δ - Δ (T B) (T δ) = V_P′(B) δ + J (T δ) - J (T H Q(B, δ)) - (Δ - P)(T B)(T H D′(B) δ)
- (Δ - P)(T H D(B))(T δ) + (Δ - P)(T H D(B))(T H D′(B) δ)`: the source `J - Δ^{(2)} B + V′(B)` of
the critical equation (128) when the last three terms vanish. An identity. -/
theorem fderiv_weightedWilsonActionC_comp_sub_eq_remainderFunctional_add
    {X ι A Γ E Y : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
    [LinearOrder ι] [Group Γ] [MulAction Γ A] [IsScalarTower Γ A A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] (e : ι → X) (τ : A →L[ℂ] ℂ)
    (c : LatticePlaquette X ι → ℂ) (W : LatticeLink X ι → Γ)
    (T : E →L[ℂ] (LatticeLink X ι → A)) (H : Y →L[ℂ] E) (Q : E →L[ℂ] E →L[ℂ] Y)
    (hQ : ∀ x y, Q x y = Q y x)
    (P : (LatticeLink X ι → A) →L[ℂ] (LatticeLink X ι → A) →L[ℂ] ℂ) (hP : ∀ x y, P x y = P y x)
    {D : E → Y} {B : E} (hD : DifferentiableAt ℂ D B) (δ : E) :
    fderiv ℂ (fun B ↦ weightedWilsonActionC e τ c W (T (B - H (D B)))) B δ -
        fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T B) (T δ) =
      fderiv ℂ (fun B ↦ weightedWilsonActionC e τ c W 0 +
          fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) +
          (1 / 2 : ℂ) * P (T (B - H (D B))) (T (B - H (D B))) +
          (weightedWilsonActionC e τ c W (T (B - H (D B))) - weightedWilsonActionC e τ c W 0 -
            fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (B - H (D B))) -
            (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0
              (T (B - H (D B))) (T (B - H (D B)))) -
          weightedWilsonActionC e τ c W 0 - fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T B) -
          (1 / 2 : ℂ) * (P (T B) (T B) -
            fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B B))))) B δ +
        fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T δ) -
        fderiv ℂ (weightedWilsonActionC e τ c W) 0 (T (H (Q B δ))) -
        (fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T B) (T (H (fderiv ℂ D B δ))) -
          P (T B) (T (H (fderiv ℂ D B δ)))) -
        (fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T (H (D B))) (T δ) -
          P (T (H (D B))) (T δ)) +
        (fderiv ℂ (fderiv ℂ (weightedWilsonActionC e τ c W)) 0 (T (H (D B)))
            (T (H (fderiv ℂ D B δ))) -
          P (T (H (D B))) (T (H (fderiv ℂ D B δ)))) := by
  obtain ⟨ℓ₁, h₁, hℓ₁⟩ :=
    exists_hasFDerivAt_weightedWilsonActionC_comp_sub_eq_add_remainder e τ c W T H Q hD
  obtain ⟨ℓ₂, h₂, hℓ₂⟩ :=
    exists_hasFDerivAt_weightedWilsonActionC_remainderFunctional_eq e τ c W T H Q hQ P hP hD
  have hD3 : fderiv ℂ (fun y ↦ D y - (1 / 2 : ℂ) • Q y y) B δ = fderiv ℂ D B δ - Q B δ := by
    have h3 : HasFDerivAt (fun y ↦ D y - (1 / 2 : ℂ) • Q y y)
        (fderiv ℂ D B - (1 / 2 : ℂ) • ((Q B).comp (ContinuousLinearMap.id ℂ E) + Q.flip B)) B :=
      hD.hasFDerivAt.fun_sub ((Q.hasFDerivAt.clm_apply (hasFDerivAt_id B)).fun_const_smul
        (1 / 2 : ℂ))
    rw [h3.fderiv]
    simp only [_root_.sub_apply, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, hQ δ B]
    rw [← two_smul ℂ (Q B δ), smul_smul]
    norm_num
  rw [h₁.fderiv, h₂.fderiv, hℓ₁ δ, hℓ₂ δ, hD3]
  ring

end LatticeGauge

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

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

/-- **The first bound of (139) at the lift of `H_π`**: with the constants chosen before the
volume, on every domain sequence at every background with plaquettes within `ε ℓ(p)⁻²` of `1` and
current at most `ε_J ℓ⁻³`, `ε, ε_J ≤ ε_*`, the lift `H` of `H_π` has
`ℓ(x)³ ‖(Δ'_π v(H w))(x, ν)‖ ≤ K ‖w‖` for every datum `w` on the retained rows. Proof:
`repr_toFun_retainedLift_eq_mulVec_extend`, `sqrt_sum_norm_sq_extend_repr_le` and
`exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le_of_sup` at `k = K`. -/
theorem exists_norm_hessianGaugeDefect_retainedLift_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
        (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
        (x : ι → ZMod (towerSize L N K)) (ν : ι),
        layerScale L K Ω x ^ 3 * ‖euclideanField (hessianGaugeDefect L K Ω b τ htr hb W Q' a *ᵥ
          fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) ⟨r.1.1, r.1.2⟩) r.2)
          (x, ν)‖ ≤ Kc * ‖w‖ := by
  obtain ⟨C₀, C₁, hC₀, hC₁, ε₉, εJ₉, ϱ₉, ν₉, hε₉, hεJ₉, H₉⟩ :=
    exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨Cb, hCb, hrepr⟩ := Module.Basis.exists_sqrt_sum_norm_sq_repr_le b.ofSelfAdjoint
  have hm : 0 < min ε₉ εJ₉ := lt_min hε₉ hεJ₉
  refine ⟨(C₀ + C₁ * min ε₉ εJ₉) * min ε₉ εJ₉ * Cb, by positivity, min ε₉ εJ₉, ϱ₉, ν₉, hm,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ S w x ν ↦ ?_⟩
  have hlift := repr_toFun_retainedLift_eq_mulVec_extend b hΩ W hQb rfl _ hH₀ S w
  rw [hlift]
  have h := H₉ N K K Ω hΩ.isMultiscaleGeometry le_rfl hN ϱ hϱ hΩ.separated_of_one_le W ε hε0
    (hεs.trans (min_le_left _ _)) hW εJ hεJ0 (hεJs.trans (min_le_right _ _)) hJ Qb hQb Wb hWb Q'
    hQ' D hD Rℓ hRℓ _ rfl _ (Cb * ‖w‖) (mul_nonneg hCb (norm_nonneg _))
    (fun u ↦ sqrt_sum_norm_sq_extend_repr_le b hΩ hCb hrepr w u) x ν
  have hℓ := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
  have hc : (C₀ + C₁ * εJ) * εJ ≤ (C₀ + C₁ * min ε₉ εJ₉) * min ε₉ εJ₉ :=
    mul_le_mul (add_le_add le_rfl (mul_le_mul_of_nonneg_left hεJs hC₁)) hεJs hεJ0
      (add_nonneg hC₀ (mul_nonneg hC₁ hm.le))
  have key : ∀ t X Y : ℝ, t ≠ 0 → t * (X * t⁻¹ * Y) = X * Y := fun t X Y ht ↦ by
    field_simp
  have hY : 0 ≤ Cb * ‖w‖ := mul_nonneg hCb (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left h (pow_nonneg hℓ.le 3)).trans ?_
  rw [key (layerScale L K Ω x ^ 3) ((C₀ + C₁ * εJ) * εJ) (Cb * ‖w‖) (pow_ne_zero 3 hℓ.ne')]
  calc (C₀ + C₁ * εJ) * εJ * (Cb * ‖w‖) ≤
        (C₀ + C₁ * min ε₉ εJ₉) * min ε₉ εJ₉ * (Cb * ‖w‖) := mul_le_mul_of_nonneg_right hc hY
    _ = (C₀ + C₁ * min ε₉ εJ₉) * min ε₉ εJ₉ * Cb * ‖w‖ := by ring


/-- **The first bound of (139) at `B = D(A′)`, in the norm (43)**: with the constants chosen before
the volume, on every domain sequence at every background with plaquettes within `ε ℓ(p)⁻²` of `1`
and current at most `ε_J ℓ⁻³`, on the covariant jet space `S` of (43), the lift `H` of `H_π` and
the linearising map `D` of the chart have `ℓ(x)³ ‖(Δ'_π v(H D(A′)))(x, ν)‖ ≤ K ‖A′‖²` for
`‖A′‖ < r`. Proof: `exists_norm_hessianGaugeDefect_retainedLift_le` at `w = D(A′)` and (55) of the
chart (`exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette`). -/
theorem exists_norm_hessianGaugeDefect_linearizingMap_le_sq [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ K₈ r₃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ K₈ ∧ 0 < r₃ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z)
          (retainedLift S b (retainedBonds L N K Ω) H₀)
        ∀ A' ∈ Metric.ball (0 : ScaledSup S) r₃, ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          layerScale L K Ω x ^ 3 * ‖euclideanField
            (hessianGaugeDefect L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
                (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ (Dl A'))
                  ⟨r.1.1, r.1.2⟩) r.2) (x, ν)‖ ≤ K₈ * ‖A'‖ ^ 2 := by
  obtain ⟨Kc, hKc, ε₁, ϱ₁, ν₁, hε₁, H₁⟩ :=
    exists_norm_hessianGaugeDefect_retainedLift_le b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨μ, B₀, B₁, η₀, η₁, C₂, C, r₃, εs, εJs, ϱs, νs, -, -, -, -, -, hC₂, -, hr₃, hεs, hεJs,
    H₂⟩ := exists_linearizingMap_retainedLift_spec_covariantGrad_of_plaquette b τ htr hb
      (ι := ι) (κ := κ) hL ha proj hproj
  refine ⟨Kc * (4 * C₂), r₃, min ε₁ εs, min ε₁ εJs, max ϱ₁ ϱs, max ν₁ νs,
    mul_nonneg hKc (mul_nonneg (by norm_num) hC₂), hr₃, lt_min hε₁ hεs, lt_min hε₁ hεJs,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs' hW εJ hεJ0 hεJs' hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ S hS A' hA' x ν ↦ ?_⟩
  have hspec := H₂ N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ ((le_max_right _ _).trans hϱ) W ε
    hε0 (hεs'.trans (min_le_right _ _)) hW εJ hεJ0 (hεJs'.trans (min_le_right _ _)) hJ Qb hQb
    Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S hS
  have h55 := (hspec.2.2.2.2.2.1 A' hA').2.1
  obtain ⟨S₀, -⟩ : ∃ S₀ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A, True :=
    ⟨⟨fun _ ↦ 1, fun _ ↦ one_pos, fun _ ↦ 0, fun _ ↦ le_rfl, 0⟩, trivial⟩
  have he : ∀ w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
      ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) =
        ScaledSup.toFun (retainedLift S₀ b (retainedBonds L N K Ω) H₀ w) := fun w ↦
    funext fun l ↦ (retainedLift_apply S b _ H₀ w l).trans (retainedLift_apply S₀ b _ H₀ w l).symm
  rw [he]
  refine (H₁ N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W ε
    hε0 (hεs'.trans (min_le_left _ _)) hW εJ hεJ0 (hεJs'.trans (min_le_left _ _)) hJ Qb hQb Wb
    hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S₀ _ x ν).trans ?_
  exact (mul_le_mul_of_nonneg_left h55 hKc).trans_eq (by ring)

/-- **`Δ'_π` vanishes as a bilinear form on the Landau gauge** (T. Bałaban, CMP 99 (1985), 389,
(3.119)–(3.120): `⟨A, Δ_π A′⟩ = ⟨A, Δ A′⟩` on `R D* A = R D* A′ = 0`, complex and bilinear): for a
real averaging `Q'`, if `u` and `v` are fixed by the Landau pullback `Π = 1 - D 𝖵`, `𝖵` the Landau
gauge function, then `u ⬝ Δ'_π v = 0`. -/
theorem dotProduct_hessianGaugeDefect_mulVec_eq_zero_of_mulVec_eq {n : ℕ} [NeZero n] (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ' : Q'.map (starRingEnd ℂ) = Q')
    (a : ℝ) {u v : ((ι → ZMod n) × ι) × κ → ℂ}
    (hu : (1 - (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val *
      multiscaleLandauGauge univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a) *ᵥ u = u)
    (hv : (1 - (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val *
      multiscaleLandauGauge univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a) *ᵥ v = v) :
    u ⬝ᵥ (hessianGaugeDefect L k Ω b τ htr hb W Q' a *ᵥ v) = 0 := by
  have hU := fun (l : LatticeLink (ι → ZMod n) ι) (i j : κ) ↦
    starRingEnd_adjointColour_apply_single_eq b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb
      (W l) i j
  have hPi : Matrix.map ((1 : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) -
      (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val *
        multiscaleLandauGauge univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a) (starRingEnd ℂ) =
      1 - (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val *
        multiscaleLandauGauge univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a := by
    simp only [Matrix.map_sub (starRingEnd ℂ) (map_sub (starRingEnd ℂ)),
      Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _), Matrix.map_mul, ← submatrix_map,
      map_starRingEnd_torusDiffMatrix hU, map_starRingEnd_multiscaleLandauGauge univ hU hQ' a]
  have h := Matrix.dotProduct_conjTranspose_mul_mul_mulVec_eq_of_map_starRingEnd
    (X := torusHessianMatrix b τᵣ W) hPi hu hv
  have h' : u ⬝ᵥ (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ v) =
      u ⬝ᵥ (torusHessianMatrix b τᵣ W *ᵥ v) := h
  change u ⬝ᵥ ((torusHessianMatrix b τᵣ W - gaugeComplementHessian L k Ω b τ htr hb W Q' a) *ᵥ
    v) = 0
  rw [sub_mulVec, dotProduct_sub, h', sub_self]

/-- **A field in the Landau gauge is fixed by the Landau pullback**: if `R D* v = 0`, then
`(1 - D 𝖵) v = v`, `𝖵 = G'⁻¹ R D*` the Landau gauge function. -/
theorem one_sub_mul_multiscaleLandauGauge_mulVec_eq_self_of_landau {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)}
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    {v : ((ι → ZMod n) × ι) × κ → ℂ}
    (hv : multiscaleLandauProjection univ L k Ω U Q' a *ᵥ
      (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ v) = 0) :
    (1 - (torusDiffMatrix U).submatrix id Subtype.val * multiscaleLandauGauge univ L k Ω U Q' a) *ᵥ
      v = v := by
  rw [sub_mulVec, one_mulVec]
  simp only [multiscaleLandauGauge, ← mulVec_mulVec, hv, mulVec_zero, sub_zero]

omit [PartialOrder A] [StarOrderedRing A] in
/-- **The lift of `H_π` lies in the Landau gauge**: if `R D* H_π = 0`, the coordinates `v` of the
lift `retainedLift S b R (H_π[·, g] diag(m)) w` (any scaled space `S`) satisfy `(1 - D 𝖵) v = v`. -/
theorem one_sub_mul_multiscaleLandauGauge_mulVec_retainedLift_eq
    [FiniteDimensional ℂ A] {L N K : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {P' : Type*} [Fintype P']
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P' A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ)
    (a : ℝ) {β : Type*} (Hπ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ) β ℂ)
    (hH : multiscaleLandauProjection univ L K Ω U Q' a *
      ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ * Hπ =
        (0 : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} β ℂ))
    (g : (Σ j : Fin (K + 1), R j) × κ → β) (m : (Σ j : Fin (K + 1), R j) × κ → ℂ)
    (w : (j : Fin (K + 1)) → R j → A) :
    (1 - (torusDiffMatrix U).submatrix id Subtype.val * multiscaleLandauGauge univ L K Ω U Q' a) *ᵥ
        (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ b.ofSelfAdjoint.repr
          (ScaledSup.toFun (retainedLift S b R (Hπ.submatrix
            (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) g * diagonal m) w)
              ⟨r.1.1, r.1.2⟩) r.2) =
      fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun (retainedLift S b R (Hπ.submatrix
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) g * diagonal m) w)
          ⟨r.1.1, r.1.2⟩) r.2 := by
  obtain ⟨S₀, -⟩ : ∃ S₀ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A, True :=
    ⟨⟨fun _ ↦ 1, fun _ ↦ one_pos, fun _ ↦ 0, fun _ ↦ le_rfl, 0⟩, trivial⟩
  rw [toFun_retainedLift_eq S S₀ b R]
  have hΔ : (torusDiffMatrix U).submatrix id Subtype.val *
      multiscaleLandauGauge univ L K Ω U Q' a * Hπ =
      (0 : Matrix Unit (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)ᴴ * (0 : Matrix Unit β ℂ) := by
    have hH' : multiscaleLandauProjection univ L K Ω U Q' a *
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ * Hπ) =
          (0 : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} β ℂ) := by
      rw [← Matrix.mul_assoc]
      exact hH
    rw [Matrix.mul_zero]
    simp only [multiscaleLandauGauge, Matrix.mul_assoc]
    rw [hH', Matrix.mul_zero, Matrix.mul_zero]
  have h := mulVec_repr_toFun_retainedLift_eq_of_mul_eq S₀ b R _ Hπ 0 0 g m hΔ w
  rw [sub_mulVec, one_mulVec, h]
  simp

/-- **The source of (128) on the Landau gauge** (T. Bałaban, CMP 102 (1985), 277, (127)–(128),
p. 297, the functional with `Δ`): for a chart `T`, a lift `H`, a symmetric `Q`, the `Δ_π` form `P`
and `D` differentiable at `B`, if `v(T B)` and every `v(T (H y))` are fixed by `Π = 1 - D 𝖵`, then
`𝔉′(B) δ - Δ (T B) (T δ) = V_P′(B) δ + J (T δ) - J (T H Q(B, δ)) - v(T H D(B)) ⬝ Δ'_π v(T δ)`,
`𝔉(B) = 𝒜(T (B - H D(B)))`, `V_P` the functional (80) at `P`, `J = 𝒜′(0)`, `Δ = 𝒜″(0)`. -/
theorem fderiv_comp_sub_sub_hessian_eq_of_landau {n : ℕ} [NeZero n] (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} (hQ' : Q'.map (starRingEnd ℂ) = Q')
    (a : ℝ) {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] (T : E →L[ℂ] (LatticeLink (ι → ZMod n) ι → A)) (H : Y →L[ℂ] E)
    (Q : E →L[ℂ] E →L[ℂ] Y) (hQ : ∀ x y, Q x y = Q y x)
    (P : (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] ℂ)
    (hP : ∀ Z Z', P Z Z' =
      (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
          fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2))
    {D : E → Y} {B : E} (hD : DifferentiableAt ℂ D B)
    (hB : (1 - (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val *
        multiscaleLandauGauge univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a) *ᵥ
      (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (T B ⟨r.1.1, r.1.2⟩) r.2) =
      fun r ↦ b.ofSelfAdjoint.repr (T B ⟨r.1.1, r.1.2⟩) r.2)
    (hH : ∀ y, (1 - (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val *
        multiscaleLandauGauge univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a) *ᵥ
      (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (T (H y) ⟨r.1.1, r.1.2⟩) r.2) =
      fun r ↦ b.ofSelfAdjoint.repr (T (H y) ⟨r.1.1, r.1.2⟩) r.2) (δ : E) :
    fderiv ℂ (fun B ↦ weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W (T (B - H (D B)))) B δ -
      fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W)) 0 (T B) (T δ) =
    fderiv ℂ (fun B ↦ weightedWilsonActionC (Pi.single · 1)
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W 0 +
        fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0 (T (B - H (D B))) +
        (1 / 2 : ℂ) * P (T (B - H (D B))) (T (B - H (D B))) +
        (weightedWilsonActionC (Pi.single · 1) (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
            (fun _ ↦ 1) W (T (B - H (D B))) -
          weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W 0 -
          fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
              (T (B - H (D B))) -
          (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W)) 0
              (T (B - H (D B))) (T (B - H (D B)))) -
        weightedWilsonActionC (Pi.single · 1) (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
          (fun _ ↦ 1) W 0 -
        fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0 (T B) -
        (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
            (T (H (Q B B))))) B δ +
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0 (T δ) -
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0 (T (H (Q B δ))) -
      (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (T (H (D B)) ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (hessianGaugeDefect L k Ω b τ htr hb W Q' a *ᵥ
          fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (T δ ⟨r.1.1, r.1.2⟩) r.2) := by
  have hsym := isSymm_gaugeComplementHessian L k Ω b τ htr hb W hQ' a
  have hPs : ∀ x y, P x y = P y x := fun x y ↦ by
    rw [hP, hP]
    exact hsym.dotProduct_mulVec_comm
  have hG := fderiv_weightedWilsonActionC_comp_sub_eq_remainderFunctional_add (Pi.single · 1)
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W T H Q hQ P hPs hD δ
  have hw : weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W =
      wilsonActionC (Pi.single · 1) (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W :=
    funext (weightedWilsonActionC_one _ _ W)
  have hE : ∀ Z Z' : LatticeLink (ι → ZMod n) ι → A,
      fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W)) 0 Z Z' - P Z Z' =
      (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (hessianGaugeDefect L k Ω b τ htr hb W Q' a *ᵥ
          fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2) :=
    fun Z Z' ↦ by
      rw [hw, fderiv_fderiv_wilsonActionC_zero_apply_eq_dotProduct_torusHessianMatrix b τ W Z Z',
        hP, ← dotProduct_sub, ← sub_mulVec]
  rw [hE, hE, hE, dotProduct_hessianGaugeDefect_mulVec_eq_zero_of_mulVec_eq b τ htr hb L k Ω W
      hQ' a hB (hH _),
    dotProduct_hessianGaugeDefect_mulVec_eq_zero_of_mulVec_eq b τ htr hb L k Ω W hQ' a (hH _)
      (hH _)] at hG
  rw [hG]
  ring

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.fderiv_fderiv_wilsonActionC_zero_apply_eq_dotProduct_torusHessianMatrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_fderiv_wilsonActionC_zero_apply_eq_dotProduct_torusHessianMatrix

/-- info:
'LatticeGauge.fderiv_weightedWilsonActionC_comp_sub_eq_remainderFunctional_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_weightedWilsonActionC_comp_sub_eq_remainderFunctional_add

/-- info:
'LatticeGauge.Multiscale.exists_norm_hessianGaugeDefect_retainedLift_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_hessianGaugeDefect_retainedLift_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_hessianGaugeDefect_linearizingMap_le_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_hessianGaugeDefect_linearizingMap_le_sq

/-- info:
'LatticeGauge.Multiscale.dotProduct_hessianGaugeDefect_mulVec_eq_zero_of_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.dotProduct_hessianGaugeDefect_mulVec_eq_zero_of_mulVec_eq

/-- info:
'LatticeGauge.Multiscale.one_sub_mul_multiscaleLandauGauge_mulVec_eq_self_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.one_sub_mul_multiscaleLandauGauge_mulVec_eq_self_of_landau

/-- info:
'LatticeGauge.Multiscale.one_sub_mul_multiscaleLandauGauge_mulVec_retainedLift_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.one_sub_mul_multiscaleLandauGauge_mulVec_retainedLift_eq

/-- info:
'LatticeGauge.Multiscale.fderiv_comp_sub_sub_hessian_eq_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.fderiv_comp_sub_sub_hessian_eq_of_landau
