/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.WeakenedFamiliesGauge
public import GibbsMeasure.Model.ChamberDirac.WeakenedPrimitiveGauge

/-!
# The exact values of the weakened families at full strength, in a coarse frame

`exists_weakenedFamiliesC_spec` (FBM1 Propositions 4.2 and 4.3) proves, at `t = 1`, the three
exact values `H(1) = a b F_∞⁻¹ 𝒬♯`, `∑_Z M(Z) = a b² 𝒬 F_∞⁻¹ 𝒬♯` and
`Γ(1) = (b + c P - ∑_Z M(Z))⁻¹` ("At `s = 1` these are the exact operators", FBM1
eq:local-coarse-families; NLM1's "The kernel families recover their exact operators at full
strength", QED3.tex 31a47c5 l.12748–12751). The carrier's gauge forms of the spec work at coarse
phases `1` and reach the coarse phases `ψ_L` of the source by a pure coarse frame change
(`weakenedMeanField_coarsePhase` and its companions: `H = Ĥ R`, `Γ = R⁻¹ Γ̂ R`, `M = R⁻¹ M̂ R`,
`R = diag(ψ_L)`, the hatted families at the fine phases `ψ · (ψ_L ∘ β₁)` and coarse phases `1`).

* `weakenedFamilies_one_coarsePhase`: the three exact values travel along the frame change: if
  they hold for the hatted families (coarse phases `1`, fine phases `ψ · (ψ_L ∘ β₁)`), they hold
  at `(ψ, ψ_L)`, with `F_∞`, `𝒬`, `𝒬♯` and `P = blockMeanUnits π ψ_L` of `(ψ, ψ_L)`. The penalized
  operator is unchanged (`penalizedOperatorC_gauge` at the trivial fine gauge), the block maps
  pick up `R`, `R⁻¹` (`blockAverageUnits_gaugeDiag`, `blockLiftUnits_gaugeDiag`) and the coarse
  mean is conjugated (`blockMeanUnits_mul_mul_comp_inv`).
* `weakenedFamilies_one_frame`: the same for a frame `τ = τ_f + τ_c ∘ β₁` (fine phases
  `e^{iqτ_f A}`, coarse phases `e^{iqτ_c A}` from the values at `e^{iqτA}` and coarse phases `1`).
* `exists_weakenedFamiliesC_one_of_gauge`: the three exact values at coarse phases `1`, at every
  complex connection within `θ₁` of a real reference whose links are within `θ₀` of the local
  gauges (FBM1's model domain), for any phase map `τ` with the frame conditions of
  `WeakenedCovarianceGaugeBounds` (gradient to the centres `ctr`, real on real connections, length
  `Λ`), under the smallness conditions of the gauge forms with `r = 1`; the constants are those of
  `exists_weakenedFamiliesC_spec` (`n = 2`). The proof is the one of
  `exists_weakenedFamiliesC_spec_of_gauge`, keeping the conjuncts at `t = 1`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker

namespace AffineSignedPerm

section Frame

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
  (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ)
  (Γ : Matrix s s ℂ) {κ' : Type*} [Fintype κ'] [DecidableEq κ']
  (X' : (Fin (n + 1) → ZMod K) → Finset κ') (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

omit [Fintype s] [NeZero N] in
/-- The gauge diagonal of the trivial fine gauge is `1`. -/
theorem gaugeDiag_one :
    gaugeDiag (n := n) (s := s) (1 : (Fin (n + 1) → ZMod N) → Circle) = 1 := by
  simp [gaugeDiag]

/-- **The penalized operator does not see a pure coarse frame change**: at the fine phases
`ψ · (ψ_L ∘ β₁)` and coarse phases `1` it is the operator at `(ψ, ψ_L)`, for every coefficient
family (`penalizedOperatorC_gauge` at `h = 1`, `κ = ψ_L⁻¹`, `χ = 1`). -/
theorem penalizedOperatorC_coarsePhase (cf : Bool × Bool → ℂ) :
    penalizedOperatorC γ w ρ p β₁ M Γ π 1 z (fun v ↦ ψ v * ψL (β₁ v.1)) cf =
      penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ cf := by
  obtain ⟨h1, h2, h3, h4⟩ := coarsePhase_gauge_data (s := s) p β₁ π ψL z ψ
  have hg := penalizedOperatorC_gauge γ w ρ p β₁ M Γ π ψL z ψ 1 ψL⁻¹ 1 cf
  rw [h1, h2, h3, h4, gaugeDiag_one, Matrix.one_mul, Matrix.mul_one] at hg
  exact hg

/-- **The three exact values at full strength travel along a pure coarse frame change**
(FBM1 eq:local-coarse-families at `s = 1`; rs104 (20)): if `Ĥ(1) = a b F̂⁻¹ 𝒬̂♯`,
`∑_Z M̂(Z) = a b² 𝒬̂ F̂⁻¹ 𝒬̂♯` and `Γ̂(1) = (b + c P̂ - ∑_Z M̂(Z))⁻¹` for the families at the fine
phases `ψ · (ψ_L ∘ β₁)` and coarse phases `1` (the conjuncts of `exists_weakenedFamiliesC_spec`
there), then `H(1) = a b F⁻¹ 𝒬♯`, `∑_Z M(Z) = a b² 𝒬 F⁻¹ 𝒬♯` and `Γ(1) = (b + c P - ∑_Z M(Z))⁻¹`
at `(ψ, ψ_L)`, `P = blockMeanUnits π ψ_L` — the conjuncts of the spec at the source's coarse
phases. -/
theorem weakenedFamilies_one_coarsePhase (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hH : weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b z (fun v ↦ ψ v * ψL (β₁ v.1)) 1 =
      ((a * b : ℝ) : ℂ) • ((penalizedOperatorC γ w ρ p β₁ M Γ π 1 z
        (fun v ↦ ψ v * ψL (β₁ v.1)) fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ v * ψL (β₁ v.1))))
    (hM : ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b z
        (fun v ↦ ψ v * ψL (β₁ v.1)) Z =
      ((a * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ v * ψL (β₁ v.1)) *
        (penalizedOperatorC γ w ρ p β₁ M Γ π 1 z
          (fun v ↦ ψ v * ψL (β₁ v.1)) fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (fun v ↦ ψ v * ψL (β₁ v.1))))
    (hG : weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b c z
        (fun v ↦ ψ v * ψL (β₁ v.1)) 1 =
      ((b : ℂ) • 1 + (c : ℂ) • blockMeanUnits (s := s) π 1 -
        ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b z
          (fun v ↦ ψ v * ψL (β₁ v.1)) Z)⁻¹) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ 1 =
        ((a * b : ℝ) : ℂ) • ((penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ
          fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
          blockLiftUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) ∧
      ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ Z =
        ((a * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
          (penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
          blockLiftUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) ∧
      weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ 1 =
        ((b : ℂ) • 1 + (c : ℂ) • blockMeanUnits (s := s) π ψL -
          ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ Z)⁻¹ := by
  obtain ⟨h1, -, h3, h4⟩ := coarsePhase_gauge_data (s := s) p β₁ π ψL z ψ
  set R : Matrix (B₁ × s) (B₁ × s) ℂ := diagonal fun e ↦ (ψL e.1 : ℂ) with hRdef
  set Ri : Matrix (B₁ × s) (B₁ × s) ℂ := diagonal fun e ↦ (((ψL e.1)⁻¹ : ℂˣ) : ℂ) with hRidef
  have hRRi : R * Ri = 1 := diagonal_mul_diagonal_inv (s := s) ψL
  have hRiR : Ri * R = 1 := by
    have h := diagonal_mul_diagonal_inv (s := s) ψL⁻¹
    simp only [Pi.inv_apply, inv_inv] at h
    exact h
  -- the block maps and the coarse mean in the hatted frame
  have hQ' : blockLiftUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (fun v ↦ ψ v * ψL (β₁ v.1)) =
      blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ * Ri := by
    have h := blockLiftUnits_gaugeDiag (s := s) β₁ ψ 1 ψL⁻¹
    rw [h3, h4, Matrix.one_mul] at h
    simp only [Pi.inv_apply] at h
    exact h
  have hQ : blockAverageUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (fun v ↦ ψ v * ψL (β₁ v.1)) =
      R * blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ := by
    have h := blockAverageUnits_gaugeDiag (s := s) β₁ ψ 1 ψL⁻¹
    rw [h3, gaugeDiag_one, Matrix.mul_one] at h
    simp only [Pi.inv_apply, inv_inv] at h
    exact h
  have hP : blockMeanUnits (s := s) π 1 = R * blockMeanUnits (s := s) π ψL * Ri := by
    have h := blockMeanUnits_mul_mul_comp_inv (s := s) π ψL ψL⁻¹ 1
    rw [h1] at h
    simp only [Pi.inv_apply, inv_inv] at h
    exact h
  have hF := penalizedOperatorC_coarsePhase γ w ρ p β₁ M Γ π ψL z ψ
    fun _ ↦ ((a * b : ℝ) : ℂ)
  -- the Dirac primitives
  have hMsum : ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ Z =
      Ri * (∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b z
        (fun v ↦ ψ v * ψL (β₁ v.1)) Z) * R := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun Z _ ↦
      weakenedDiracPrimitive_coarsePhase γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ hp Z
  refine ⟨?_, ?_, ?_⟩
  · rw [weakenedMeanField_coarsePhase γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b z ψ hp 1, hH, hF, hQ',
      Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← hRdef, hRiR, Matrix.mul_one]
  · rw [hMsum, hM, hF, hQ', hQ, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ri R, hRiR, Matrix.one_mul, Matrix.mul_one]
  · have hRinv : R⁻¹ = Ri := Matrix.inv_eq_left_inv hRiR
    have hRiinv : Ri⁻¹ = R := Matrix.inv_eq_left_inv hRRi
    rw [weakenedCovariance_coarsePhase γ w ρ p L ℓ₁ β₁ M sc Γ X' π ψL a b c z ψ hp 1, hG,
      hMsum]
    have hconj : Ri * ((b : ℂ) • 1 + (c : ℂ) • blockMeanUnits (s := s) π 1 -
        ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b z
          (fun v ↦ ψ v * ψL (β₁ v.1)) Z) * R =
        (b : ℂ) • 1 + (c : ℂ) • blockMeanUnits (s := s) π ψL -
          Ri * (∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b z
            (fun v ↦ ψ v * ψL (β₁ v.1)) Z) * R := by
      rw [hP, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hRiR, Matrix.mul_smul, Matrix.smul_mul]
      congr 2
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Ri R, hRiR, Matrix.one_mul, Matrix.mul_one]
    rw [← hconj, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hRinv, hRiinv, Matrix.mul_assoc]

/-- **The exact values at full strength in a frame `τ = τ_f + τ_c ∘ β₁`** (rs104 (18)–(20)): if the
three exact values hold at the fine phases `e^{iqτA}` and coarse phases `1` (the gauge form,
`exists_weakenedFamiliesC_one_of_gauge`), they hold at the fine phases `e^{iqτ_f A}` and the coarse
phases `e^{iqτ_c A}`; at the source data `τ = τ_{k+1}`, `τ_f = τ_k`, `τ_c = τ(z', z)`
(`coarseTransportMap_frame_conditions`) these are the families of NLM1's step. -/
theorem weakenedFamilies_one_frame (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (q : ℝ)
    (τ τf : (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) →ₗ[ℂ]
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂ))
    (τc : (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) →ₗ[ℂ] (B₁ → ℂ))
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (hH : weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b z (expPhaseC q τ A) 1 =
      ((a * b : ℝ) : ℂ) • ((penalizedOperatorC γ w ρ p β₁ M Γ π 1 z
        (expPhaseC q τ A) fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (expPhaseC q τ A)))
    (hM : ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b z (expPhaseC q τ A) Z =
      ((a * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (expPhaseC q τ A) *
        (penalizedOperatorC γ w ρ p β₁ M Γ π 1 z
          (expPhaseC q τ A) fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
        blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (expPhaseC q τ A)))
    (hG : weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b c z (expPhaseC q τ A) 1 =
      ((b : ℂ) • 1 + (c : ℂ) • blockMeanUnits (s := s) π 1 -
        ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π 1 a b z
          (expPhaseC q τ A) Z)⁻¹) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ X' π (expPhaseC q τc A) a b z
          (expPhaseC q τf A) 1 =
        ((a * b : ℝ) : ℂ) • ((penalizedOperatorC γ w ρ p β₁ M Γ π (expPhaseC q τc A) z
          (expPhaseC q τf A) fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
          blockLiftUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q τf A)) ∧
      ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π (expPhaseC q τc A) a b z
          (expPhaseC q τf A) Z =
        ((a * b ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q τf A) *
          (penalizedOperatorC γ w ρ p β₁ M Γ π (expPhaseC q τc A) z
            (expPhaseC q τf A) fun _ ↦ ((a * b : ℝ) : ℂ))⁻¹ *
          blockLiftUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q τf A)) ∧
      weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ X' π (expPhaseC q τc A) a b c z
          (expPhaseC q τf A) 1 =
        ((b : ℂ) • 1 + (c : ℂ) • blockMeanUnits (s := s) π (expPhaseC q τc A) -
          ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ X' π (expPhaseC q τc A) a b z
            (expPhaseC q τf A) Z)⁻¹ := by
  have hφ : (fun v ↦ expPhaseC q τf A v * expPhaseC q τc A (β₁ v.1)) = expPhaseC q τ A := by
    funext v
    ext
    simp only [Units.val_mul, coe_expPhaseC, hfr, mul_add, Complex.exp_add]
  rw [← hφ] at hH hM hG
  exact weakenedFamilies_one_coarsePhase γ w ρ p L ℓ₁ β₁ M sc Γ X' π (expPhaseC q τc A) a b c z
    (expPhaseC q τf A) hp hH hM hG

end Frame

section Gauge

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (2 + 1) → Matrix s s ℂ) (w : Fin (2 + 2) → ℝ) (ρ : ℝ)

/-- **The exact values at full strength near a locally gauge-trivial connection** (FBM1
eq:local-coarse-families at `s = 1` and Propositions 4.2, 4.3; three dimensions; constants of
`exists_weakenedFamiliesC_spec`): for every phase map `τ` with the frame conditions of the gauge
forms and every complex connection `A` within `θ₁` of a real reference `A₀` within `θ₀` of the
local gauges `dν_k` (the premises of `WeakenedCovarianceGaugeBounds`, at the radius `r = 1`), the
weakened families at the link field `e^{iqA}`, the fine phases `e^{iqτA}` and the coarse phases
`1` satisfy `H(1) = a b' F_∞⁻¹ 𝒬♯`, `∑_Z M(Z) = a b'² 𝒬 F_∞⁻¹ 𝒬♯` and
`Γ(1) = (b' + c' P - ∑_Z M(Z))⁻¹`, `P = blockMeanUnits π 1`. -/
theorem exists_weakenedFamiliesC_one_of_gauge
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
      (N : ℕ) [NeZero N] (p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (2 + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (2 + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s)
          (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (2 + 1) → ZMod K) → Finset κ'),
      ∀ π : B₁ → Bc, (∀ ψ : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦
          β₁ v.1) ψ * blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin (2 + 1) → ZMod N) ×
            SignedPerm (Fin (2 + 1)) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ (q : ℝ) (τ : (CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) →ₗ[ℂ]
        ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂ))
        (ctr : (Fin (2 + 1) → ZMod N) → Fin (2 + 1) → ZMod N) (Λ : ℝ), 1 ≤ Λ →
      (∀ x x', β x = β x' → ctr x = ctr x') →
      (∀ (f : (Fin (2 + 1) → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
          p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ)) →
      (∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0) →
      (∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε) →
      ∀ (A₀ : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ)
        (ν : (Fin (2 + 1) → ZMod K) → (Fin (2 + 1) → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2 →
      2 * |q| * (Λ * θ₁) ≤ 1 →
      ∀ e : ℝ, (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e) → |a * b'| ≤ e →
      2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 *
          (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁)))))) *
        (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (2 + 3) * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1)))) +
          4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤
        1 / 2 →
      ∀ A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ, (∀ l, ‖A l - A₀ l‖ ≤ θ₁) →
      weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b'
          (expLinkC q A) (expPhaseC q τ A) 1 =
        ((a * b' : ℝ) : ℂ) • ((penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π 1
          (expLinkC q A) (expPhaseC q τ A) fun _ ↦ ((a * b' : ℝ) : ℂ))⁻¹ *
          blockLiftUnits (s := s)
            (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ β₁ v.1)
            (expPhaseC q τ A)) ∧
      ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b'
          (expLinkC q A) (expPhaseC q τ A) Z =
        ((a * b' ^ 2 : ℝ) : ℂ) • (blockAverageUnits (s := s)
            (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ β₁ v.1)
            (expPhaseC q τ A) *
          (penalizedOperatorC γ w ρ p β₁ (m + ρ / 2 * ∑ i, w i) Γ π 1
            (expLinkC q A) (expPhaseC q τ A) fun _ ↦ ((a * b' : ℝ) : ℂ))⁻¹ *
          blockLiftUnits (s := s)
            (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ β₁ v.1)
            (expPhaseC q τ A)) ∧
      weakenedCovariance γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b' c'
          (expLinkC q A) (expPhaseC q τ A) 1 =
        ((b' : ℂ) • 1 + (c' : ℂ) • blockMeanUnits (s := s) π 1 -
          ∑ Z, weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ X' π 1 a b'
            (expLinkC q A) (expPhaseC q τ A) Z)⁻¹ := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_weakenedFamiliesC_spec γ w ρ (by norm_num) hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁ Bc} _ _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t
    hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ'
      _ _ X' π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀ h1 h2 e hey hei hvG hrq A
      hA ↦ ?_⟩
  classical
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun _ _ h ↦ hβt.nest hβ₁t h
  obtain ⟨hu, hφ₁, hφL⟩ := gaugeReference_spec p hnest sc q τ ctr hctr hτd hτb A₀ ν hA₀
  obtain ⟨hδ0, hδu, hδφ, hδ1⟩ := gaugeReference_distances_le (q := q)
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne ℓ₁))) (by linarith : (0 : ℝ) ≤ Λ) hθ₀ CV C
  replace hu := fun k x μ hx ↦ (hu k x μ hx).trans hδu
  replace hφ₁ := fun k ↦ (hφ₁ k).imp fun _ h v hv ↦ (h v hv).trans hδφ
  replace hφL := fun k ↦ (hφL k).imp fun _ h v hv ↦ (h v hv).trans hδφ
  replace h1 := hδ1.trans_le h1
  have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
  have hqθ : |q| * θ₁ ≤ 1 / 2 := by
    have : |q| * θ₁ ≤ |q| * (Λ * θ₁) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hθ₁ hΛ) (abs_nonneg q)
    linarith
  have hψ : ∀ v, ‖(expPhaseC q τ A v : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) ∧
      ‖(((expPhaseC q τ A v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) :=
    norm_expPhaseC_le_and_norm_inv_le q τ (fun v ↦ hτr A₀ v) fun v ↦ by
      rw [← Pi.sub_apply, ← map_sub]
      exact hτb _ v θ₁ fun y μ _ ↦ hA _
  have key := hspec N p hp ℓ₁ β hβt β₁ hβ₁t 1 hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi
    hci m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' (Fintype.card κ')
    (fun _ ↦ Finset.card_le_univ _) 1 le_rfl (fun l ↦ Circle.exp (q * A₀ l))
    (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
    (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
    (fun k x ↦ Circle.exp (q * ν k x)) (|q| * ((ℓ₁ + Λ) * θ₀) / ℓ₁)
    hδ0 hu hφ₁ hφL h1 π 1
    (expLinkC q A) (expPhaseC q τ A) e (2 * |q| * θ₁)
    (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1))) _ _ (by positivity)
    (by positivity)
    (fun l ↦ norm_expLinkC_sub_circleExp_le q (hA l) hqθ)
    (fun r σ ↦ sum_norm_bondHopping_apply_le hγ hγγ w ρ r _ σ) le_rfl
    (coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le hp hβ hnest hΓ hΓΓ π hQPQ q τ hΛ hτr hτb
      hA h2 hϑ.le)
    hey (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hei)
    (torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero hp hβ hnest Γ π hQPQ _)
    hvG (by rw [one_pow, mul_one]; exact hrq) _ _ (Real.exp_pos _).le (Real.exp_pos _).le
    (fun v ↦ (hψ v).1) (fun v ↦ (hψ v).2) (fun _ _ ↦ 0) 0
    (fun x x' ↦ by rw [mul_zero, add_zero]; exact torusDist_nonneg' x x') (fun _ _ _ ↦ by simp)
    1 1 zero_le_one zero_le_one (fun _ ↦ by simp) (fun _ ↦ by simp) 0 (fun _ _ _ ↦ le_rfl)
  dsimp only at key
  exact ⟨key.2.2.2.2.2.2.2.2.2.2.1, key.2.2.2.2.2.2.2.2.2.2.2.1,
    key.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end Gauge

end AffineSignedPerm
