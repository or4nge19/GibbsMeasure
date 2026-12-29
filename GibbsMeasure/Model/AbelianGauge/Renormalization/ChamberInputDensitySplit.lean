/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberMeanFieldConstantMode
public import GibbsMeasure.Model.AbelianGauge.BoxIsometryAverage

/-!
# The exact `(1, 1)` split of the reading at the constant field

QED3_supplement.tex 4c4750b, Proposition 6.3, proof, Step 2 (l.4985–5017):
`𝗓_k = d_k + Z_k m_k - Z_k ∑_X ∫∫ f̄ᵀ E_{k,20}(X; Ω_k) f`, `Z_k = (b_k / (μ_k + b_k))²`. This file
owns:

* `AbelianGauge.star_towerConstantMode`: the conjugate of the constant mode of holonomy `θ` and
  spinor `u` is the constant mode of holonomy `-θ` and spinor `ū` (l.5008);
* `AbelianGauge.barMeanFieldC_chamberPhotonField_pi_mulVec_towerConstantMode`: the barred field
  map of the input density sends the conjugate constant mode to `b_k / (μ + b_k)` times the
  conjugate fine constant mode (l.5009);
* `AbelianGauge.mul_sum_barMeanFieldC_mul_meanFieldC_pi`: the mass pairing of the two inserted
  fields at the normalised constant mode is `Z_k = (b_k / (μ + b_k))²` (l.5017, the term
  `Z_k m_k`);
* `AbelianGauge.quadraticReading_chamberInputDensity_pi_eq_split`: the reading of the input
  density at the constant field and the normalised constant mode is EXACTLY
  `d_k + Z_k m - (the components of the activities at the inserted fields)`.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3, proof, Step 2 (l.4985–5017).
-/

@[expose] public section

noncomputable section

open Matrix Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AbelianGauge

open Extraction

/-- **The conjugate of the constant mode** (QED3_supplement.tex 4c4750b l.5008, `C Ψ̄_u` is `Ψ_u`
formed at `-Ω_k`): `star (e^{-i θ·y/N} u) = e^{i θ·y/N} ū`. -/
theorem star_towerConstantMode {s : Type*} (N : ℕ) (θ : Fin 3 → ℝ) (u : s → ℂ) :
    star (towerConstantMode N θ u) = towerConstantMode N (-θ) (star u) := by
  funext e
  simp only [towerConstantMode, Pi.star_apply, star_mul']
  congr 1
  rw [← starRingEnd_apply, ← Circle.coe_inv_eq_conj, cellGauge, cellGauge, ← Circle.exp_neg]
  congr 2
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_div, neg_neg]

section ChamberPi

variable (L : ℕ) [NeZero L]

/-- **The barred field map of the input density on the conjugate constant mode**
(QED3_supplement.tex 4c4750b l.5008–5009, `H̄_k(Ω_k) Ψ̄_u = Z_k^{1/2} f̄`): for `ρ ≥ 0`, `L > 1`,
`k ≥ 1`, every fine side `T = L^k N`, a nonzero charge `q` and a positive mass `m`, the barred
field map of the input density at the block field `π / (q N)`, the character `π / q` and zero
external connection sends `e^{i π ∑ y / N} v` to `b_k / (μ + b_k)` times the transports
`e^{i q L^{-k} (π / (q N)) ∑ (x - L^k/2)}` of the fine sites applied to `1 ⊗ v`. -/
theorem barMeanFieldC_chamberPhotonField_pi_mulVec_towerConstantMode {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N) {q : ℝ} (hq : q ≠ 0) {m : ℝ} (hm : 0 < m) (v : Fin 2 ⊕ Fin 2 → ℂ) :
    barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
        (linkPhaseC q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
          chamberSeamField T (fun _ ↦ Real.pi / q)))
        (chamberSitePhase L k q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
          chamberSeamField T (fun _ ↦ Real.pi / q))) *ᵥ
        towerConstantMode N (-fun _ ↦ Real.pi) v =
      ((blockPenaltyCoeff L k / ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ) •
        (diagonal (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          (((Circle.toUnits (Circle.exp (q * ∑ μ, ((L : ℝ) ^ k)⁻¹ * ((-fun _ ↦ Real.pi) μ /
            (q * N)) * (((a.1.1 μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)))))⁻¹ : ℂˣ) : ℂ)) *ᵥ
          fun a ↦ v a.2) := by
  obtain rfl : towerSize L N k = T := (towerSize_eq k).trans hT.symm
  rw [add_zero]
  exact barMeanFieldC_mulVec_towerConstantMode_neg L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun μ ↦ (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg)
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ hL hk N hq
    (fun _ ↦ Real.pi / q) hm (fun _ ↦ Real.pi) (fun _ ↦ ⟨1, by
      have h : q * (Real.pi / q) = Real.pi := by field_simp
      rw [h, Int.cast_one, mul_one, two_mul]⟩) v

/-- **The mass pairing of the inserted fields at the normalised constant mode**
(QED3_supplement.tex 4c4750b l.5013–5017: `ψ = Z_k^{1/2} f`, `ψ̄ = Z_k^{1/2} f̄`, so the mass term
of the evaluated interaction gives `Z_k m_k`): for `ρ ≥ 0`, `L > 1`, `k ≥ 1`, every fine side
`T = L^k N`, a nonzero charge `q`, a positive mass `m` and a unit spinor `u`, with
`Ψ_u = N^{-3/2} e^{-i π ∑ y / N} u`, `ν_k = η_k³ / 48` times the sum over the fine chamber sites of
`(H̄_k Ψ̄_u)(H_k Ψ_u)` at the input density's constant field is `Z_k = (b_k / (μ + b_k))²`,
`μ = L^k m`. -/
theorem mul_sum_barMeanFieldC_mul_meanFieldC_pi {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (hT : T = L ^ k * N) {q : ℝ}
    (hq : q ≠ 0) {m : ℝ} (hm : 0 < m) (u : Fin 2 ⊕ Fin 2 → ℂ) (hu : ∑ σ, ‖u σ‖ ^ 2 = 1) :
    ((((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 : ℝ) : ℂ) *
        ∑ a, (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
          (linkPhaseC q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
            chamberSeamField T (fun _ ↦ Real.pi / q)))
          (chamberSitePhase L k q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
            chamberSeamField T (fun _ ↦ Real.pi / q))) *ᵥ
          star ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u)) a *
        (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
          (linkPhaseC q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
            chamberSeamField T (fun _ ↦ Real.pi / q)))
          (chamberSitePhase L k q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
            chamberSeamField T (fun _ ↦ Real.pi / q))) *ᵥ
          ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u)) a =
      (((blockPenaltyCoeff L k / ((L : ℝ) ^ k * m + blockPenaltyCoeff L k)) ^ 2 : ℝ) : ℂ) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hsv : star ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u) =
      (N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (-fun _ ↦ Real.pi) (star u) := by
    rw [star_smul, star_trivial, star_towerConstantMode]
  have hH := meanFieldC_chamberPhotonField_pi_mulVec_towerConstantMode L hρ hL hk N hT hq hm u
  have hHb :=
    barMeanFieldC_chamberPhotonField_pi_mulVec_towerConstantMode L hρ hL hk N hT hq hm (star u)
  have hcc : ∀ a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2),
      (((Circle.toUnits (Circle.exp (q * ∑ μ, ((L : ℝ) ^ k)⁻¹ * ((-fun _ ↦ Real.pi) μ / (q * N)) *
        (((a.1.1 μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)))))⁻¹ : ℂˣ) : ℂ) *
      (((Circle.toUnits (Circle.exp (q * ∑ μ, ((L : ℝ) ^ k)⁻¹ * (Real.pi / (q * N)) *
        (((a.1.1 μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)))))⁻¹ : ℂˣ) : ℂ) = 1 := by
    intro a
    have hs : q * ∑ μ, ((L : ℝ) ^ k)⁻¹ * ((-fun _ ↦ Real.pi) μ / (q * N)) *
        (((a.1.1 μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)) = -(q * ∑ μ, ((L : ℝ) ^ k)⁻¹ *
          (Real.pi / (q * N)) * (((a.1.1 μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ))) := by
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp only [Pi.neg_apply, neg_div]
      ring
    rw [hs, ← Units.val_mul, ← mul_inv, ← map_mul, ← Circle.exp_add, neg_add_cancel,
      Circle.exp_zero, map_one, inv_one, Units.val_one]
  have hu' : ∑ σ, star (u σ) * u σ = 1 := by
    have h : ∀ i, star (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
      rw [← starRingEnd_apply, Complex.conj_mul']
      push_cast
      rfl
    rw [Finset.sum_congr rfl fun i _ ↦ h i, ← Complex.ofReal_sum, hu, Complex.ofReal_one]
  have hsq : ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = ((N : ℝ) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hN.le,
      show -(3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN.le,
      Real.rpow_natCast]
  have hTr : (T : ℝ) = (L : ℝ) ^ k * N := by
    rw [hT]
    push_cast
    ring
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = blockPenaltyCoeff L k / ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) :=
    ⟨_, rfl⟩
  have hreal : ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 * (((N : ℝ) ^ (-(3 / 2 : ℝ)) * Z) ^ 2 *
      ((T : ℝ) ^ 3 * 48)) = Z ^ 2 := by
    rw [mul_pow, hsq, hTr]
    push_cast
    field_simp
  rw [hsv, Matrix.mulVec_smul, Matrix.mulVec_smul, hH, hHb, ← hZ]
  calc _ = ((((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 : ℝ) : ℂ) *
        ∑ a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2),
          ((((N : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (Z : ℂ)) ^ 2 * (star (u a.2) * u a.2) := by
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp only [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, Complex.real_smul,
          Pi.star_apply]
        linear_combination ((((N : ℝ) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (Z : ℂ)) ^ 2 *
          (star (u a.2) * u a.2) * hcc a
    _ = _ := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
          Fintype.card_fun, ZMod.card, Fintype.card_fin, card_signedPerm_fin_three, hu', mul_one]
        rw [← hreal]
        push_cast
        ring

/-- **The exact `(1, 1)` split of the reading at the constant field** (QED3_supplement.tex
4c4750b l.4985–5017, `𝗓_k = d_k + Z_k m_k - Z_k ∑_X ∫∫ f̄ᵀ E_{k,20}(X; Ω_k) f`): for `ρ ≥ 0`,
`L > 1`, `k ≥ 1`, every fine side `T = L^k N`, a nonzero charge `q`, a positive mass `m`, every
mass `m'` and vacuum `ε^v` of the density, every activity `𝓔`, polymer family and external term
and a unit spinor `u`: the reading of the level-`k` input density at the block field
`π / (q N)`, the character `π / q` and zero external connection, at the normalised constant mode
`Ψ_u`, is `d_k + Z_k m'` minus the sum over the polymers of the components of degree `(1, 1)` of
the activities at the inserted fields `(Ψ̄_u (H̄_k, δ̄ H̄_k), Ψ_u (H_k, δ H_k))`, with
`d_k = (b_k⁻¹ + μ⁻¹)⁻¹` and `Z_k = (b_k / (μ + b_k))²`, `μ = L^k m`. The print's `Z_k κ_k` is the
subtracted sum; its bound (l.5020–5040) is not shown here. -/
theorem quadraticReading_chamberInputDensity_pi_eq_split {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L)
    {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (hT : T = L ^ k * N) (sc : ℕ)
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (cube : ChamberSite T → Cb) {q : ℝ} (hq : q ≠ 0) (α : ℝ) (εv m' : ℂ)
    (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)) {m : ℝ} (hm : 0 < m)
    (u : Fin 2 ⊕ Fin 2 → ℂ) (hu : ∑ σ, ‖u σ‖ ^ 2 = 1) :
    quadraticReading ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u)
        (WeightedEven.val _ 1 (chamberInputDensity ρ ((L : ℝ) ^ k * m) L k N sc hT cube q α
          (fun _ ↦ Real.pi / q) εv m' Pol 𝔓 𝓔 h𝓔 (fun _ ↦ Real.pi / (q * N)) 0)) =
      (((blockPenaltyCoeff L k)⁻¹ + ((L : ℝ) ^ k * m)⁻¹)⁻¹ : ℝ) +
        (((blockPenaltyCoeff L k / ((L : ℝ) ^ k * m + blockPenaltyCoeff L k)) ^ 2 : ℝ) : ℂ) * m' -
        ∑ Y ∈ Pol, bilinearCoeff
          (star ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u) ᵥ*
            evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
            (linkPhaseC q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
              chamberSeamField T (fun _ ↦ Real.pi / q)))
            (chamberSitePhase L k q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
              chamberSeamField T (fun _ ↦ Real.pi / q))))
              (chamberPairQuotient L k sc q α
                (-(chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
                  chamberSeamField T (fun _ ↦ Real.pi / q)))))
          (((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u) ᵥ*
            evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
            (linkPhaseC q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
              chamberSeamField T (fun _ ↦ Real.pi / q)))
            (chamberSitePhase L k q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
              chamberSeamField T (fun _ ↦ Real.pi / q))))
              (chamberPairQuotient L k sc q α
                (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
                  chamberSeamField T (fun _ ↦ Real.pi / q))))
          (𝓔 Y (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)), 0)) := by
  rw [quadraticReading_chamberInputDensity_pi_eq L hρ hL hk N hT sc cube hq α εv m' Pol 𝔓 𝓔 h𝓔
    hm u hu, chamberStepInteraction, bilinearCoeff_stepInteraction,
    mul_sum_barMeanFieldC_mul_meanFieldC_pi L hρ hL hk N hT hq hm u hu]
  ring

end ChamberPi

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.star_towerConstantMode'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.star_towerConstantMode

/-- info:
'AbelianGauge.barMeanFieldC_chamberPhotonField_pi_mulVec_towerConstantMode'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.barMeanFieldC_chamberPhotonField_pi_mulVec_towerConstantMode

/-- info:
'AbelianGauge.mul_sum_barMeanFieldC_mul_meanFieldC_pi'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.mul_sum_barMeanFieldC_mul_meanFieldC_pi

/-- info:
'AbelianGauge.quadraticReading_chamberInputDensity_pi_eq_split'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.quadraticReading_chamberInputDensity_pi_eq_split
