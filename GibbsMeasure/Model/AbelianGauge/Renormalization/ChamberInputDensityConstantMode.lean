/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuadraticReadingBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorChamber

/-!
# The input density at the constant antiperiodic field, read at the constant mode

QED3_supplement.tex Theorem 5.16, Steps 7–9 of its proof (l.4577–4609): at the constant field
`Ω` of the antiperiodic holonomy, `D_{k⋆}(Ω) Ψ_u = d_⋆ Ψ_u` (l.4580), and the number
`z̄ = (Ψ_u, 𝖤_N 𝒟 Ψ_u)` read off the density differs from `d_⋆` by the `(1,1)` coefficient of the
interaction at `Ψ_u` (l.4589–4609). This file owns, at the level-`k` input density
`chamberInputDensity` (fine side `T = L^k N`, block map through `siteCast hT`):

* `AbelianGauge.coarseOperatorC_chamberPhotonField_eq_towerCoarseOperator`: its coarse operator at
  the photon field of a block field `A` and zero external connection is the coarse operator of the
  photon tower at zero fluctuation (the fine side substituted by `towerSize L N k`);
* `AbelianGauge.coarseOperatorC_chamberPhotonField_pi_mulVec_towerConstantMode`: at
  `A = π / (q N)` and the antiperiodic character `π / q`, the constant mode is an eigenvector with
  eigenvalue `b_k μ / (μ + b_k)`, `μ = L^k m` (l.4577–4580);
* `AbelianGauge.det_coarseOperatorC_chamberSeamField_ne_zero`: the normalising operator at the
  boundary character is invertible at a positive mass;
* `AbelianGauge.sum_norm_sq_rpow_smul_towerConstantMode`: `Ψ_u = N^{-3/2} e^{-i π ∑ y / N} u` is a
  unit vector for a unit spinor `u` (l.4455);
* `AbelianGauge.Extraction.norm_quadraticReading_val_gaussianDensity_sub_le_of_mulVec_eq`: at a
  unit eigenvector `v` of `A` with eigenvalue `d` and `‖v i‖ ≤ r`, the reading of
  `(det D₀)⁻¹ e^c exp(-⟨Ψ̄, A Ψ⟩ + V)` is within `r² a⁻² ‖V‖_a` of `d`;
* `AbelianGauge.norm_quadraticReading_chamberInputDensity_pi_sub_le`: the reading of the input
  density at the constant antiperiodic field and the normalised constant mode is within
  `N⁻³ a⁻² ‖I‖_a` of `d = (b_k⁻¹ + (L^k m)⁻¹)⁻¹`, `I` its evaluated interaction (l.4596–4609,
  "the moduli of the entries of `K_E` have a sum not larger than `ℓ_⋆³ δ_⋆`", `|z̄ - d_⋆| ≤ δ_⋆`),
  at every mass of the density and every activity.

## References

* QED3_supplement.tex: Theorem 5.16 (l.4410–4470), proof, Steps 7–9 (l.4577–4609).
-/

@[expose] public section

noncomputable section

open Matrix Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm ZMod

namespace AbelianGauge

open Extraction

section Operator

variable (L : ℕ) [NeZero L]

/-- **The coarse operator of the input density is that of the photon tower at zero fluctuation**
(QED3_supplement.tex l.4444–4447 at `ζ = 0`, l.4577–4580): at the chamber spin matrices and the
standard weights, for every fine side `T = L^k N`, Wilson parameter, charge, character, mass and
block field `A`, the level-`k` coarse operator at the photon field of `A` plus zero plus the seam
field, with the block map through `siteCast hT`, is `towerCoarseOperator … A 0`. -/
theorem coarseOperatorC_chamberPhotonField_eq_towerCoarseOperator (ρ : ℝ) (k N : ℕ) [NeZero N]
    {T : ℕ} [NeZero T] (hT : T = L ^ k * N) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (m : ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    coarseOperatorC (n := 2) (torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
        (linkPhaseC q (chamberPhotonField L k N hT A + 0 + chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N hT A + 0 + chamberSeamField T αχ)) =
      towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q αχ m A 0 := by
  obtain rfl : towerSize L N k = T := (towerSize_eq k).trans hT.symm
  rw [towerCoarseOperator_chamberGamma_standard_zero, add_zero]
  rfl

/-- **The constant mode at the constant antiperiodic field** (QED3_supplement.tex l.4437,
l.4455, l.4577–4580, `D_{k⋆}(Ω) Ψ_u = d_⋆ Ψ_u`): for `ρ ≥ 0`, `L > 1`, `k ≥ 1`, every fine side
`T = L^k N`, a nonzero charge `q` and a positive mass `m`, the coarse operator of the input
density at the block field `π / (q N)` and the character `π / q` sends `e^{-i π ∑ y / N} u` to
`b_k μ / (μ + b_k)` times itself, `μ = L^k m`. -/
theorem coarseOperatorC_chamberPhotonField_pi_mulVec_towerConstantMode {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] {T : ℕ} [NeZero T]
    (hT : T = L ^ k * N) {q : ℝ} (hq : q ≠ 0) {m : ℝ} (hm : 0 < m) (u : Fin 2 ⊕ Fin 2 → ℂ) :
    coarseOperatorC (n := 2) (torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
        (linkPhaseC q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
          chamberSeamField T (fun _ ↦ Real.pi / q)))
        (chamberSitePhase L k q (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N)) + 0 +
          chamberSeamField T (fun _ ↦ Real.pi / q))) *ᵥ
        towerConstantMode N (fun _ ↦ Real.pi) u =
      ((blockPenaltyCoeff L k * ((L : ℝ) ^ k * m) /
        ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ) •
          towerConstantMode N (fun _ ↦ Real.pi) u := by
  rw [coarseOperatorC_chamberPhotonField_eq_towerCoarseOperator]
  exact towerCoarseOperator_chamberGamma_standard_zero_mulVec_towerConstantMode_pi L hρ hL hk N
    hq hm u

/-- **The normalising operator of the input density is invertible** (QED3_supplement.tex
l.4444–4447, l.4517–4531): for `ρ ≥ 0`, `L > 1`, `k ≥ 1`, every fine side `T = L^k N`, charge
and character, the level-`k` coarse operator at the seam field alone (the `det D_k(0)` of the
density) has nonzero determinant at a positive mass. -/
theorem det_coarseOperatorC_chamberSeamField_ne_zero {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L) {k : ℕ}
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (hT : T = L ^ k * N) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m) :
    (coarseOperatorC (n := 2) (torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m) (linkPhaseC q (chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberSeamField T αχ))).det ≠ 0 := by
  have hz : chamberPhotonField L k N hT 0 = 0 := by
    funext l
    simp [chamberPhotonField]
  have h := coarseOperatorC_chamberPhotonField_eq_towerCoarseOperator L ρ k N hT q αχ m 0
  rw [hz, zero_add, zero_add] at h
  rw [h]
  exact (isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard L hρ hL
    hk N q αχ hm 0 0).2.ne_zero

end Operator

section Mode

/-- **The normalised constant mode is a unit vector** (QED3_supplement.tex l.4455,
`Ψ_u(y) = ℓ_⋆^{-3/2} e^{-i e_⋆ Ω·y} u`): for `∑_σ ‖u σ‖² = 1`,
`∑_e ‖(N^{-3/2} e^{-i θ·y/N} u)(e)‖² = 1`. -/
theorem sum_norm_sq_rpow_smul_towerConstantMode (N : ℕ) [NeZero N] (θ : Fin 3 → ℝ) {s : Type*}
    [Fintype s] (u : s → ℂ) (hu : ∑ σ, ‖u σ‖ ^ 2 = 1) :
    ∑ e, ‖((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N θ u) e‖ ^ 2 = 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hc : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := (Real.rpow_pos_of_pos hN _).le
  have he : ∀ e : (Fin 3 → ZMod N) × s,
      ‖((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N θ u) e‖ ^ 2 =
        ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 * ‖u e.2‖ ^ 2 := by
    intro e
    simp only [Pi.smul_apply, norm_smul, towerConstantMode, norm_mul, Circle.norm_coe, one_mul,
      Real.norm_of_nonneg hc]
    ring
  have hsq : ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 * (N : ℝ) ^ 3 = 1 := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hN.le,
      ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hN]
    norm_num
  rw [Finset.sum_congr rfl fun e _ ↦ he e, ← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [hu, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  exact hsq

end Mode

namespace Extraction

/-- **The reading at a unit eigenvector** (QED3_supplement.tex l.4596–4609): for `det D₀ ≠ 0`, a
vector `v` with `∑ ‖v i‖² = 1`, `‖v i‖ ≤ r` and `A v = d v`, and a constant weight `a > 0`, the
reading of `(det D₀)⁻¹ e^c exp(-⟨Ψ̄, A Ψ⟩ + V)` at `v` satisfies `|z(v) - d| ≤ r² a⁻² ‖V‖_a`. -/
theorem norm_quadraticReading_val_gaussianDensity_sub_le_of_mulVec_eq {κ : Type*} [Fintype κ]
    [LinearOrder κ] [DecidableEq κ] (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)] (v : κ → ℂ)
    {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hv : ∀ i, ‖v i‖ ≤ r) (hvv : ∑ i, ‖v i‖ ^ 2 = 1)
    {D₀ : Matrix κ κ ℂ} (hD₀ : D₀.det ≠ 0) (A : Matrix κ κ ℂ) {d : ℂ} (hA : A *ᵥ v = d • v)
    (c : ℂ) (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    ‖quadraticReading v (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V)) - d‖ ≤
      r ^ 2 * (a ^ 2)⁻¹ * weightedCoeffNorm (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (fun _ ↦ a)
        (WeightedEven.val _ w V) := by
  have hvv' : star v ⬝ᵥ v = 1 := by
    have h : ∀ i, star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
      rw [← starRingEnd_apply, Complex.conj_mul']
      push_cast
      rfl
    simp only [dotProduct, Pi.star_apply, h]
    rw [← Complex.ofReal_sum, hvv, Complex.ofReal_one]
  have hdv : star v ⬝ᵥ (A *ᵥ v) = d := by
    rw [hA, dotProduct_smul, hvv', smul_eq_mul, mul_one]
  have key := sq_mul_norm_quadraticReading_val_gaussianDensity_sub_le w v hr ha.le hv hD₀ A c V
  rw [hdv] at key
  have ha2 : 0 < a ^ 2 := by positivity
  rw [mul_comm (r ^ 2), mul_assoc, ← div_eq_inv_mul, le_div_iff₀ ha2]
  linarith [key]

end Extraction

section Reading

variable (L : ℕ) [NeZero L]

/-- **The reading of the input density at the constant antiperiodic field** (QED3_supplement.tex
l.4577–4609: `D_{k⋆}(Ω) Ψ_u = d_⋆ Ψ_u`, "the moduli of the entries of `K_E` have a sum not larger
than `ℓ_⋆³ δ_⋆`", `|z̄ - d_⋆| ≤ δ_⋆`): for `ρ ≥ 0`, `L > 1`, `k ≥ 1`, every fine side
`T = L^k N`, a nonzero charge `q`, a positive mass `m`, every mass `m'` and vacuum `ε^v` of the
density, every activity `𝓔`, polymer family and external term, a unit spinor `u` and a weight
`a > 0`: the reading of the level-`k` input density at the block field `π / (q N)`, the character
`π / q` and zero external connection, at `Ψ_u = N^{-3/2} e^{-i π ∑ y / N} u`, is within
`N⁻³ a⁻² ‖I‖_a` of `d = (b_k⁻¹ + (L^k m)⁻¹)⁻¹`, `I` the evaluated interaction of the density. -/
theorem norm_quadraticReading_chamberInputDensity_pi_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L)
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
    (u : Fin 2 ⊕ Fin 2 → ℂ) (hu : ∑ σ, ‖u σ‖ ^ 2 = 1) {a : ℝ} (ha : 0 < a) :
    ‖quadraticReading ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u)
        (WeightedEven.val _ 1 (chamberInputDensity ρ ((L : ℝ) ^ k * m) L k N sc hT cube q α
          (fun _ ↦ Real.pi / q) εv m' Pol 𝔓 𝓔 h𝓔 (fun _ ↦ Real.pi / (q * N)) 0)) -
        (((blockPenaltyCoeff L k)⁻¹ + ((L : ℝ) ^ k * m)⁻¹)⁻¹ : ℝ)‖ ≤
      ((N : ℝ) ^ 3)⁻¹ * (a ^ 2)⁻¹ * weightedCoeffNorm
        (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (fun _ ↦ a)
        (chamberStepInteraction ρ ((L : ℝ) ^ k * m) L k N sc hT cube q α (fun _ ↦ Real.pi / q)
          m' Pol 𝓔 (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N))) 0) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  have hμ : 0 < (L : ℝ) ^ k * m := mul_pos (pow_pos (by linarith) k) hm
  have hc : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := (Real.rpow_pos_of_pos hN _).le
  have hu1 : ∀ σ, ‖u σ‖ ≤ 1 := fun σ ↦ by
    have h := Finset.single_le_sum (f := fun σ ↦ ‖u σ‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ σ)
    rw [hu] at h
    nlinarith [norm_nonneg (u σ)]
  have hv : ∀ e, ‖((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u) e‖ ≤
      (N : ℝ) ^ (-(3 / 2 : ℝ)) := norm_rpow_smul_towerConstantMode_apply_le N _ u hu1
  have hd : (((blockPenaltyCoeff L k * ((L : ℝ) ^ k * m) /
      ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ)) =
      (((blockPenaltyCoeff L k)⁻¹ + ((L : ℝ) ^ k * m)⁻¹)⁻¹ : ℝ) := by
    congr 1
    field_simp
  have hA := coarseOperatorC_chamberPhotonField_pi_mulVec_towerConstantMode L hρ hL hk N hT hq
    hm u
  rw [hd] at hA
  have hA' := congrArg (fun x ↦ (N : ℝ) ^ (-(3 / 2 : ℝ)) • x) hA
  simp only [← Matrix.mulVec_smul] at hA'
  rw [smul_comm] at hA'
  have hsq : ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = ((N : ℝ) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hN.le,
      show -(3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hN.le,
      Real.rpow_natCast]
  have key := norm_quadraticReading_val_gaussianDensity_sub_le_of_mulVec_eq 1
    ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u) hc ha hv
    (sum_norm_sq_rpow_smul_towerConstantMode N _ u hu)
    (det_coarseOperatorC_chamberSeamField_ne_zero L hρ hL hk N hT q (fun _ ↦ Real.pi / q) hm)
    _ hA' (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0)
    ⟨chamberStepInteraction ρ ((L : ℝ) ^ k * m) L k N sc hT cube q α (fun _ ↦ Real.pi / q) m'
      Pol 𝓔 (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N))) 0,
      chamberStepInteraction_mem_even ρ ((L : ℝ) ^ k * m) L k N sc hT cube q α
        (fun _ ↦ Real.pi / q) m' Pol h𝓔 _ 0⟩
  rw [hsq] at key
  exact key

end Reading

end AbelianGauge


/-! ### Axiom guards -/

/-- info:
'AbelianGauge.coarseOperatorC_chamberPhotonField_eq_towerCoarseOperator'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.coarseOperatorC_chamberPhotonField_eq_towerCoarseOperator

/-- info:
'AbelianGauge.coarseOperatorC_chamberPhotonField_pi_mulVec_towerConstantMode'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.coarseOperatorC_chamberPhotonField_pi_mulVec_towerConstantMode

/-- info:
'AbelianGauge.det_coarseOperatorC_chamberSeamField_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.det_coarseOperatorC_chamberSeamField_ne_zero

/-- info:
'AbelianGauge.sum_norm_sq_rpow_smul_towerConstantMode'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_norm_sq_rpow_smul_towerConstantMode

/-- info:
'AbelianGauge.Extraction.norm_quadraticReading_val_gaussianDensity_sub_le_of_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.norm_quadraticReading_val_gaussianDensity_sub_le_of_mulVec_eq

/-- info:
'AbelianGauge.norm_quadraticReading_chamberInputDensity_pi_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.norm_quadraticReading_chamberInputDensity_pi_sub_le
