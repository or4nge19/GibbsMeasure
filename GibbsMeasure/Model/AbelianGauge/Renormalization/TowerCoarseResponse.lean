/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberCoarseOperatorEnergy
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LandauWilson
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperatorChamber

/-!
# The terminal coarse response of the photon tower

QED3_supplement.tex, proof of Theorem 5.16, Step 11 (l.4625–4633): for invertible `B`,
`𝓡^* Φ = B ψ - b_⋆ 𝓡^* 𝓡 ψ = L^{k_⋆} 𝒟_0 ψ`; Step 14 (l.4680) and the proof of
Proposition 6.2, Step 5 (l.5233–5250) use the consequence `‖𝒟_0 ψ‖ = L^{-k_⋆} ‖Φ‖`.

* `ChamberDirac.mul_terminalFieldMaps_eq_mul_terminalCoarseMaps`: `R F = Q' D` for the fine
  field `F` and the coarse operator `D` of rectangular, independent block maps;
* `ChamberDirac.sum_sq_residual_terminalFieldMaps`: `‖R ψ‖² = c ‖Φ‖²` when `Q'ᴴ Q' = c`;
* `AffineSignedPerm.sum_sq_fineOperator_meanFieldC_eq`: the same for the chamber operators,
  with the chamber fiber cardinality;
* `AbelianGauge.sum_sq_fineOperator_towerMeanField_eq`: on the photon tower, in the source
  units of the sum rule (weight `1/48`, fine field `L^{-3k/2}` times the mean field),
  `‖𝒟_0 ψ‖² = L^{-2k} ‖Φ‖²` at every real mass where `B` is invertible;
* `LatticeGauge.Abelian.mass_add_wilsonEnergy_le_of_towerLandauGood_of_smallness`: the
  Wilson bound of Step 5 under the printed smallness clause of Step 10 (l.5373).

The first two statements and their proofs were drafted by OpenAI Codex (QED-TUNED r27).
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace ChamberDirac

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The residual of the fine field is the lift of the coarse response. The block maps
can be rectangular and independent, and the penalty and mass may have either sign. -/
theorem mul_terminalFieldMaps_eq_mul_terminalCoarseMaps (R : Matrix ι ι ℂ)
    (Q : Matrix κ ι ℂ) (Q' : Matrix ι κ ℂ) (b : ℝ) (hF : IsUnit (terminalFineMaps R Q Q' b).det) :
    R * terminalFieldMaps R Q Q' b = Q' * terminalCoarseMaps R Q Q' b := by
  have h := terminalFineMaps_mul_terminalFieldMaps R Q Q' b hF
  rw [terminalFineMaps, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc] at h
  rw [terminalCoarseMaps, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul]
  exact eq_sub_of_add_eq h

omit [Fintype κ] [DecidableEq ι] in
/-- A normalized average `Q (c Qᴴ) = 1` makes the lift `c Qᴴ` a dilation by `c`. -/
theorem conjTranspose_smul_mul_smul_conjTranspose (Q : Matrix κ ι ℂ) {c : ℝ}
    (hQ : Q * ((c : ℂ) • Qᴴ) = 1) :
    ((c : ℂ) • Qᴴ)ᴴ * ((c : ℂ) • Qᴴ) = (c : ℂ) • (1 : Matrix κ κ ℂ) := by
  rw [conjTranspose_smul, conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, hQ]

/-- The norm of the fine residual for a lift with squared dilation `c`.
For chamber blocking `c` is the number of fine chamber sites per coarse site. -/
theorem sum_sq_residual_terminalFieldMaps (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ)
    (Q' : Matrix ι κ ℂ) (b c : ℝ) (hF : IsUnit (terminalFineMaps R Q Q' b).det)
    (hQ : Q'ᴴ * Q' = (c : ℂ) • 1) (v : κ → ℂ) :
    let ψ := terminalFieldMaps R Q Q' b *ᵥ v
    let Φ := terminalCoarseMaps R Q Q' b *ᵥ v
    ∑ i, ‖(R *ᵥ ψ) i‖ ^ 2 = c * ∑ i, ‖Φ i‖ ^ 2 := by
  intro ψ Φ
  have h : R *ᵥ ψ = Q' *ᵥ Φ := by
    dsimp only [ψ, Φ]
    rw [mulVec_mulVec, mul_terminalFieldMaps_eq_mul_terminalCoarseMaps R Q Q' b hF,
      ← mulVec_mulVec]
  have e1 := Matrix.re_star_dotProduct_self (𝕜 := ℂ) (Q' *ᵥ Φ)
  have e2 := Matrix.re_star_dotProduct_self (𝕜 := ℂ) Φ
  simp only [RCLike.re_to_complex] at e1 e2
  rw [h, ← e1, ← e2, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hQ, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

end ChamberDirac

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)

/-- The fine residual of the native mean field is the coarse response, in norm, with the
actual chamber fiber cardinality. Mass and penalty may have either sign; only the
penalized operator must be invertible. -/
theorem sum_sq_fineOperator_meanFieldC_eq {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det) (v : B × s → ℂ) :
    let u := meanFieldC p γ w ρ β η b μ z ψ *ᵥ v
    let Φ := coarseOperatorC p γ w ρ β η b μ z ψ *ᵥ v
    ∑ i, ‖(((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1) *ᵥ u) i‖ ^ 2 =
        ((N * Fintype.card (SignedPerm (Fin (n + 1))) : ℕ) : ℝ) * ∑ i, ‖Φ i‖ ^ 2 := by
  have hC : N * Fintype.card (SignedPerm (Fin (n + 1))) ≠ 0 :=
    Nat.mul_ne_zero hN0 Fintype.card_ne_zero
  have hQ := blockLiftUnits_eq_smul_conjTranspose (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) (fun v ↦ hψ v.1) hC
    (card_filter_chamber_eq β hN)
  have hsurj : Function.Surjective (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) := by
    intro e
    have hne : ({x | β x = e} : Finset X).Nonempty := by
      rw [← Finset.card_pos, hN e]
      exact Nat.pos_of_ne_zero hN0
    obtain ⟨x, hx⟩ := hne
    exact ⟨(x, 1), (Finset.mem_filter.1 hx).2⟩
  have hQQ := blockAverageUnits_mul_blockLiftUnits (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) hsurj
  rw [hQ] at hQQ
  dsimp only [meanFieldC, coarseOperatorC]
  dsimp only [blockedOperatorC] at hF
  rw [hQ] at hF ⊢
  exact ChamberDirac.sum_sq_residual_terminalFieldMaps _ _ _ b _ hF
    (ChamberDirac.conjTranspose_smul_mul_smul_conjTranspose _ hQQ) v

end AffineSignedPerm

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The terminal coarse-response normalization** (QED3_supplement.tex l.4625–4633 and
l.4680, `‖𝒟_0 ψ‖ = L^{-k} ‖Φ‖`): on the photon tower of `k` steps, at every real lattice
mass, charge, character, terminal field and fluctuation where `B` is invertible, the source
fine field `ψ = L^{-3k/2} × (mean field)` satisfies `‖𝒟_0 ψ‖² = L^{-2k} ‖Φ‖²` for every coarse
vector, the fine norm carrying the source weight `1/48` and the coarse norm the counting
measure. -/
theorem sum_sq_fineOperator_towerMeanField_eq (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (ζ : TowerFluct (Fin 3) L N k)
    (hF : IsUnit (towerBlockedOperator L γ w ρ k N q αχ m A ζ).det)
    (v : (Fin 3 → ZMod N) × s → ℂ) :
    let ψ := ((((L : ℝ) ^ k) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
      (meanFieldC (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
        (towerSeamLinkField L k N q αχ A ζ) (towerSitePhase L k N q αχ A ζ) *ᵥ v)
    let Φ := towerCoarseOperator L γ w ρ k N q αχ m A ζ *ᵥ v
    1 / 48 * ∑ i, ‖((∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w
        ρ (towerSeamLinkField L k N q αχ A ζ) i + (m : ℂ) • 1) *ᵥ ψ) i‖ ^ 2 =
      (((L : ℝ) ^ k)⁻¹) ^ 2 * ∑ i, ‖Φ i‖ ^ 2 := by
  dsimp only
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize L N k))
      γ w ρ (towerSeamLinkField L k N q αχ A ζ) i + (m : ℂ) • 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = meanFieldC (ZMod.torusCast (towerSize L N k)) γ w ρ
      (towerBlockMap L k N) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
      (towerSeamLinkField L k N q αχ A ζ) (towerSitePhase L k N q αχ A ζ) *ᵥ v := ⟨_, rfl⟩
  have H := sum_sq_fineOperator_meanFieldC_eq
    (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
    (towerSeamLinkField L k N q αχ A ζ) (towerSitePhase L k N q αχ A ζ)
    (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) (towerSize_eq k) e)
    (norm_towerSitePhase L q αχ k N A ζ) hF v
  have h1 : ((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ = (L : ℂ) ^ k := by
    rw [Complex.ofReal_inv, inv_inv, Complex.ofReal_natCast, Nat.cast_pow]
  have h2 : (((L : ℝ) ^ k * m : ℝ) : ℂ) = (L : ℂ) ^ k * (m : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
  have hop : (((((L ^ k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)⁻¹ • ∑ i, bondDifferenceC (n := 2)
      (ZMod.torusCast (towerSize L N k)) γ w ρ (towerSeamLinkField L k N q αχ A ζ) i +
      (((L : ℝ) ^ k * m : ℝ) : ℂ) • 1) = (((L : ℝ) ^ k : ℝ) : ℂ) • D := by
    rw [hD, h1, h2, smul_add, smul_smul, Complex.ofReal_pow, Complex.ofReal_natCast]
  have H' : ∑ i, ‖(((((L : ℝ) ^ k : ℝ) : ℂ) • D) *ᵥ u) i‖ ^ 2 =
      (((L ^ k) ^ 3 * Fintype.card (SignedPerm (Fin 3)) : ℕ) : ℝ) *
        ∑ i, ‖(towerCoarseOperator L γ w ρ k N q αχ m A ζ *ᵥ v) i‖ ^ 2 := by
    rw [← hop, hu]
    exact H
  rw [← hD, ← hu]
  set h : ℝ := (L : ℝ) ^ k with hh_def
  have hh : 0 < h := pow_pos (by exact_mod_cast NeZero.pos L) k
  have ha2 : (h ^ (-(3 / 2 : ℝ))) ^ 2 = (h ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
    norm_num
  have hψ : D *ᵥ ((((h ^ (-(3 / 2 : ℝ))) : ℝ) : ℂ) • u) =
      ((h ^ (-(3 / 2 : ℝ)) * h⁻¹ : ℝ) : ℂ) • (((h : ℂ) • D) *ᵥ u) := by
    rw [mulVec_smul, smul_mulVec, smul_smul, ← Complex.ofReal_mul, mul_assoc,
      inv_mul_cancel₀ hh.ne', mul_one]
  rw [hψ]
  simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]
  rw [H', ha2, card_signedPerm_fin_three]
  push_cast
  field_simp
  ring

end AbelianGauge

namespace LatticeGauge.Abelian

open AffineSignedPerm

/-- **Step 5 of Proposition 6.2 under the printed smallness of Step 10**
(QED3_supplement.tex l.5233–5250 and l.5373, `64 C₅ C_Po κ₁² L⁴ q² v₀^{10 p₀} ≤ 1`): the
good-event Wilson estimate
of `mass_add_wilsonEnergy_le_of_towerLandauGood` with its absorption premise replaced by the
printed clause, for `v ≥ 1` and `p ≥ 0`. -/
theorem mass_add_wilsonEnergy_le_of_towerLandauGood_of_smallness {κ σ : Type*} [Fintype κ]
    [Fintype σ] [DecidableEq σ]
    (L M : ℕ) [NeZero L] [NeZero M] (hL : Odd L) (h4 : 4 ≤ L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (hN : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ N = M * t)
    (qb : Fin k → ℝ) {z : TowerBasisIndex (Fin 3) L κ N k → ℝ}
    (hz : z ∈ towerBox (Fin 3) L k N qb) {v p : ℝ} (hv : 1 ≤ v) (hp : 0 ≤ p)
    (hq : ∀ i, qb i ≤ v ^ p) (hcut : 2 * ⌈2 * p * Real.logb L v⌉₊ ≤ k) (q : ℝ)
    (φ : Fin 3 → ℝ) (a : (Fin 3 → ZMod (towerSize L N k)) × Fin 3 → ℝ)
    (ha : ∀ l, |q * a l| ≤ ((L : ℝ) ^ k)⁻¹)
    {γ : Fin 3 → Matrix σ σ ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ ν ξ, γ ν * γ ξ + γ ξ * γ ν = if ν = ξ then 2 else 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (μ : ℝ)
    (f : ((Fin 3 → ZMod (towerSize L N k)) × SignedPerm (Fin 3)) × σ → ℂ) :
    let w := (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ)
    let c := freeCoercivityConst w ρ
    let C₅ := 108 / c + 6
    let R := (lineFluctuationRowSup (Fin 3) L M b).toReal
    let proj := ZMod.torusCast (towerSize L N k) (ι := Fin 3)
    let A := fun l ↦ ∑ j, towerLandauLayer L b k N j z l
    let u := fun b ↦ constantLink φ b * Circle.exp (q * (A (CubicalCell.linkEquiv.symm b) +
      a (CubicalCell.linkEquiv.symm b)))
    let D := chamberDirac proj γ w ρ (ρ / 2 * ∑ i, w i + μ) u
    let J := ⌈2 * p * Real.logb L v⌉₊
    let ℓ := L ^ (2 * J)
    let C := 1 / (8 * (min (w (Fin.last 3)) (internalGap w) / (6 * (3 : ℝ)))) +
      (internalGap w)⁻¹
    let β := μ + 6 * ρ / c * μ ^ 2 + 4 * ρ * C₅ * ((L : ℝ) ^ k)⁻¹ ^ 2 +
      540 * ρ * C₅ * R ^ 2 * q ^ 2
    z ∈ towerLandauGood L b k N J ℓ (by omega) R →
      64 * C₅ * C * R ^ 2 * (L : ℝ) ^ 4 * q ^ 2 * v ^ (10 * p) ≤ 1 →
      μ * (∑ y, ‖f y‖ ^ 2) + ρ / 2 * chamberEnergy proj u w f ≤
        6 * ρ / c * (∑ y, ‖(D *ᵥ f) y‖ ^ 2) + β * ∑ y, ‖f y‖ ^ 2 := by
  intro w c C₅ R proj A u D J ℓ C β hgood hsmall
  have H := mass_add_wilsonEnergy_le_of_towerLandauGood L M hL h4 b k N hN qb hz
    (zero_lt_one.trans_le hv) hq hcut q φ a ha hγ hγγ hρ hρ' μ f
  refine H hgood ?_
  have hc : 0 < c := freeCoercivityConst_pos hρ standardWeights_pos
  have hC₅ : 0 ≤ C₅ := by dsimp only [C₅]; positivity
  have hgap : 0 ≤ internalGap w := internalGap_nonneg fun i ↦ (standardWeights_pos _).le
  have hmin : 0 ≤ min (w (Fin.last 3)) (internalGap w) :=
    le_min (standardWeights_pos _).le hgap
  have hC : 0 ≤ C := add_nonneg (one_div_nonneg.2 (mul_nonneg (by norm_num)
    (div_nonneg hmin (by norm_num)))) (inv_nonneg.2 hgap)
  have hcube := Real.sq_mul_cubeSide_sq_le (L := (L : ℝ)) (by exact_mod_cast
    (by omega : 1 < L)) hv hp R q
  have hcube' := mul_le_mul_of_nonneg_left hcube (by positivity : 0 ≤ 16 * C₅ * C)
  calc
    _ = (16 * C₅ * C) * ((2 * R * v ^ p * |q|) ^ 2 * ((L : ℝ) ^ (2 * J)) ^ 2) := by
      have hℓ : (ℓ : ℝ) = (L : ℝ) ^ (2 * J) := by simp only [ℓ, Nat.cast_pow]
      rw [hℓ]; ring
    _ ≤ _ := hcube'
    _ = 64 * C₅ * C * R ^ 2 * (L : ℝ) ^ 4 * q ^ 2 * v ^ (10 * p) := by ring
    _ ≤ 1 := hsmall

end LatticeGauge.Abelian

/-! ### Witnesses -/

/-- A two-site, one-block witness of the residual identity: a non-constant diagonal fine
operator, an averaging row and its lift with dilation `2`, all hypotheses discharged. -/
example (v : Fin 1 → ℂ) :
    let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
    let Q : Matrix (Fin 1) (Fin 2) ℂ := !![1 / 2, 1 / 2]
    let Q' : Matrix (Fin 2) (Fin 1) ℂ := !![1; 1]
    ∑ i, ‖(R *ᵥ (ChamberDirac.terminalFieldMaps R Q Q' 1 *ᵥ v)) i‖ ^ 2 =
      2 * ∑ i, ‖(ChamberDirac.terminalCoarseMaps R Q Q' 1 *ᵥ v) i‖ ^ 2 := by
  intro R Q Q'
  refine ChamberDirac.sum_sq_residual_terminalFieldMaps R Q Q' 1 2 ?_ ?_ v
  · rw [isUnit_iff_ne_zero, ChamberDirac.terminalFineMaps]
    simp only [R, Q, Q', Matrix.det_fin_two]
    simp
    norm_num
  · ext i j
    fin_cases i; fin_cases j
    simp [Q', Matrix.mul_apply]
    norm_num

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

/-- The tower normalization at a positive mass, the chamber spin matrices and the standard
weights, a non-constant terminal field, a nonzero charge and an arbitrary fluctuation:
invertibility of `B` is discharged, not assumed. -/
example (ζ : TowerFluct (Fin 3) 3 1 1) (v : (Fin 3 → ZMod 1) × (Fin 2 ⊕ Fin 2) → ℂ) :
    let A : LatticeLink (Fin 3 → ZMod 1) (Fin 3) → ℝ := fun l ↦ (l.dir : ℝ)
    let w : Fin 4 → ℝ := ![6, 6 * √2, 6 * √2, 6]
    let ψ := ((((3 : ℝ) ^ 1) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) •
      (meanFieldC (ZMod.torusCast (towerSize 3 1 1)) chamberGamma w (1 / 2)
        (towerBlockMap 3 1 1) ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) ((3 : ℝ) ^ 1 * 1)
        (towerSeamLinkField 3 1 1 1 0 A ζ) (towerSitePhase 3 1 1 1 0 A ζ) *ᵥ v)
    let Φ := towerCoarseOperator 3 chamberGamma w (1 / 2) 1 1 1 0 1 A ζ *ᵥ v
    1 / 48 * ∑ i, ‖((∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (towerSize 3 1 1))
        chamberGamma w (1 / 2) (towerSeamLinkField 3 1 1 1 0 A ζ) i +
        ((1 : ℝ) : ℂ) • 1) *ᵥ ψ) i‖ ^ 2 = (((3 : ℝ) ^ 1)⁻¹) ^ 2 * ∑ i, ‖Φ i‖ ^ 2 := by
  intro A w
  exact sum_sq_fineOperator_towerMeanField_eq 3 _ _ (1 / 2) 1 1 1 0 1 A ζ
    (isUnit_det_towerBlockedOperator_and_towerCoarseOperator_chamberGamma_standard
      3 (by norm_num) (by norm_num) le_rfl 1 1 0 one_pos A ζ).1 v

end AbelianGauge

/-! ### Axiom guards -/

/-- info: 'ChamberDirac.mul_terminalFieldMaps_eq_mul_terminalCoarseMaps'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.mul_terminalFieldMaps_eq_mul_terminalCoarseMaps

/-- info: 'ChamberDirac.conjTranspose_smul_mul_smul_conjTranspose'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.conjTranspose_smul_mul_smul_conjTranspose

/-- info: 'ChamberDirac.sum_sq_residual_terminalFieldMaps'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.sum_sq_residual_terminalFieldMaps

/-- info: 'AffineSignedPerm.sum_sq_fineOperator_meanFieldC_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.sum_sq_fineOperator_meanFieldC_eq

/-- info: 'AbelianGauge.sum_sq_fineOperator_towerMeanField_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_sq_fineOperator_towerMeanField_eq

/-- info: 'LatticeGauge.Abelian.mass_add_wilsonEnergy_le_of_towerLandauGood_of_smallness'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.mass_add_wilsonEnergy_le_of_towerLandauGood_of_smallness
