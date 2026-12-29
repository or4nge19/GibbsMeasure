/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellSeamFactorInput
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFineInverse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SeamTerminalInput
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputTwistStep
public import GibbsMeasure.Model.AbelianGauge.QuasiPeriodic

/-!
# The enlarged inverse at the reference, and the one-cell statement without it as a premise

QED3.tex 31a47c5 eq:interacting-enlarged-inverse (l.17686–17696) at the reference
`t ĉ + c_θ + A_χ` of prop:interacting-one-cell (l.18210–18216, proof l.18220–18222), from the
terminal input at a seam (eq:interacting-terminal-input l.17409–17413) and the fine gauge that
moves a constant twist into the seam (l.6428–6431, l.14732–14734).

* `AbelianGauge.linkField_twist_add_chamberSeamField_eq_sub_gradient`: `θ/(qT) + A_χ` at the
  antiperiodic seam is the seam of the character `(θ_ν + π)/q` minus a real gradient.
* `AbelianGauge.isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_probe_le`: the
  fine block operator at `t ĉ + θ/(qT) + A_χ` is invertible with `‖F⁻¹‖ ≤ 2𝒮` (weight one), from
  `‖F⁻¹‖ ≤ 𝒮` at the shifted seam (REDUCTION).
* `AbelianGauge.exists_oneCellFreeLog_and_oneCellError_of_seam_fieldInput`: the one-frame
  statement with that bound discharged (REDUCTION on the remaining premises).

## References

* QED3.tex 31a47c5: l.6428–6431, l.10788–10792, l.14732–14734, l.17409–17413, l.17686–17696,
  l.18184–18233.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal ContDiff Matrix.Norms.L2Operator

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **A constant twist plus the antiperiodic seam is the seam of the shifted character minus a
gradient** (QED3.tex 31a47c5 l.6428–6431, l.14732–14734), a THEOREM. On `(ℤ/T)³`, for `q ≠ 0`, a
real twist `θ` and a character `α` with `α{ν} = (θ_ν + π)/q`: `θ/(qT) + A_χ(π/q) = A_χ(α) - ∇ω`
with the real potential `ω(y) = -∑_i θ_i y_i.val/(qT)`: on the links `-1 → 0` of direction `ν`
the gradient is `θ_ν/(qT) - θ_ν/q`, elsewhere `θ_ν/(qT)` (with a sign). -/
theorem linkField_twist_add_chamberSeamField_eq_sub_gradient {T : ℕ} [NeZero T] {q : ℝ}
    (hq : q ≠ 0) (θ : Fin 3 → ℝ) {α : Set.powersetCard (Fin 3) 1 → ℝ}
    (hα : ∀ ν, α (Set.powersetCard.ofCard (Finset.card_singleton ν)) = (θ ν + Real.pi) / q) :
    ((fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l.dir / (q * T) : ℝ) : ℂ)) +
        chamberSeamField T fun _ ↦ Real.pi / q) =
      chamberSeamField T α - fun l ↦ (gradient (Pi.single · 1)
        (fun y : Fin 3 → ZMod T ↦ -∑ i, θ i / (q * T) * ((y i).val : ℝ)) l : ℂ) := by
  funext l
  obtain ⟨x, ν⟩ := l
  have hT : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne T)
  have hs : ∑ i, θ i / (q * T) * (((x + Pi.single ν 1 : Fin 3 → ZMod T) i).val : ℝ) -
      ∑ i, θ i / (q * T) * ((x i).val : ℝ) =
      θ ν / (q * T) * (((x ν + 1).val : ℝ) - (x ν).val) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ν]
    · simp only [Pi.add_apply, Pi.single_eq_same, mul_sub]
    · intro i _ hi
      simp [hi]
    · simp
  have hgrad : gradient (Pi.single · 1)
      (fun y : Fin 3 → ZMod T ↦ -∑ i, θ i / (q * T) * ((y i).val : ℝ)) ⟨x, ν⟩ =
      -(θ ν / (q * T) * (((x ν + 1).val : ℝ) - (x ν).val)) := by
    rw [gradient_apply, LatticeLink.target]
    dsimp only
    linarith only [hs]
  have hv := ZMod.val_add_one_add_ite (x ν)
  simp only [Pi.add_apply, Pi.sub_apply, chamberSeamField]
  rw [seam_equivCubicalCell_mk, seam_equivCubicalCell_mk, hα, hgrad, ← Complex.ofReal_add,
    ← Complex.ofReal_sub]
  congr 1
  by_cases h : x ν = -1
  · rw [ite_eq_left h] at hv
    rw [ite_eq_left h, ite_eq_left h]
    have hv' : ((x ν + 1).val : ℝ) - (x ν).val = 1 - T := by
      have : ((x ν + 1).val : ℝ) + T = (x ν).val + 1 := by exact_mod_cast hv
      linarith
    rw [hv']
    field_simp
    ring
  · rw [ite_eq_right h] at hv
    rw [ite_eq_right h, ite_eq_right h]
    have hv' : ((x ν + 1).val : ℝ) - (x ν).val = 1 := by
      have : ((x ν + 1).val : ℝ) + 0 = (x ν).val + 1 := by exact_mod_cast hv
      linarith
    rw [hv']
    ring

/-- **eq:interacting-enlarged-inverse at the reference `t ĉ + c_θ + A_χ`: a REDUCTION on the
terminal input at the shifted seam** (QED3.tex 31a47c5 l.17686–17696 at `A = c_θ + A_χ`,
`A_1 = t ĉ`; the premise "the real covariance" of l.18221). PREMISE, named first:
`‖F_k(A_{χ'})⁻¹‖ ≤ 𝒮` in the block Schur norm of weight one at the seam of the character
`χ'_ν = (θ_ν + π)/q` (eq:interacting-terminal-input l.17409–17413; at every real character by
`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`). WEAKER than the print, said
first: the norm of weight one, not the weight `e^{γ^F d/2}` of l.17688; the bound `2𝒮` at the
given `𝒮`. At the chamber data of the stop level (`0 ≤ ρ ≤ 1`, odd `L > 1`, `k ≥ 1`, `μ > 0`,
`q ≠ 0`), a real twist `θ`, a real bond field `ĉ` with `|ĉ| ≤ M` and `t` with
`𝔦 = L^k |q| ‖t‖ M ≤ 1/4` and `146 𝔦 𝒮 ≤ 1/2`: `F_k(t ĉ + θ/(qT) + A_χ)` at the antiperiodic seam
`α_χ = π/q` is invertible and `‖F_k(t ĉ + θ/(qT) + A_χ)⁻¹‖ ≤ 2𝒮`. Proof: the fine gauge
`θ/(qT) + A_χ = A_{χ'} - ∇ω` (`linkField_twist_add_chamberSeamField_eq_sub_gradient`), the
enlargement at the seam `A_{χ'}` (`isUnit_det_blockedOperatorC_chamberProbe_of_terminalInput`), the
gauge covariance (`blockedOperatorC_chamber_sub_gradient`) and the determinant and the norm of a
unitary diagonal conjugate (`Matrix.det_diagonal_inv_mul_mul_diagonal`,
`Matrix.blockMajorantNorm_inv_diagonal_inv_mul_mul_diagonal`). -/
theorem isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_probe_le {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ : ℝ} (hμ : 0 < μ) {q : ℝ}
    (hq : q ≠ 0) (θ : Fin 3 → ℝ) (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
    {M : ℝ} (hM : ∀ l, |ĉ l| ≤ M) (t : ℂ) (h𝔦 : (L : ℝ) ^ k * |q| * ‖t‖ * M ≤ 1 / 4) {𝒮 : ℝ}
    (h𝒮 : 0 ≤ 𝒮)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N')
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * N')
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))⁻¹ : ℝ) ≤ 𝒮)
    (hsmall : 146 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) * 𝒮 ≤ 1 / 2) :
    IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) +
          ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))
        (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
          ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
            chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))).det ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q ((fun l ↦ t * (ĉ l : ℂ)) +
            ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
              chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)))
          (chamberSitePhase L k q ((fun l ↦ t * (ĉ l : ℂ)) +
            ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N' : ℕ) : ℝ)) : ℝ) : ℂ)) +
              chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))))⁻¹ : ℝ) ≤ 2 * 𝒮 := by
  have hα : ∀ ν, (fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)
      (Set.powersetCard.ofCard (Finset.card_singleton ν)) = (θ ν + Real.pi) / q := fun ν ↦ by
    change (θ (Set.powersetCard.ofSingleton.symm (Set.powersetCard.ofSingleton ν)) +
      Real.pi) / q = _
    rw [Equiv.symm_apply_apply]
  have hA := linkField_twist_add_chamberSeamField_eq_sub_gradient (T := L ^ k * N')
    (α := fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q) hq θ hα
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_pos (NeZero.pos L) k).ne')
  obtain ⟨hU, hB⟩ := isUnit_det_blockedOperatorC_chamberProbe_of_terminalInput hρ hρ1 L hLo hL
    k hk N' hμ q _ ĉ hM t h𝔦 h𝒮 hS hsmall
  have e2 : t • (fun l ↦ (ĉ l : ℂ)) = fun l ↦ t * (ĉ l : ℂ) := rfl
  have hc : ∀ (f : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) → ℝ)
      (a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)),
      ‖((Circle.toUnits (Circle.exp (f a)) : ℂˣ) : ℂ)‖ = 1 := fun f a ↦ by
    simp only [Circle.toUnits_apply, Units.val_mk0, Circle.norm_coe]
  rw [e2] at hU hB
  rw [hA, ← add_sub_assoc]
  simp only [siteCast_rfl] at hU hB ⊢
  rw [blockedOperatorC_chamber_sub_gradient L k N' ρ ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
    μ q hη]
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_diagonal_inv_mul_mul_diagonal]
    exact hU
  · rw [Matrix.blockMajorantNorm_inv_diagonal_inv_mul_mul_diagonal _ _ _ _ (hc _)]
    exact hB

/-- **prop:interacting-one-cell in one frame with the enlarged inverse at the reference
discharged: a REDUCTION** (QED3.tex 31a47c5 l.18184–18216, proof l.18220–18233;
eq:interacting-enlarged-inverse l.17686–17696 at `t ĉ + c_θ + A_χ`). WEAKER than the print, said
first: everything said first in `exists_oneCellFreeLog_and_oneCellError_of_seam_factorInput` (the
coarse inverse at `2 g_1`, so the first factor condition l.18080 at a factor 2); the enlarged
inverse at the reference is `2𝒮₀` in the norm of weight one, with `𝒮₀` the existential constant of
`exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`, not the calibrated
`𝒮 = C^F (24/γ^F)³` of l.17440; the two conditions on it (`146 ε_B 𝒮_r ≤ 1/2`,
`226 𝒮_r² ≤ C_r²`) are asked at the one constant `𝒮 ≥ 2𝒮₀`. THE CONSTANTS, from the binders:
`𝒮`, `M₀` and `a` are bound after `(ρ, L, ε, α_h)` only, `ē₀` after the rate `κ`, all four before
every datum. PREMISES, named first: those of
`exists_oneCellFreeLog_and_oneCellError_of_seam_factorInput` except the enlarged inverse at the
reference and `1 ≤ 𝒮_r`: the activity and mass bounds, the domain, the field rows, the bounds of
`W` and of the phases along the curve, the factor and stop conditions ((F) without the coarse and
the fine inverse at the reference) and (iii). DISCHARGED: `‖F_k(t ĉ + c_θ + A_χ)⁻¹‖ ≤ 2𝒮₀` for
every `t` of the disc and every real twist
(`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_probe_le` at the shifted
character, with `exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le` at the cube
side `L^m`, the coarse side `K'_k ≥ 2` and the mass `L^k μ̂_K ≤ 1`; `L^k q_k ‖t‖ M ≤ q_k^{3ε}` with
`M = C_β/(e L^k)` from the stop clauses). Conclusion: that of
`exists_oneCellFreeLog_and_oneCellError_of_seam_strip`. -/
theorem exists_oneCellFreeLog_and_oneCellError_of_seam_fieldInput {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      M₀ ≤ ((L ^ m : ℕ) : ℝ) → 1 ≤ k →
      ∀ hlev : (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))),
      2 ≤ chamberFlowSide L m T K k →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      ∀ mbar : ℝ, 0 < mbar → (∀ j ≤ k, (L : ℝ) ^ j * depthMass L mbar K ≤ 1) →
      ∀ (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ j, j < k → 0 < q j ∧ q j ≤ ē₀) →
        (∀ j, j < k → q (j + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * q j) →
        (∀ j, j < k → αχ (j + 1) = (L : ℝ) ^ (-(1 / 2) : ℝ) • αχ j) →
        (∀ j, j < k → ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1) →
        (∀ ν, Complex.exp (Complex.I * q 0 * αχ 0 (Set.powersetCard.ofSingleton ν)) = -1) →
        αχ k = (fun _ ↦ Real.pi / q k) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ h e Cβ D : ℝ, 0 < h → 0 < e → q k ≤ 1 → q k = e * √(η * ((L ^ k : ℕ) : ℝ)) →
      (η * ((L ^ k : ℕ) : ℝ) = h / L ∨ η * ((L ^ k : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ D →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ k * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 →
    let N₀ : (Fin 3 → ℕ) → ℂ → ℂ := fun c t ↦
        (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun b ↦ Complex.exp (Complex.I * (t * ((√η * periodizedSource
                (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
                (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell
                  (LatticeLink.congr (siteCast (pow_mul_chamberFlowSide_eq L m T K hlev
                    (Nat.zero_le k))) (Equiv.refl (Fin 3))
                    (LatticeLink.equivCubicalCell.symm b))) : ℝ) : ℂ))) *
              linkPhaseC (q 0)
                (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0)) b)
            i + (depthMass L mbar K : ℂ) • 1).det /
          (∑ i, bondDifferenceC (n := 2)
            (ZMod.torusCast (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC (q 0)
              (chamberSeamField (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0))) (αχ 0))) i +
            (depthMass L mbar K : ℂ) • 1).det
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ k * depthMass L mbar K
    let qc : ℝ := q k
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ k
    let 𝔓X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℂ) → ℂ := fun X ζ ↦
        accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
          (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
            (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          k X ζ
    let 𝔓 : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k), 𝔓X X (fun l ↦ t * (ĉ₀ l : ℂ))
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      𝔓 ĉ₀ t +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
            (chamberSitePhase L k qc (chamberSeamField
                (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
              (chamberSitePhase L k qc (chamberSeamField
                  (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))))) ^ i).trace / i
    let tx : ℝ := q k ^ (3 * ε) / (√h * Cβ)
    let g₁ : ℝ := (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm
    let pβ : ℝ := (D / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    let Cfr : ℝ := 2592 * Cd * count₀ * Cβ ^ 2 *
      (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h)
    let Bwr : ℝ := 16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
      Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ))
    let B₁ : ℝ := 16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q k ^ (2 * ε)
    (∀ c : Fin 3 → ℕ, AnalyticOnNhd ℂ (ℓ₀ (ĉ c)) (Metric.ball (0 : ℂ) tx)) ∧
      (∀ c : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, N₀ c t = Complex.exp (ℓ₀ (ĉ c) t)) ∧
      (∀ c c' : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, ℓ₀ (ĉ c) t = ℓ₀ (ĉ c') t) ∧
      (∀ (w : Fin 3 → ℤ) (ĉ' : (Fin 3 → ℕ) → LatticeLink
          (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ),
        (∀ c l, ĉ' c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
          periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
            (referenceCellForm p η (v + latticePoint η w) β c) (LatticeLink.equivCubicalCell l)) →
        ∀ c c' : Fin 3 → ℕ, ∀ t ∈ Metric.ball (0 : ℂ) tx, ℓ₀ (ĉ' c') t = ℓ₀ (ĉ c) t) ∧
      (∀ (c c' : Fin 3 → ℕ) (t : ℂ),
        ℓ₀ (ĉ (fun i ↦ 2 * c i)) t = ℓ₀ (ĉ (fun i ↦ 2 * c' i)) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ℓ₀ (ĉ c) (-t) = ℓ₀ (ĉ c) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℝ), starRingEnd ℂ (ℓ₀ (ĉ c) t) = ℓ₀ (ĉ c) t) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ‖t‖ * (√h * Cβ) < q k ^ (3 * ε) →
        ‖𝔓 (ĉ c) t‖ ≤ Cfr * q k ^ (-2 * ε) * ‖t‖ ^ 2 + Bwr) ∧
      (∀ (c : Fin 3 → ℕ) (t : ℂ), ‖t‖ ≤ q k ^ (3 * ε) / (1 + √h * Cβ) →
        ‖ℓ₀ (ĉ c) t‖ ≤ Cfr * q k ^ (4 * ε) + Bwr + B₁) ∧
      ∀ {hop hop' cs : ℝ}, 0 ≤ hop → 0 ≤ hop' →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ r (Fin.last 3) α α'‖ ≤ hop) →
      (∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2),
        ∑ α', ‖bondHopping (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ r
          (Fin.last 3) α α'‖ ≤ hop') →
      0 < cs → cs ≤ 1 / 8 →
      cs * (2 * √(hop * hop') + 6) ≤ (L : ℝ) ^ k * depthMass L mbar K / 2 →
      cs + q k ^ (3 * ε) ≤ 1 / 4 → Real.exp (cs + q k ^ (3 * ε)) * hop ≤ 8 →
      146 * (cs + q k ^ (3 * ε)) * 𝒮 ≤ 1 / 2 →
      1 ≤ cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) →
      ∀ c : Fin 3 → ℕ,
    let gD : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℂ) → ℂ → ℂ := fun C₀ t ↦
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
              (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC qc C₀)
            (chamberSitePhase L k qc C₀))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))
              (chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀)))
            -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
                (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC qc C₀)
              (chamberSitePhase L k qc C₀)))) ^ i).trace / i
    ∀ (θ : Fin 3 → ℝ) (sc : ℕ)
      [LinearOrder ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) × (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) sc
        (Fin 2 ⊕ Fin 2))]
      (cube : ChamberSite (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) →
        Fin 3 → ZMod (L * chamberFlowSide L m T K k))
      (α : ℝ) (εv mc : ℂ)
      (𝓔 : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℂ) × (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
            (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) sc
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
      (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
      (A : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)
      (V : ℂ → ExteriorAlgebra.WeightedEven (Pi.basisFun ℂ
        (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2)) 1),
    let Aθ : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ :=
      fun l ↦ A l + θ l.dir / (q k * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))
    let C₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℂ :=
      (fun l : LatticeLink
          (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) ↦
        ((θ l.dir / (q k * ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ)) :
          ℝ) : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
          fun _ ↦ Real.pi / q k
    let y : ℂ → ℂ := fun t ↦
      chamberTerminalDensity ρ μ L k (L * (L ^ m * chamberFlowSide L m T K k)) sc rfl cube qc α
        αc εv mc (connectedPolymers (L * chamberFlowSide L m T K k)) 𝔓X 𝓔 h𝓔 Aθ
        (fun l ↦ t * (ĉ c l : ℂ))
    let d : ℂ → ℂ := fun t ↦ (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))
      (chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀))).det
    let d₀ : ℂ := (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC qc C₀)
      (chamberSitePhase L k qc C₀)).det
    let dA : ℂ := (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc
        (chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))).det
    let 𝒜 := chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ
    let W : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℂ :=
      𝒜 - fun l ↦ ((θ l.dir / (q k * ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) :
        ℝ)) : ℝ) : ℂ)
    ∀ {wa : ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) sc (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℝ} {κa : ℝ} {dist : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K k)) → ℝ}
      {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℂ))}
      {Cr cκ cfl εB ϑ 𝔦 : ℝ}
      {Pc : Finset (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))}
      {wt : ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 →
        ℝ} [Fact (∀ g, 0 < wt g)],
    activityNorm wa κa dist dom 𝓔 ≤ ENNReal.ofReal (q k ^ (1 / 4 - 7 * ε)) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, (𝒜, fun l ↦ t * (ĉ c l : ℂ)) ∈ dom) →
    ‖mc‖ ≤ q k ^ (3 / 4 - 8 * ε) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))
      (chamberPairQuotient L k sc qc α (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)) i j‖ ≤ Cr) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc (𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc)))
      (chamberPairQuotient L k sc qc α (-(𝒜 + (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))) i j‖ ≤ Cr) →
    0 ≤ εB → 0 ≤ ϑ → ϑ * hop ≤ 8 → 𝔦 ≤ 1 / 4 →
    (∀ x, bondChargeC (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x.1) ∈ Pc ∧
        torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
          (siteCast rfl (chamberNeighbor
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) x
            (Fin.last 3)).1) ∈ Pc) →
    (∀ x, ‖bondChargeC (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * εB) →
    (∀ x, ‖Complex.I * qc * nestedPhaseMap
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
      3 / 2 * εB * (if torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k))
        (siteCast rfl x) ∈ Pc then 1 else 0)) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      bondChargeC (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (fun l ↦ Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
        ‖bondPhaseC (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (fun l ↦ linkPhaseC qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) l *
            Complex.exp (s * (Complex.I * qc * W (LatticeLink.equivCubicalCell.symm l)))) x
          (Fin.last 3)‖ ≤ ϑ) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) * fun y ↦
          Units.mk0 (Complex.exp (s * (Complex.I * qc * nestedPhaseMap
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) L k ZMod.torusLift
            (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
            (Complex.exp_ne_zero _)) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((chamberSitePhase L k qc ((fun l ↦ t * (ĉ c l : ℂ)) + C₀) * fun y ↦
          Units.mk0 (Complex.exp (s * (Complex.I * qc * nestedPhaseMap
            (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) L k ZMod.torusLift
            (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
            (Complex.exp_ne_zero _)) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) →
    146 * εB * 𝒮 ≤ 1 / 2 → 1 ≤ Cr → 226 * 𝒮 ^ 2 ≤ Cr ^ 2 → 0 ≤ cfl →
    4 * Cr * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 * (2 * g₁) ≤
      q k ^ (-(1 / 4) + ε) →
    4 * (2 * Cr + cκ + 5 * cfl + 6) * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 ≤
      q k ^ (-ε) →
    εB ≤ q k ^ (1 - ε) / 2 → (∀ g, q k ^ (-(1 / 4) + ε) ≤ wa g) → 0 ≤ cκ →
    (∀ y, ∑ Z ∈ connectedPolymers (L * chamberFlowSide L m T K k) with y ∈ Z,
      Real.exp (-κa * dist Z) ≤ cκ) →
    (∀ g, wt g = Cr⁻¹ * q k ^ (-(1 / 4) + ε)) →
    (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V t) = chamberStepInteraction ρ μ L k
      (L * (L ^ m * chamberFlowSide L m T K k)) sc rfl cube qc α αc mc
      (connectedPolymers (L * chamberFlowSide L m T K k)) 𝓔
      (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ)
      (fun l ↦ t * (ĉ c l : ℂ))) →
    AnalyticOnNhd ℂ V (Metric.ball 0 tx) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, (blockedOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * (L ^ m * chamberFlowSide L m T K k)) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qc (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ +
        (fun l ↦ t * (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))
      (chamberSitePhase L k qc
        (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m T K k)) rfl Aθ +
          (fun l ↦ t * (ĉ c l : ℂ)) +
          chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) αc))).det ≠ 0) →
    q k ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
    52 * (16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q k ^ (2 * ε)) *
        Real.exp (-(cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))) ≤
      q k ^ (1 / 4 - 9 * ε) →
    (∀ t ∈ Metric.ball (0 : ℂ) tx, ∃ r₁ : ℂ,
      y t = Complex.exp (-(εv * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℂ) ^ 3) +
        𝔓 (ĉ c) t) * (d t / dA) * (1 + r₁) ∧ ‖r₁‖ ≤ 1 / 2 * q k ^ (1 / 4 - 9 * ε)) ∧
    (∀ t ∈ Metric.ball (0 : ℂ) tx, Complex.exp (gD C₀ t) = d t / d₀) ∧
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball 0 tx) ∧ G 0 = 0 ∧
      Set.EqOn (Complex.exp ∘ G) (fun t ↦ y t / y 0) (Metric.ball 0 tx) ∧
      (∀ G' : ℂ → ℂ, ContinuousOn G' (Metric.ball 0 tx) →
        Set.EqOn (Complex.exp ∘ G') (fun t ↦ y t / y 0) (Metric.ball 0 tx) → G' 0 = 0 →
          Set.EqOn G' G (Metric.ball 0 tx)) ∧
      AnalyticOnNhd ℂ (fun t ↦ G t - ℓ₀ (ĉ c) t) (Metric.ball (0 : ℂ) tx) ∧ G 0 - ℓ₀ (ĉ c) 0 = 0 ∧
      ∀ t ∈ Metric.ball (0 : ℂ) tx, ‖G t - ℓ₀ (ĉ c) t‖ ≤ 3 * q k ^ (1 / 4 - 9 * ε) := by
  have hL1 : 1 < L := by omega
  obtain ⟨_ϑs, -, 𝒮₀, h𝒮₀, M₀s, Hs⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ L hL hL1
  obtain ⟨𝒮₁, h𝒮₁, M₀₁, a, ha, H1⟩ :=
    exists_oneCellFreeLog_and_oneCellError_of_seam_factorInput hρ hρ1 L hL hL5 hε hε2 hαh0 hαh1
  obtain ⟨𝒮, h𝒮, h𝒮₁le, h𝒮₀le⟩ : ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ 𝒮₁ ≤ 𝒮 ∧ 2 * 𝒮₀ ≤ 𝒮 :=
    ⟨max 𝒮₁ (2 * 𝒮₀), h𝒮₁.trans (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨M₀, hM₀₁, hM₀s⟩ : ∃ M₀ : ℝ, M₀₁ ≤ M₀ ∧ M₀s ≤ M₀ :=
    ⟨max M₀₁ M₀s, le_max_left _ _, le_max_right _ _⟩
  refine ⟨𝒮, h𝒮, M₀, a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H1⟩ := H1 κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hodd h4 hthr hM₀ hk hlev hK2 hrs mbar
    hmbar hm1 q αχ hq0 hq hα hχ hanti hαk Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ hsep p v
    hp hpv h e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm hcond ↦ ?_⟩
  have hL0 : 0 < L := NeZero.pos L
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  have hL0r : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := Nat.cast_pos.2 (pow_pos hL0 k)
  have hqk0 : 0 < q k := by
    rw [hes]
    exact mul_pos he (Real.sqrt_pos.2 (mul_pos hη hLk))
  have hbm : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1r)
  have hgm0 : 0 ≤ (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm :=
    add_nonneg (inv_nonneg.2 hbm.le) (div_nonneg (by norm_num) hμm0.le)
  have hx2 : 0 ≤ q k ^ (2 * ε) := Real.rpow_nonneg hqk0.le _
  have hcond₁ : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮₁ ^ 2) * q k ^ (2 * ε) ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans h𝒮₁) h𝒮₁le 2) (by norm_num))
      (mul_nonneg zero_le_two hgm0)) hx2) hcond
  have H1' := H1 CF CPph γw hγw hCF m T K k hLM hodd h4 hthr (hM₀₁.trans hM₀) hk hlev hK2 hrs
    mbar hmbar hm1 q αχ hq0 hq hα hχ hanti hαk Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ hsep
    p v hp hpv h e Cβ D hh he hqk1 hes hash hCβ hD ĉ hĉ μm hμm0 hμm hcond₁
  subst hCβ
  intro N₀ mj ej μ qc αc 𝔓X 𝔓 ℓ₀ tx g₁ pβ Cfr Bwr B₁
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := H1'
  set Cb : ℝ := 2 * √h * (1 + h + 3 * h ^ 2) * B
  have has0 : 0 < η * ((L ^ k : ℕ) : ℝ) := mul_pos hη hLk
  have hg₁0 : 0 ≤ g₁ := hgm0
  have hpβ0 : 0 ≤ pβ := pow_nonneg (add_nonneg (add_nonneg (div_nonneg
    (by linarith only [hD, hr]) has0.le)
    (mul_nonneg zero_le_two (Nat.cast_nonneg _))) (by norm_num)) 3
  have hmono16 : 16 * g₁ * (1328 * 𝒮₁ ^ 2) * pβ * q k ^ (2 * ε) ≤ B₁ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans h𝒮₁) h𝒮₁le 2)
        (by norm_num)) (mul_nonneg (by norm_num) hg₁0)) hpβ0) hx2
  refine ⟨c1, c2, c3, c4, c5, c6, c7, c8, fun c t ht ↦ (c9 c t ht).trans
    (add_le_add le_rfl hmono16), ?_⟩
  intro hop hop' cs hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146 hτ c gD θ sc _ _
    cube α εv mc 𝓔 h𝓔 A V Aθ C₀ y d d₀ dA 𝒜 W wa κa dist dom Cr cκ cfl εB ϑ 𝔦 Pc wt _
    hE hζ hm hH hHb hεB0 hϑ hϑh h𝔦 hcP hcε hd hz hψ hψ' hsmallB hCr hCK hcfl hg hs₂ hεB hwa
    hcκ0 hcκ hwt hVal hV hF hs₃ hcδ
  have hah : η * ((L ^ k : ℕ) : ℝ) ≤ h := by
    rcases hash with h1 | h1
    · rw [h1]
      exact div_le_self hh.le hL1r.le
    · rw [h1]
      exact div_le_self hh.le (one_le_pow₀ hL1r.le)
  have hm₀ : 0 < depthMass L mbar K := depthMass_pos hL1 hmbar K
  have hμ0 : 0 < (L : ℝ) ^ k * depthMass L mbar K := mul_pos (pow_pos hL0r k) hm₀
  have hμ1 : (L : ℝ) ^ k * depthMass L mbar K ≤ 1 := hm1 k le_rfl
  have hsh : 0 < √h := Real.sqrt_pos.2 hh
  have hCb : 0 < Cb :=
    mul_pos (mul_pos (mul_pos two_pos hsh)
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) hB
  have hcl := (stopClauses_mul_periodizedSource_referenceCellForm (N := L ^ k) hη he
    (pow_pos hL0 k) hB hβ hβz hB₁ hB₂ hsep hah p v c (ĉ c) (hĉ c)).2.2.2
  have hMc : ∀ l, |ĉ c l| ≤ Cb / e / ((L ^ k : ℕ) : ℝ) := fun l ↦ by
    rw [le_div_iff₀ hLk, mul_comm]
    exact hcl l
  have hX : 0 < q k ^ (3 * ε) := Real.rpow_pos_of_pos hqk0 _
  have hLk' : ((L ^ k : ℕ) : ℝ) ≠ 0 := hLk.ne'
  have hqe : q k ≤ √h * e := by
    rw [hes, mul_comm e]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hah) he.le
  have hM1 : ((L ^ k : ℕ) : ℝ) * (Cb / e / ((L ^ k : ℕ) : ℝ)) = Cb / e := by
    rw [mul_div_assoc', mul_div_cancel_left₀ _ hLk']
  have hrM1 : q k ^ (3 * ε) / (√h * Cb) * (Cb / e) = q k ^ (3 * ε) / (√h * e) := by
    have h1 : √h ≠ 0 := hsh.ne'
    have h2 : Cb ≠ 0 := hCb.ne'
    field_simp
  have hrM : (L : ℝ) ^ k * |q k| * tx * (Cb / e / ((L ^ k : ℕ) : ℝ)) ≤ q k ^ (3 * ε) := by
    rw [abs_of_pos hqk0]
    have e1 : (L : ℝ) ^ k * q k * tx * (Cb / e / ((L ^ k : ℕ) : ℝ)) =
        q k * (tx * (((L ^ k : ℕ) : ℝ) * (Cb / e / ((L ^ k : ℕ) : ℝ)))) := by
      rw [Nat.cast_pow]
      ring
    rw [e1, hM1]
    change q k * (q k ^ (3 * ε) / (√h * Cb) * (Cb / e)) ≤ q k ^ (3 * ε)
    rw [hrM1]
    calc q k * (q k ^ (3 * ε) / (√h * e)) = q k ^ (3 * ε) * (q k / (√h * e)) := by ring
      _ ≤ q k ^ (3 * ε) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (mul_pos hsh he)).2 hqe) hX.le
      _ = q k ^ (3 * ε) := mul_one _
  have h𝔦p : ∀ t ∈ Metric.ball (0 : ℂ) tx,
      (L : ℝ) ^ k * |q k| * ‖t‖ * (Cb / e / ((L ^ k : ℕ) : ℝ)) ≤ q k ^ (3 * ε) := by
    intro t ht
    rw [mem_ball_zero_iff] at ht
    refine le_trans ?_ hrM
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.le (by positivity))
      (div_nonneg (div_nonneg hCb.le he.le) hLk.le)
  have hcs0 : 0 ≤ cs + q k ^ (3 * ε) := add_nonneg hcs.le hX.le
  have h𝒮₀𝒮 : 𝒮₀ ≤ 𝒮 := by linarith only [h𝒮₀le, h𝒮₀]
  have hsm : ∀ t ∈ Metric.ball (0 : ℂ) tx,
      146 * ((L : ℝ) ^ k * |q k| * ‖t‖ * (Cb / e / ((L ^ k : ℕ) : ℝ))) * 𝒮₀ ≤ 1 / 2 := by
    intro t ht
    refine le_trans ?_ h146
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((h𝔦p t ht).trans
      (le_add_of_nonneg_left hcs.le)) (by norm_num)) h𝒮₀𝒮 (by linarith only [h𝒮₀])
      (mul_nonneg (by norm_num) hcs0)
  have hSeam := (Hs k hk (L ^ m) (chamberFlowSide L m T K k) hLM hodd h4 (hM₀s.trans hM₀) hK2
    _ hμ0 hμ1 (q k)
    (fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q k)).2.2
  have h2𝒮₀ : (1 : ℝ) ≤ 2 * 𝒮₀ := by linarith only [h𝒮₀]
  have h146₁ : 146 * (cs + q k ^ (3 * ε)) * 𝒮₁ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left h𝒮₁le (mul_nonneg (by norm_num) hcs0)).trans h146
  have hcδ₁ : 52 * (16 * g₁ * (1328 * 𝒮₁ ^ 2) * pβ * q k ^ (2 * ε)) *
      Real.exp (-(cs * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))) ≤
      q k ^ (1 / 4 - 9 * ε) :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmono16 (by norm_num))
      (Real.exp_pos _).le) hcδ
  have hsmallB' : 146 * εB * (2 * 𝒮₀) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left h𝒮₀le (mul_nonneg (by norm_num) hεB0)).trans hsmallB
  have hCK' : 226 * (2 * 𝒮₀) ^ 2 ≤ Cr ^ 2 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [h𝒮₀]) h𝒮₀le 2)
      (by norm_num)) hCK
  exact c10 hhop0 hhop0' hhop hhop' hcs hcs8 hcsμ hcsε hexpcs h146₁ hτ c θ sc cube α εv mc 𝓔 h𝓔
    A V hE hζ hm hH hHb h2𝒮₀
    (fun t ht ↦ (isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_probe_le hρ.le
      hρ1 L hL hL1 k hk (L * (L ^ m * chamberFlowSide L m T K k)) hμ0 hqk0.ne' θ (ĉ c) hMc t
      ((h𝔦p t ht).trans (by linarith only [hcsε, hcs])) (by linarith only [h𝒮₀]) hSeam
      (hsm t ht)).2)
    hεB0 hϑ hϑh h𝔦 hcP hcε hd hz hψ hψ' hsmallB' hCr hCK' hcfl hg hs₂ hεB hwa hcκ0 hcκ hwt hVal
    hV hF hs₃ hcδ₁

end AbelianGauge
