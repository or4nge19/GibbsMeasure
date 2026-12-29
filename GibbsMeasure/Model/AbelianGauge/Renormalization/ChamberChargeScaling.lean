/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBackgroundGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepSeam
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Activity

/-!
# The charge and the field enter the integrated density through their product

QED3.tex 31a47c5 l.7640–7643 (the block phases `e^{i e_k η_k τ_k B}`), l.10622–10629 (the
transports `U_B` of the Hölder quotients) and l.10650–10658 (the input density): the charge
enters the integrated density `y_k^x(A; C)` only through the phases of the total connection
`B = H_k^ph A + C + A_χ`, while the activities read the field itself. Rescaling the field, the
external connection and the character by `c ≠ 0`, the charge by `c⁻¹` and the activity by the
inverse rescaling leaves the density unchanged, and the activity norm does not see the rescaling
of its domain. At `c = c_k = L^{k/2}` and the level-zero charge `q = e_0` (so `c q = e_*`,
l.13340, l.13421) these carry the terminal data from the field `c_k A` to the field `A` of the
print (l.14038–14043).

* `chamberTerminalDensity_smul_eq_mul_charge`: `y(q; c α_χ; 𝓔(c⁻¹ ·); c A, c C)` is
  `y(c q; α_χ; 𝓔; A, C)` when the external families have the same sum.
* `activityNorm_preimage_equiv`: the activity norm of `ζ ↦ E(X; σ ζ)` on `σ⁻¹ dom` is that of
  `E` on `dom`, for an equivalence `σ`.
* `activityNorm_smul_preimage`: the same at `σ = (a • ·)`, `a ≠ 0`.

## References

* QED3.tex (31a47c5): l.7640–7643, l.10622–10658, l.13340, l.13421, l.14038–14043.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge.Extraction

variable {C D D' G : Type*} [Fintype G] [LinearOrder G]

/-- **The activity norm does not see a relabelling of its domain** ([RN1, eq:rg-activity-norm]):
for an equivalence `σ : D ≃ D'`, the norm of `ζ ↦ E(X; σ ζ)` on `σ⁻¹ dom` is the norm of `E` on
`dom`. -/
theorem activityNorm_preimage_equiv (w : G → ℝ) (κ : ℝ) (d : Finset C → ℝ) (dom : Set D')
    (E : Finset C → D' → ExteriorAlgebra ℂ (G → ℂ)) (σ : D ≃ D') :
    activityNorm w κ d (σ ⁻¹' dom) (fun X ζ ↦ E X (σ ζ)) = activityNorm w κ d dom E := by
  unfold activityNorm
  refine le_antisymm (iSup_le fun X ↦ iSup₂_le fun ζ hζ ↦ le_iSup_of_le X
    (le_iSup₂_of_le (σ ζ) hζ le_rfl)) (iSup_le fun X ↦ iSup₂_le fun ζ hζ ↦ le_iSup_of_le X
    (le_iSup₂_of_le (σ.symm ζ) (by rwa [Set.mem_preimage, Equiv.apply_symm_apply]) ?_))
  simp only [Equiv.apply_symm_apply, le_refl]

/-- **The activity norm of a rescaled activity**: for `a ≠ 0`, the norm of `ζ ↦ E(X; a ζ)` on
`{ζ | a ζ ∈ dom}` is the norm of `E` on `dom` (at `a = c_k⁻¹`: the activity of the printed field
read on the image domain `c_k dom`). -/
theorem activityNorm_smul_preimage [MulAction ℂ D] (w : G → ℝ) (κ : ℝ) (d : Finset C → ℝ)
    (dom : Set D) (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) {a : ℂ} (ha : a ≠ 0) :
    activityNorm w κ d {ζ | a • ζ ∈ dom} (fun X ζ ↦ E X (a • ζ)) = activityNorm w κ d dom E := by
  unfold activityNorm
  refine le_antisymm (iSup_le fun X ↦ iSup₂_le fun ζ hζ ↦ le_iSup_of_le X
    (le_iSup₂_of_le (a • ζ) hζ le_rfl)) (iSup_le fun X ↦ iSup₂_le fun ζ hζ ↦ le_iSup_of_le X
    (le_iSup₂_of_le (a⁻¹ • ζ) (show a • a⁻¹ • ζ ∈ dom by rwa [smul_inv_smul₀ ha]) ?_))
  simp only [smul_inv_smul₀ ha, le_refl]

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction

/-- **The charge and the field enter the integrated density through their product** (QED3.tex
31a47c5 l.7640–7643, l.10622–10629, l.10650–10658): for `c ≠ 0`, the integrated density at the
charge `q`, the character `c α_χ`, the activity `𝓔(X; c⁻¹ ζ)` and the fields `c A`, `c C` equals
the density at the charge `c q`, the character `α_χ`, the activity `𝓔` and the fields `A`, `C`,
when the external families have the same sum over the polymers at the two external connections.
At `c = c_k`, `q = e_0`, `c q = e_*` (`abs_mul_towerCurlScale_eq_of_stop`) and `C = 0` it carries
the terminal density at the field `c_k A` to the density at the field `A` and the charge `e_*`. -/
theorem chamberTerminalDensity_smul_eq_mul_charge (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 𝔓' : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {c : ℝ} (hc : c ≠ 0) (h𝔓 : ∑ X ∈ Pol, 𝔓' X ((c : ℂ) • C) = ∑ X ∈ Pol, 𝔓 X C) :
    chamberTerminalDensity ρ μk L k N sc hT cube q α (c • αχ) εv m Pol 𝔓'
        (fun X ζ ↦ 𝓔 X ((c : ℂ)⁻¹ • ζ)) (fun X ζ ↦ h𝓔 X ((c : ℂ)⁻¹ • ζ)) (c • A) ((c : ℂ) • C) =
      chamberTerminalDensity ρ μk L k N sc hT cube (c * q) α αχ εv m Pol 𝔓 𝓔 h𝓔 A C := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  have hB : chamberPhotonField L k N hT (c • A) + (c : ℂ) • C + chamberSeamField T (c • αχ) =
      (c : ℂ) • (chamberPhotonField L k N hT A + C + chamberSeamField T αχ) := by
    rw [chamberPhotonField_smul, chamberSeamField_smul, smul_add, smul_add]
  have hl : linkPhaseC q (chamberPhotonField L k N hT (c • A) + (c : ℂ) • C +
      chamberSeamField T (c • αχ)) =
      linkPhaseC (c * q) (chamberPhotonField L k N hT A + C + chamberSeamField T αχ) := by
    rw [hB]
    exact linkPhaseC_mul c q _
  have hs : chamberSitePhase L k q (chamberPhotonField L k N hT (c • A) + (c : ℂ) • C +
      chamberSeamField T (c • αχ)) =
      chamberSitePhase L k (c * q) (chamberPhotonField L k N hT A + C + chamberSeamField T αχ) := by
    rw [hB]
    exact (chamberSitePhase_mul L k c q _).symm
  have hQ : ∀ B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ,
      chamberPairQuotient L k sc q α ((c : ℂ) • B) = chamberPairQuotient L k sc (c * q) α B := by
    intro B
    simp only [chamberPairQuotient, pairTransport_ofReal_smul, mul_comm q c]
  have hQ1 : chamberPairQuotient L k sc q α (chamberPhotonField L k N hT (c • A) + (c : ℂ) • C +
      chamberSeamField T (c • αχ)) = chamberPairQuotient L k sc (c * q) α
        (chamberPhotonField L k N hT A + C + chamberSeamField T αχ) := by
    rw [hB]
    exact hQ _
  have hQ2 : chamberPairQuotient L k sc q α (-(chamberPhotonField L k N hT (c • A) +
      (c : ℂ) • C + chamberSeamField T (c • αχ))) = chamberPairQuotient L k sc (c * q) α
        (-(chamberPhotonField L k N hT A + C + chamberSeamField T αχ)) := by
    rw [hB, ← smul_neg]
    exact hQ _
  have hζ : (c : ℂ)⁻¹ • (chamberPhotonField L k N hT (c • A), (c : ℂ) • C) =
      (chamberPhotonField L k N hT A, C) := by
    rw [Prod.smul_mk, chamberPhotonField_smul, inv_smul_smul₀ hc', inv_smul_smul₀ hc']
  have hI : chamberStepInteraction ρ μk L k N sc hT cube q α (c • αχ) m Pol
      (fun X ζ ↦ 𝓔 X ((c : ℂ)⁻¹ • ζ)) (chamberPhotonField L k N hT (c • A)) ((c : ℂ) • C) =
      chamberStepInteraction ρ μk L k N sc hT cube (c * q) α αχ m Pol 𝓔
        (chamberPhotonField L k N hT A) C := by
    unfold chamberStepInteraction
    rw [hQ1, hQ2, hl, hs]
    simp only [hζ]
  have hl0 : linkPhaseC q (chamberSeamField T (c • αχ)) =
      linkPhaseC (c * q) (chamberSeamField T αχ) := by
    rw [chamberSeamField_smul]
    exact linkPhaseC_mul c q _
  have hs0 : chamberSitePhase L k q (chamberSeamField T (c • αχ)) =
      chamberSitePhase L k (c * q) (chamberSeamField T αχ) := by
    rw [chamberSeamField_smul]
    exact (chamberSitePhase_mul L k c q _).symm
  rw [chamberTerminalDensity_eq_terminalDensityAt, chamberTerminalDensity_eq_terminalDensityAt,
    h𝔓, hl0, hs0, hl, hs]
  exact congrArg _ (Subtype.ext hI)

end AbelianGauge
