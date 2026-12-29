/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFlatDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationLogarithmOfFamily

/-!
# Reblocking the logarithm comparison at the levels `k ≥ 1`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison, "Reblocking" (l.13294–13313), at the third
term `E_k^*` of eq:rgfl-slot-recursion (l.13536–13540) at every level `k`, with the photon
fluctuation family a binder on each torus: the scaled correction is the reblocking along the leg
scaling `S_L` of the connected logarithm at the activity legs (eq:rgnl-scaled-correction,
l.12511–12515), and reblocking preserves agreement on flat polymers
(`Extraction.agreeOnFlat_reblockFamily_chamberLegScaling`).

* `chamberScaledCorrectionOf_eq_reblockFamily`: `E_k^*` at a photon fluctuation family is the
  reblocking of `E_k^#(m, 𝓔)` at the activity legs at that family (the twin of
  `chamberScaledCorrection_eq_reblockFamily`).
* `agreeOnFlat_chamberScaledCorrectionOf_of_activityLogarithm`: if the logarithms at the activity
  legs of two tori, each at its own data, family and incoming activity, agree on flat polymers on
  connection domains containing the scaled connections of the outgoing domains, the two scaled
  corrections agree on flat polymers on the outgoing domains.

REDUCTION, said first: the agreement of the logarithms at the activity legs is a premise. At the
levels `k ≥ 1` it is the local calculus of l.13245–13288 (the incoming activities, the first
localization with `M_k` and `Ψ`, the kernel coefficients, the Mayer identification) and is not
proved on the carrier; at `k = 0` the flow uses `levelZeroScaledCorrectionOf`, whose agreement is
`agreeOnFlat_levelZeroScaledCorrection_chamberFlowProjectedFamily`. Nothing here is a claim about
a mass gap.
-/

@[expose] public section

noncomputable section

namespace AbelianGauge

open Finset Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac
  AffineSignedPerm Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **`E_k^*` at a photon fluctuation family is the reblocking of `E_k^#` at the activity legs**
(QED3.tex 31a47c5 eq:rgnl-scaled-correction l.12511–12515): `chamberScaledCorrectionOf` at a
family `Z` is `reblockFamily` along `S_L` of `chamberActivityLogarithmOf` at `Z`
(`ExteriorAlgebra.map_comp_map`); the twin of `chamberScaledCorrection_eq_reblockFamily`, which
is its case at the torus's own family. -/
theorem chamberScaledCorrectionOf_eq_reblockFamily (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L]
    (α : ℝ) {κb : Type*} [Fintype κb] (M : ℕ) [NeZero M] (k K' : ℕ) [NeZero K']
    (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (ν' : ℝ) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (mₖ : ℂ)
    (Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K'))))
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) :
    chamberScaledCorrectionOf w ρ L α M k K' Z m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔 =
      reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
        (chamberLegScaling
          (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
          (show L ^ k * M ≤ L * L ^ k * M by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
        (connectionScale L (L ^ k) (M * K'))
        (chamberActivityLogarithmOf w ρ L α M k K' Z m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ 𝓔) := by
  funext Y ζ
  simp only [chamberScaledCorrectionOf, chamberActivityLogarithmOf, reblockFamily]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [← map_comp_map, AlgHom.comp_apply]

/-- **Reblocking the logarithm comparison at a level `k`** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13294–13313, at the third term of eq:rgfl-slot-recursion
l.13536–13540; REDUCTION, premise first: `hlog`, the agreement on flat polymers of the logarithms
at the activity legs, not proved here): on the tori with `K₁` and `K₂` blocks per side at a level
`k`, each with its own photon fluctuation family `Z_i`, polymer sets, leg weights, frames and
incoming activity `𝓔_i`, and with common scalars (the bare mass, the charge, the character, the
mode weight, the box radius and the incoming mass `m_k`), let `dom_i` be connection domains that
contain the scaled connections of the outgoing domains `dom'_i`. If the logarithms at the
activity legs `chamberActivityLogarithmOf` agree on flat polymers on `dom_i` at a margin `r ≥ 2`
with cubes of side `L^k M`, then the scaled corrections `chamberScaledCorrectionOf`, reblocked
over the wall-connected polymers, agree on flat polymers on `dom'_i` at the margin `r` with cubes
of side `L L^k M` (`chamberScaledCorrectionOf_eq_reblockFamily`,
`Extraction.agreeOnFlat_reblockFamily_chamberLegScaling`). The level-`k` form of
`agreeOnFlat_levelZeroScaledCorrectionOf_of_logarithm`; at the torus's own family the scaled
correction is `chamberScaledCorrection` (`chamberScaledCorrectionOf_weakenedBasisFluctuation`). -/
theorem agreeOnFlat_chamberScaledCorrectionOf_of_activityLogarithm (w : Fin 4 → ℝ) (ρ : ℝ)
    (L : ℕ) [NeZero L] (α : ℝ) {κb₁ κb₂ : Type*} [Fintype κb₁] [Fintype κb₂] (M : ℕ) [NeZero M]
    (k K₁ K₂ : ℕ) [NeZero K₁] [NeZero K₂]
    (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (ν' : ℝ) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (mₖ : ℂ)
    (Z₁ : ((Fin 3 → ZMod (M * K₁)) × κb₁ ⊕ NoncentralFace (Fin 3) L (M * K₁) → ℝ) →
      ((Fin 3 → ZMod (L * K₁)) ⊕ (Fin 3 → ZMod K₁) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₁)))) (Fin 3) → ℂ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K₁))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K₁))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K₁))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K₁)) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K₁))) × (Fin 2 ⊕ Fin 2))]
    (𝒳₁ : Finset (Finset (Fin 3 → ZMod (L * K₁))))
    (wl₁ : FirstLeg (L ^ k * (L * (M * K₁))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K₁))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl₁ j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl₁
      (ofLex g : (((Fin 3 → ZMod (L * (M * K₁))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf₁ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K₁)))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K₁)))) × SignedPerm (Fin 3) → ℂ))
    (τc₁ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K₁)))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K₁))) → ℂ))
    (𝒴₁ Λ₁ : Finset (Finset (Fin 3 → ZMod (L * K₁))))
    {din₁ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₁)))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₁)))) (Fin 3) → ℂ))}
    (𝓔₁ : Finset (Fin 3 → ZMod (L * K₁)) → din₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K₁))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (Z₂ : ((Fin 3 → ZMod (M * K₂)) × κb₂ ⊕ NoncentralFace (Fin 3) L (M * K₂) → ℝ) →
      ((Fin 3 → ZMod (L * K₂)) ⊕ (Fin 3 → ZMod K₂) → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₂)))) (Fin 3) → ℂ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K₂))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K₂))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K₂))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K₂)) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K₂))) × (Fin 2 ⊕ Fin 2))]
    (𝒳₂ : Finset (Finset (Fin 3 → ZMod (L * K₂))))
    (wl₂ : FirstLeg (L ^ k * (L * (M * K₂))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K₂))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl₂ j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl₂
      (ofLex g : (((Fin 3 → ZMod (L * (M * K₂))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf₂ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K₂)))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K₂)))) × SignedPerm (Fin 3) → ℂ))
    (τc₂ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K₂)))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K₂))) → ℂ))
    (𝒴₂ Λ₂ : Finset (Finset (Fin 3 → ZMod (L * K₂))))
    {din₂ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₂)))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₂)))) (Fin 3) → ℂ))}
    (𝓔₂ : Finset (Fin 3 → ZMod (L * K₂)) → din₂ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K₂))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    {dom₁ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₁)))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₁)))) (Fin 3) → ℂ))}
    {dom₂ : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₂)))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K₂)))) (Fin 3) → ℂ))}
    {dom'₁ : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K₁))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K₁))) (Fin 3) → ℂ))}
    {dom'₂ : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K₂))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K₂))) (Fin 3) → ℂ))}
    (hdom₁ : ∀ ζ ∈ dom'₁, connectionScale L (L ^ k) (M * K₁) ζ ∈ dom₁)
    (hdom₂ : ∀ ζ ∈ dom'₂, connectionScale L (L ^ k) (M * K₂) ζ ∈ dom₂)
    {r : ℕ} (hr : 2 ≤ r)
    (hlog : AgreeOnFlat (L ^ k * M) r
      (fun X (ζ : dom₁) ↦ chamberActivityLogarithmOf w ρ L α M k K₁ Z₁ m q αχ ν' 𝒳₁ p₀ wW wl₁
        τf₁ τc₁ 𝒴₁ Λ₁ mₖ 𝓔₁ X ζ.1)
      (fun X (ζ : dom₂) ↦ chamberActivityLogarithmOf w ρ L α M k K₂ Z₂ m q αχ ν' 𝒳₂ p₀ wW wl₂
        τf₂ τc₂ 𝒴₂ Λ₂ mₖ 𝓔₂ X ζ.1)) :
    AgreeOnFlat (L * L ^ k * M) r
      (fun X (ζ : dom'₁) ↦ chamberScaledCorrectionOf w ρ L α M k K₁ Z₁ m q αχ ν' 𝒳₁ p₀ wW wl₁
        τf₁ τc₁ 𝒴₁ Λ₁ (connectedPolymers (L * K₁)) mₖ 𝓔₁ X ζ.1)
      (fun X (ζ : dom'₂) ↦ chamberScaledCorrectionOf w ρ L α M k K₂ Z₂ m q αχ ν' 𝒳₂ p₀ wW wl₂
        τf₂ τc₂ 𝒴₂ Λ₂ (connectedPolymers (L * K₂)) mₖ 𝓔₂ X ζ.1) := by
  rw [chamberScaledCorrectionOf_eq_reblockFamily w ρ L α M k K₁ m q αχ ν' p₀ wW mₖ Z₁,
    chamberScaledCorrectionOf_eq_reblockFamily w ρ L α M k K₂ m q αχ ν' p₀ wW mₖ Z₂]
  exact agreeOnFlat_reblockFamily_chamberLegScaling (n := L ^ k) (L := L) (M := M) (Nc₁ := K₁)
    (Nc₂ := K₂) (Nu₁ := M * K₁) (Nu₂ := M * K₂) hr α hdom₁ hdom₂ hlog

end AbelianGauge
