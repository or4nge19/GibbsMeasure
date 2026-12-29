/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFirstCopy
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakeningFiniteActivityImage
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLiftActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructedSecondActivity

/-!
# The finite activity at the levels `k ≥ 1` along the common lift: the geometry

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13283 at `k ≥ 1` ("Common lifts
preserve the subpolymers, parameter sets, `P_0, Y'`, reconstruction memberships and
incompatibility"): the transport of `chamberFiniteActivity` from a smaller torus to a top torus
along the signed generator map `copyFirstAlgMap`, the cube lift `copyLift` and the parameter lift
`paramCopyLift`, with every geometric hypothesis of the two localizations proved (the level-zero
lemmas `filter_connectedPolymers_image_copyLift`, `filter_weakeningCells_subset_image_copyLift`,
`filter_powerset_image_paramCopyLift` read no level).

* `map_chamberFiniteActivity_copyLift`: a REDUCTION, said first. Its premises are the four
  ingredient identities of the local calculus at `k ≥ 1`: (sub) the reconstruction substitutions
  `Ψ` of the two tori correspond under `copyFirstAlgMap` at every polymer set inside `Y`; (V) the
  first families `G₁, G₂, G₃` (with `M_k(X, B)`, `J_k^#`, the incoming activity at the shifted
  connections and `y`) correspond at the indicator parameters of the root fibres; (I) the local
  terms correspond; (W) the shifts by `W_k^#` correspond at the indicator parameters on the first
  activity and the local term. None of the four is proved here or elsewhere on the carrier at
  `k ≥ 1`. The cube and parameter geometry is proved.

NARROWER THAN THE PRINT: the photon family only. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm Localization

namespace AbelianGauge

open Extraction OddCover Polymer

/-- REDUCTION, premises first: `hsub`, `hV`, `hI`, `hW`, the four ingredient identities of the
local calculus at `k ≥ 1` (QED3.tex 31a47c5 l.13259–13283), at the reconstruction substitutions,
the first families at the indicator parameters of the root fibres, the local terms and the shifts
by `W_k^#` of the two tori; none is proved on the carrier.
**The finite activity at the levels `k ≥ 1` along the common lift** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13245–13283, "Common lifts preserve the subpolymers, parameter sets,
`P_0, Y'`, reconstruction memberships and incompatibility"): for a set `Ỹ` of covering cubes
spanning with margin `2L + 1` below `L K'`, a polymer set `Y` in the reduction of `Ỹ`, two tori of
sides `L^k N₁ ∣ L^k N₂` with the unit tori `N₁ ∣ N₂`, cubes `(ℤ/L K')³`, `(ℤ/L K'')³` with
`K' ∣ K''`, and the connected polymers of the two cube tori, if the four ingredient identities
hold under `copyFirstAlgMap`, the cube lift and the parameter lift, then `copyFirstAlgMap` carries
`chamberFiniteActivity` of the smaller torus at `Y` to `chamberFiniteActivity` of the top torus at
the cube lift of `Y`. The subpolymer, parameter-set and root-fibre hypotheses are proved. -/
theorem map_chamberFiniteActivity_copyLift {L k N₁ N₂ K' K'' sc : ℕ} [NeZero L] [NeZero N₁]
    [NeZero N₂] [NeZero K'] [NeZero K''] (h : K' ∣ K'') (hN : N₁ ∣ N₂) {s : Type*}
    [DecidableEq s] [Fintype s] {Bc₁ Bc₂ : Type*} [DecidableEq Bc₁] [DecidableEq Bc₂]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p₁ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N₁)))
    (p₂ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N₂)))
    (β₁ : (Fin 3 → ZMod (L ^ k * N₁)) → Fin 3 → ZMod N₁)
    (β₂ : (Fin 3 → ZMod (L ^ k * N₂)) → Fin 3 → ZMod N₂) (m : ℝ) (Γ : Matrix s s ℂ)
    (τ₁ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * N₁)) × SignedPerm (Fin 3) → ℂ))
    (τ₂ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * N₂)) × SignedPerm (Fin 3) → ℂ))
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (ψ₁ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₁) → ℂˣ)
    (ψ₂ : (CubicalCell (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₂) → ℂˣ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ)
    (m' : ℂ)
    (E₁ : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (E₂ : Finset (Fin 3 → ZMod (L * K'')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (y₂ : Finset (Fin 3 → ZMod (L * K'')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (Z₁ : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (Z₂ : ((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ)
    (ζ₁ : (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ))
    (ζ₂ : (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ))
    (Bu B : Finset (Fin 3 → ℤ)) {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    {Y : Finset (Fin 3 → ZMod (L * K'))} (hY : Y ⊆ Yt.image (latticeProj (L * K'))) :
    let Φ := copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s
    let f := copyLift (mul_dvd_mul_left L h) Yt
    let g := paramCopyLift L h Yt
    let P₁ := fun X : Finset (Fin 3 → ZMod (L * K')) ↦
      ({c | weakeningCells L c ⊆ X} : Finset
        (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    let sub₁ := fun Y ↦ (ExteriorAlgebra.map (LinearMap.prodMap
      (LinearMap.id : ((((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _))
      (reconstructionSubstitutionMap p₁ γ w ρ V V' {x | cubeIndex sc (L * K') x ∈ Y} bT μT hT q
        (fun c ↦ (ζ₁.1 + ζ₁.2) (LatticeLink.equivCubicalCell.symm c))))).toLinearMap
    let sub₂ := fun Y ↦ (ExteriorAlgebra.map (LinearMap.prodMap
      (LinearMap.id : ((((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _))
      (reconstructionSubstitutionMap p₂ γ w ρ V V' {x | cubeIndex sc (L * K'') x ∈ Y} bT μT hT q
        (fun c ↦ (ζ₂.1 + ζ₂.2) (LatticeLink.equivCubicalCell.symm c))))).toLinearMap
    let G₁ := fun i X t ↦ map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _)
      (weakenedFirstFamily γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ V V' Z₁ ζ₁.1 ζ₁.2 E₁ y₁ i X t)
    let G₂ := fun i X t ↦ map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) _)
      (weakenedFirstFamily γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ V V' Z₂ ζ₂.1 ζ₂.2 E₂ y₂ i X t)
    let W₁ := fun s'' ↦ (fluctuationShift (pairMap
      (weakenedFluctuationField (sc := sc) γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ c'
        (ζ₁.1 + ζ₁.2) s'')
      (barWeakenedFluctuationField (sc := sc) γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ V V'
        (ζ₁.1 + ζ₁.2) s''))).toLinearMap
    let W₂ := fun s'' ↦ (fluctuationShift (pairMap
      (weakenedFluctuationField (sc := sc) γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ c'
        (ζ₂.1 + ζ₂.2) s'')
      (barWeakenedFluctuationField (sc := sc) γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ V V'
        (ζ₂.1 + ζ₂.2) s''))).toLinearMap
    let I₁ := fun X ↦ map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _)
      (localInteraction (fun x : ChamberSite (L ^ k * N₁) ↦ cubeIndex sc (L * K') x.1)
        (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 0)
        (ordinaryGen (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) 1) ν' m' (fun X ↦ E₁ X ζ₁) X)
    let I₂ := fun X ↦ map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) _)
      (localInteraction (fun x : ChamberSite (L ^ k * N₂) ↦ cubeIndex sc (L * K'') x.1)
        (ordinaryGen (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) 0)
        (ordinaryGen (L ^ k * N₂) sc s (Fin 3 → ZMod N₂) 1) ν' m' (fun X ↦ E₂ X ζ₂) X)
    (∀ U ⊆ Y, ∀ x, Φ (sub₁ U x) = sub₂ (U.image f) (Φ x)) →
    (∀ U ⊆ Y, ∀ i, ∀ X ∈ connectedPolymers (L * K'), X ⊆ U → ∀ P ⊆ univ \ P₁ X,
        X ∪ P.biUnion (weakeningCells L) = U → ∀ Q ⊆ P,
        Φ (G₁ i X (vertex (P₁ X) + ∑ j ∈ Q, Pi.single j 1)) =
          G₂ i (X.image f) (vertex ((P₁ X).image g) + ∑ j ∈ Q.image g, Pi.single j 1)) →
    (∀ X ∈ connectedPolymers (L * K'), X ⊆ Y → Φ (I₁ X) = I₂ (X.image f)) →
    (∀ X ∈ connectedPolymers (L * K'), X ⊆ Y → ∀ Q ⊆ Y \ X,
        ∀ x ∈ ({firstActivity (connectedPolymers (L * K')) P₁
                  (fun X P ↦ X ∪ P.biUnion (weakeningCells L)) sub₁ G₁ X, I₁ X} : Set _),
          Φ (W₁ (vertex X + ∑ j ∈ Q, Pi.single j 1) x) =
            W₂ (vertex (X.image f) + ∑ j ∈ Q.image f, Pi.single j 1) (Φ x)) →
    Φ (chamberFiniteActivity γ w ρ p₁ β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ c' V V' bT μT hT ν' m' E₁ y₁
        (connectedPolymers (L * K')) Z₁ ζ₁ Y) =
      chamberFiniteActivity γ w ρ p₂ β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ c' V V' bT μT hT ν' m' E₂ y₂
        (connectedPolymers (L * K'')) Z₂ ζ₂ (Y.image f) := by
  intro Φ f g P₁ sub₁ sub₂ G₁ G₂ W₁ W₂ I₁ I₂ hsub hV hI hW
  unfold chamberFiniteActivity
  exact map_finiteActivity_weakeningCells_image Φ.toAddMonoidHom
    (copyLift_injective (mul_dvd_mul_left L h) Yt) (paramCopyLift_injective h hadm)
    (connectedPolymers (L * K')) (connectedPolymers (L * K'')) sub₁ sub₂ G₁ G₂ W₁ W₂ I₁ I₂ Y
    (fun U hU ↦ filter_connectedPolymers_image_copyLift h hadm (hU.trans hY))
    (fun X _ hX ↦ filter_weakeningCells_subset_image_copyLift h hadm (hX.trans hY))
    (fun U hU X _ _ ↦ filter_powerset_image_paramCopyLift h hadm (hU.trans hY))
    hsub hV hI hW

end AbelianGauge
