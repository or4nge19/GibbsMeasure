/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepShift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivitySlope
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockCyclic

/-!
# The evaluation identity `h𝒴₀` of the step at level zero

QED3.tex 31a47c5, proof of thm:rgnl-current-step at `k = 0`: "Consequently `ev ∑_Y F(Y) = V_k^x`"
(l.12807–12809), with the shift identity (l.12753–12756, l.12795–12797), the localization sums
eq:rgnl-two-localization-sums (l.11593–11597) and the contour evaluations (l.12780–12787,
l.12802–12806), at the level-zero finite activity `levelZeroFiniteActivity` of lane C9
(eq:rgnl-finite-activity l.11559–11579 at `k = 0`).

**Weaker than the print, said first.** This is a REDUCTION on two premises, named first:
`h𝒴`, the component restriction of the FIRST localization at level zero (the first-localization
half of "The disconnected terms in both localizations vanish", prop:rgnl-finite-locality
l.11593; at `k ≥ 1` the same premise of
`exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_eq_chamberStep` is open too), and
`hΓ₀ : Γ_0(1) = F⁻¹` (lane C9's `AffineSignedPerm.exists_levelZeroCovariance_one_eq_inv` on its
gauge domain). The component restriction of the SECOND localization is not a premise: it is lane
C9's `interpolate_secondFamily_levelZero_eq_zero`, inside the subvolume substitution
`sum_levelZeroFiniteActivity_filter_subset` at `U = univ`. The evaluation is the level-zero one
in the normalisation of the block integration: `ev = R_48 ∘ secondEvaluation Φ₀ (inr ∘ φ) 0 0
(evalMatrix 1 δ_B) (evalMatrix 1 δ_{-B})`, `R_48 : W ↦ 48 W`, `W̄ ↦ W̄`
(`ChamberLevelZeroStepShift`: lane C9's `W` has two-point kernel `48`, the block integration's
`W` kernel `1`).

* `AbelianGauge.map_inl_comp_add_inr_eq_fluctuationShift`: `(inl ∘ f + inr)_* = shift_f ∘ inr_*`.
* `AbelianGauge.map_pairMap_prodMap_secondEvaluation_zero_map_inr`: the rescaled level-zero
  evaluation of an element of the first localization without shift is `(inr ∘ φ) ∘ pairMap R R̄`.
* `AbelianGauge.sum_firstActivity_levelZero_eq_of_interpolate`: under `h𝒴`, the first activities
  of the connected polymers sum to the first families `G₁(1, X)` (`G₂ = G₃ = 0`).
* `AbelianGauge.interpolate_levelZeroFirstFamily_const_eq_zero`: witness of `h𝒴` (photon fields
  constant in the weakening parameters).
* `AbelianGauge.map_gaussianForm_levelZeroFluctuation_eq_map_fortyEight_secondEvaluation_sum_add`:
  the fluctuation exponent at the substituted fields is `ev ∑_Y F_0(Y)` plus the `W`-free mass
  form at the means (`V_0^x` plus the mass slot of `ChamberLevelZeroStepMass`).
* `AbelianGauge.map_fortyEight_secondEvaluation_sum_levelZeroFiniteActivity_eq`: `h𝒴₀`,
  `ev ∑_{Y ∈ 𝒫} F_0(Y) = σ_* 𝒱_0 + (σ_* G_{m'} - (inr ∘ φ)_* G_{m'})` with
  `σ = inl ∘ pairMap ((48⁻¹ F)⁻ᵀ) 1 + inr ∘ φ` — the evaluated first vertices
  `-⟨Ψ̄^f, 48⁻¹ (D_{B+Z(1)} - D_B) Ψ^f⟩` plus the mass difference `-m' (⟨Ψ̄^f, Ψ^f⟩^ch -
  ⟨Ψ̄^c, Ψ^c⟩^ch)`: `V_0^x` at `φ = σ^c`, the first vertices in their Gaussian-form value (their
  first-vertex form in `map_gaussianForm_levelZeroFluctuation_eq_add_chamberStepInteraction` has
  this value by `sum_map_firstVertex_levelZero_eq_map_gaussianForm` under its evaluation
  hypotheses; not composed here).

## References

* QED3.tex 31a47c5: l.11559–11597, l.12753–12812.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

/-- **The substitution `ψ ↦ ψ + f ψ` of the old generators is the shift after `inr`.** -/
theorem map_inl_comp_add_inr_eq_fluctuationShift {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (y : ExteriorAlgebra R M) :
    ExteriorAlgebra.map (LinearMap.inl R N M ∘ₗ f + LinearMap.inr R N M) y =
      fluctuationShift f (ExteriorAlgebra.map (LinearMap.inr R N M) y) := by
  rw [fluctuationShift_map_inr, add_comm]

section Rescaled

variable {G F E : Type*} [Fintype G] [DecidableEq G] [Fintype F] [AddCommGroup E] [Module ℂ E]

/-- **The rescaled level-zero evaluation without shift**: at the readings `U = Ū = 0`, the
rescaling `R_P = pairMap P 1 × id` of the fluctuation generators fixes the `W`-free insertion
`inr ∘ φ`, so the evaluation of `(map inr) y` is the exterior map of `(inr ∘ φ) ∘ pairMap R Rb`. -/
theorem map_pairMap_prodMap_secondEvaluation_zero_map_inr (P : Matrix G G ℂ)
    (Φ₀ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (G ×ₗ Fin 2 → ℂ) × E) (φ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E)
    (R Rb : Matrix G F ℂ) (y : ExteriorAlgebra ℂ (F ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra.map ((pairMap P 1).prodMap LinearMap.id)
        (secondEvaluation Φ₀ (LinearMap.inr ℂ _ E ∘ₗ φ) 0 0 R Rb
          (ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _) y)) =
      ExteriorAlgebra.map ((LinearMap.inr ℂ _ E ∘ₗ φ) ∘ₗ pairMap R Rb) y := by
  rw [secondEvaluation_map_inr, pairMap_zero_zero, LinearMap.comp_zero, zero_add,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  refine congrArg (fun f ↦ ExteriorAlgebra.map f y) (LinearMap.ext fun g ↦ ?_)
  simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.inr_apply, map_zero,
    LinearMap.id_apply]

end Rescaled

section LevelZeroEvaluation

variable {T : ℕ} [NeZero T] {sc : ℕ}

/-- **The first activities of the connected polymers at level zero, a REDUCTION on `h𝒴`**
(QED3.tex 31a47c5 eq:rgnl-two-localization-sums l.11593–11597 at `k = 0`, first half,
`∑_Y E_{≤3}(Y) = ∑_X G_{≤3}(1, X)`): PROVIDED the component restriction `h𝒴` of the first
localization holds (the interpolated first families vanish on every parameter set `P` whose
`Y'(X, P)` is not a polymer of the family — the first-localization half of prop:rgnl-finite-locality
l.11593, not proved here), the first activities of lane C9's level-zero first families (no unit
generators: the substitution is the identity) summed over the polymers are the first families
`G₁(1, X)` (`G₂ = G₃ = 0`, l.11559–11561). -/
theorem sum_firstActivity_levelZero_eq_of_interpolate
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {K K' : ℕ} [NeZero K] [NeZero K'] (ρ q : ℝ)
    (L : ℕ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (h𝒴 : ∀ i, ∀ X ∈ 𝒳, ∀ P ⊆ univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _),
      X ∪ P.biUnion (Polymer.weakeningCells L) ∉ 𝒳 →
        Localization.interpolate ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) P
          (levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast T) q Zf i X) = 0) :
    ∑ X ∈ 𝒳, firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
        (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
        (levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast T) q Zf) X =
      ∑ X ∈ 𝒳, levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast T) q Zf 0 X 1 := by
  have h1 : ∀ X t, levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast T) q Zf 1 X t = 0 := fun _ _ ↦ rfl
  have h2 : ∀ X t, levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast T) q Zf 2 X t = 0 := fun _ _ ↦ rfl
  simp only [firstActivity, LinearMap.id_apply]
  rw [Finset.sum_comm, Fin.sum_univ_three,
    Localization.sum_localize 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
      (levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast T) q Zf 0) 𝒳 (h𝒴 0),
    Localization.sum_localize 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
      (levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast T) q Zf 1) 𝒳 (h𝒴 1),
    Localization.sum_localize 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
      (levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast T) q Zf 2) 𝒳 (h𝒴 2)]
  simp only [h1, h2, sum_const_zero, add_zero]

/-- **Witness of the premise `h𝒴`**: for a photon field constant in the weakening parameters,
`Z(s') = Z₀` (any `Z₀`, so the first families need not vanish), the component restriction of the
first localization holds for every polymer family (the interpolated terms of a constant family with
`P ≠ ∅` vanish, `interpolate_const_eq_zero_of_notMem`; `Y'(X, ∅) = X`). -/
theorem interpolate_levelZeroFirstFamily_const_eq_zero
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {K K' : ℕ} [NeZero K] [NeZero K'] (ρ q : ℝ)
    (L : ℕ) (Z₀ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) :
    ∀ i, ∀ X ∈ 𝒳, ∀ P ⊆ univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _),
      X ∪ P.biUnion (Polymer.weakeningCells L) ∉ 𝒳 →
        Localization.interpolate ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) P
          (levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast T) q
            (fun (_ : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) ↦ Z₀) i X) = 0 := by
  intro i X hX P hP hXP
  have hc : levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast T) q
      (fun (_ : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) ↦ Z₀) i X =
      fun _ ↦ levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast T) q
        (fun (_ : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) ↦ Z₀) i X 0 := by
    funext σ
    fin_cases i <;> rfl
  rw [hc]
  exact Localization.interpolate_const_eq_zero_of_notMem
    (P₀ := fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
    (Y' := fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L))
    (fun X ↦ levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast T) q
      (fun (_ : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) ↦ Z₀) i X 0)
    (fun X hX ↦ by simpa using hX) X hX P hP hXP

/-- **`h𝒴₀`: the evaluation identity of the step at level zero, a REDUCTION on `h𝒴` and `hΓ₀`**
(QED3.tex 31a47c5 l.12807–12809 at `k = 0`, "Consequently `ev ∑_Y F(Y) = V_k^x`", with the shift
identity l.12753–12756, l.12795–12797, eq:rgnl-two-localization-sums l.11593–11597, the first
contour l.12780–12787 and the polynomial contours l.12802–12806). PREMISES, named first:
`h𝒴` (the component restriction of the first localization at level zero, prop:rgnl-finite-locality
l.11593; not proved here) and `hΓ₀ : Γ_0(1) = F⁻¹` at the connection `B = 𝒜 + 𝒞` of the
activities (eq:local-level-zero-families l.7764 with l.7768; the conclusion of lane C9's
`AffineSignedPerm.exists_levelZeroCovariance_one_eq_inv` on its gauge domain, assumed here at the
given `F`). Data hypotheses as in lane C9's `sum_levelZeroFiniteActivity_filter_subset` (witness
`levelZeroSubvolumeData_five`); the second component restriction is that theorem's, not a premise.
For `T ≥ 3`, `s_c ≥ 1`, every photon field `Z(s')`, connection pair `ζ`, mass `m'`, insertions
`Φ₀`, `φ`: with `ev = R_48 ∘ secondEvaluation Φ₀ (inr ∘ φ) 0 0 (evalMatrix 1 δ_B)
(evalMatrix 1 δ_{-B})` (`R_48 : W ↦ 48 W`, `W̄ ↦ W̄`, `ChamberLevelZeroStepShift`) and
`σ = inl ∘ pairMap ((48⁻¹ F)⁻ᵀ) 1 + inr ∘ φ`,
`ev ∑_{Y ∈ 𝒫} F_0(Y) = σ_* gaussianForm (48⁻¹ (D_{B+Z(1)} - D_B)) + (σ_* G_{m'} -
(inr ∘ φ)_* G_{m'})`, `G_{m'} = gaussianForm (48⁻¹ m' · 1)`: the evaluated first vertices
`-⟨Ψ̄^f, (D_{B+Z} - D_B) Ψ^f⟩^ch` and the mass difference `-m' (⟨Ψ̄^f, Ψ^f⟩^ch - ⟨Ψ̄^c, Ψ^c⟩^ch)`,
i.e. `V_0^x` at `φ = σ^c` with the first vertices in their Gaussian-form value (their first-vertex
form in `map_gaussianForm_levelZeroFluctuation_eq_add_chamberStepInteraction` has this value by
`sum_map_firstVertex_levelZero_eq_map_gaussianForm` under its evaluation hypotheses; not composed
here). -/
theorem map_fortyEight_secondEvaluation_sum_levelZeroFiniteActivity_eq
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {K K' : ℕ} [NeZero K] [NeZero K']
    {Bt : Type*} [DecidableEq Bt] (β : (Fin 3 → ZMod T) → Bt) (ℓ : ℕ) [NeZero ℓ] (ρ m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod T) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (L : ℕ) (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒴 : ∀ i, ∀ X ∈ 𝒳, ∀ P ⊆ univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _),
      X ∪ P.biUnion (Polymer.weakeningCells L) ∉ 𝒳 →
        Localization.interpolate ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) P
          (levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast T) q Zf i X) = 0)
    (ζ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
    (Fm : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) (ChamberSite T × (Fin 2 ⊕ Fin 2)) ℂ)
    (hΓ₀ : levelZeroCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast T) β ℓ
      (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc
      (expLinkC q fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
      (1 : (Fin 3 → ZMod K) → ℂ) = Fm⁻¹)
    (hT : 3 ≤ T) (hsc : 1 ≤ sc) (hNK : sc * K = T) (h2ℓ : 2 * ℓ ≤ sc) (hL : 1 ≤ L)
    (hβ : IsTorusBlocks ℓ β)
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Φ₀ : ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E)
    (φ : ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E) :
    ExteriorAlgebra.map ((pairMap
        ((48 : ℂ) • (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ)) 1).prodMap LinearMap.id)
      (secondEvaluation Φ₀ (LinearMap.inr ℂ _ E ∘ₗ φ) 0 0
        (evalMatrix (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) (fun y : HolderPair T sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (ζ.1 + ζ.2) y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) (fun y : HolderPair T sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-(ζ.1 + ζ.2)) y.1.1.1 y.1.2.1)))
        (∑ Y ∈ 𝒳, levelZeroFiniteActivity (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast T) β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y)) =
      ExteriorAlgebra.map (LinearMap.inl ℂ _ E ∘ₗ pairMap ((48 : ℂ)⁻¹ • Fm)⁻¹ᵀ 1 +
          LinearMap.inr ℂ _ E ∘ₗ φ)
        (gaussianForm ((48 : ℂ)⁻¹ •
          (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC q (ζ.1 + ζ.2 + Zf 1)) i -
          ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (linkPhaseC q (ζ.1 + ζ.2)) i))) +
        (ExteriorAlgebra.map (LinearMap.inl ℂ _ E ∘ₗ pairMap ((48 : ℂ)⁻¹ • Fm)⁻¹ᵀ 1 +
            LinearMap.inr ℂ _ E ∘ₗ φ) (gaussianForm (((48 : ℂ)⁻¹ * m') • 1)) -
          ExteriorAlgebra.map (LinearMap.inr ℂ _ E ∘ₗ φ)
            (gaussianForm (((48 : ℂ)⁻¹ * m') • 1))) := by
  have hsing : ∀ c : Fin 3 → ZMod K, ({c} : Finset (Fin 3 → ZMod K)) ∈ 𝒳 := fun c ↦ (h𝒳 _).2 (by
    rw [coe_singleton, SimpleGraph.induce_singleton_eq_top]; exact SimpleGraph.connected_top)
  have hall : ∑ Y ∈ 𝒳, levelZeroFiniteActivity (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast T) β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y =
      ∑ Y ∈ 𝒳 with Y ⊆ univ, levelZeroFiniteActivity (sc := sc) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast T) β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y := by
    rw [filter_true_of_mem (s := 𝒳) fun Y _ ↦ subset_univ Y]
  have hG := secondEvaluation_sum_map_inr_levelZeroFirstFamily hT hsc ρ q α Φ₀
    (LinearMap.inl ℂ _ E ∘ₗ pairMap ((48 : ℂ)⁻¹ • Fm)⁻¹ᵀ 1 + LinearMap.inr ℂ _ E ∘ₗ φ)
    (ζ.1 + ζ.2) Zf hsing
  rw [← map_sum, secondEvaluation_map_inr, pairMap_zero_zero, LinearMap.comp_zero,
    zero_add] at hG
  rw [hall, sum_levelZeroFiniteActivity_filter_subset chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast T) β ℓ m Γ bL τ q α L (fun μ ↦ ZMod.torusCast_single _ μ) hNK h2ℓ hL hβ m'
      Zf h𝒳 ζ univ,
    filter_true_of_mem (s := 𝒳) fun Y _ ↦ subset_univ Y, vertex_univ_eq_one, map_sub, map_sub,
    map_inl_comp_add_inr_eq_fluctuationShift,
    map_fortyEight_secondEvaluation_fluctuationShift_levelZero_of_eq_inv chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast T) β ℓ m Γ bL τ q α L (ζ.1 + ζ.2) Fm hΓ₀,
    map_pairMap_prodMap_secondEvaluation_zero_map_inr, sum_add_distrib, map_add,
    sum_firstActivity_levelZero_eq_of_interpolate ρ q L Zf 𝒳 h𝒴, hG,
    map_comp_pairMap_sum_localInteraction_levelZero _ _ _ _ hsing,
    map_comp_pairMap_sum_localInteraction_levelZero _ _ _ _ hsing, add_sub_assoc]

/-- **`V_0^x` and the mass slot: the fluctuation exponent of the block integration as the evaluated
localization sum** (QED3.tex 31a47c5 eq:rg-step-first-exponent l.10979–10988 with l.12807–12809 at
`k = 0`). A REDUCTION on the same two premises, named first, as
`map_fortyEight_secondEvaluation_sum_levelZeroFiniteActivity_eq`: `h𝒴` (first-localization
component restriction) and `hΓ₀` (`Γ_0(1) = F⁻¹`). For a fluctuated connection `B_f = B + Z(1)`
(bound by `hZ`, `B = 𝒜 + 𝒞`), the image under `σ = inl ∘ pairMap ((48⁻¹ F)⁻ᵀ) 1 + inr ∘ φ` of the
fluctuation exponent `-⟨Ψ̄, 48⁻¹ (D_0(B_f) + m' - D_0(B)) Ψ⟩`, `D_0(X) = D_X + μ` (`μ` the mass
`m` of lane C9's data; the exponent of `val_blockIntegral_chamberLevelZeroDensity` at the
substituted fields), is `ev ∑_{Y ∈ 𝒫} F_0(Y)` plus the `W`-free mass form `(inr ∘ φ)_* G_{m'}` at
the means: `V_0^x` plus the mass part; at `φ = σ^c` the latter is the mass slot
`inr_* I_1^x[L m', 0]` of `map_smul_pairMap_gaussianForm_levelZero_eq_chamberStepInteraction`. -/
theorem map_gaussianForm_levelZeroFluctuation_eq_map_fortyEight_secondEvaluation_sum_add
    [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {K K' : ℕ} [NeZero K] [NeZero K']
    {Bt : Type*} [DecidableEq Bt] (β : (Fin 3 → ZMod T) → Bt) (ℓ : ℕ) [NeZero ℓ] (ρ m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    (τ : (CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod T) × SignedPerm (Fin 3) → ℂ))
    (q α : ℝ) (L : ℕ) (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒴 : ∀ i, ∀ X ∈ 𝒳, ∀ P ⊆ univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _),
      X ∪ P.biUnion (Polymer.weakeningCells L) ∉ 𝒳 →
        Localization.interpolate ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) P
          (levelZeroFirstFamily (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast T) q Zf i X) = 0)
    (ζ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
    (Fm : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) (ChamberSite T × (Fin 2 ⊕ Fin 2)) ℂ)
    (hΓ₀ : levelZeroCovariance chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast T) β ℓ
      (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) Γ bL sc
      (expLinkC q fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
      (expPhaseC q τ fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) cubeNeighbours
      (1 : (Fin 3 → ZMod K) → ℂ) = Fm⁻¹)
    (hT : 3 ≤ T) (hsc : 1 ≤ sc) (hNK : sc * K = T) (h2ℓ : 2 * ℓ ≤ sc) (hL : 1 ≤ L)
    (hβ : IsTorusBlocks ℓ β)
    (h𝒳 : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Φ₀ : ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E)
    (φ : ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E)
    (Bf : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (hZ : ζ.1 + ζ.2 + Zf 1 = Bf) :
    ExteriorAlgebra.map (LinearMap.inl ℂ _ E ∘ₗ pairMap ((48 : ℂ)⁻¹ • Fm)⁻¹ᵀ 1 +
        LinearMap.inr ℂ _ E ∘ₗ φ)
      (gaussianForm ((48 : ℂ)⁻¹ • ((∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q Bf) i) + (((m : ℝ) : ℂ) + m') • 1) -
        (48 : ℂ)⁻¹ • ((∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (ζ.1 + ζ.2)) i) + ((m : ℝ) : ℂ) • 1))) =
    ExteriorAlgebra.map ((pairMap
        ((48 : ℂ) • (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ)) 1).prodMap LinearMap.id)
      (secondEvaluation Φ₀ (LinearMap.inr ℂ _ E ∘ₗ φ) 0 0
        (evalMatrix (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) (fun y : HolderPair T sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (ζ.1 + ζ.2) y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) (fun y : HolderPair T sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-(ζ.1 + ζ.2)) y.1.1.1 y.1.2.1)))
        (∑ Y ∈ 𝒳, levelZeroFiniteActivity (sc := sc) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast T) β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y)) +
        ExteriorAlgebra.map (LinearMap.inr ℂ _ E ∘ₗ φ)
          (gaussianForm (((48 : ℂ)⁻¹ * m') • 1)) := by
  rw [map_fortyEight_secondEvaluation_sum_levelZeroFiniteActivity_eq β ℓ ρ m Γ bL τ q α L m' Zf
    h𝒴 ζ Fm hΓ₀ hT hsc hNK h2ℓ hL hβ h𝒳 Φ₀ φ, hZ]
  have hD : (48 : ℂ)⁻¹ • ((∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q Bf) i) + (((m : ℝ) : ℂ) + m') • 1) -
      (48 : ℂ)⁻¹ • ((∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (ζ.1 + ζ.2)) i) + ((m : ℝ) : ℂ) • 1) =
      (48 : ℂ)⁻¹ • ((∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q Bf) i) -
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (ζ.1 + ζ.2)) i)) + ((48 : ℂ)⁻¹ * m') • 1 := by
    simp only [smul_add, smul_sub, smul_smul, add_smul]
    abel
  rw [hD, gaussianForm_add, map_add]
  abel

end LevelZeroEvaluation

end AbelianGauge
