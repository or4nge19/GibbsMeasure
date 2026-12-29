/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationInteraction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepFullStrengthDomain

/-!
# The activity part of the first contour evaluation at the step

Route step B2 of thm:rgnl-current-step, the first contour (QED3.tex 31a47c5 l.12776–12779: "For
`G_2, G_3`, evaluating `ψ^# + J_k^#(1, B, Z) Ψ` gives `H_k^#(B + Z) Ψ^f`"; the activity terms of
eq:rgnl-first-contour-evaluation, l.12780–12784). The shift `ψ^# ↦ ψ^# + J_k^# Ψ` of the families
`G₂`, `G₃` is `shiftRows` on the activity legs by `J^# = fromBlocks 0 0 Dᵀ 0`,
`D = H^#(1, B + Z) - H^#(1, B)`; with equal insertions the evaluation `ev_f` reads the generators
by `fromCols 1 X` (`X` the evaluated old legs at the background `B`), and the shift turns this
reading into `fromCols 1 (X + D)`. At full strength (B1, conjuncts 1 and 2, at both connections)
`X + D` is the evaluated old legs at `B + Z`: the shifted activity is evaluated at the connection
of the box point.

* `AbelianGauge.fromCols_one_add_fromCols_zero`, `AbelianGauge.secondEvaluation_map_inr_eq_map`:
  with equal insertions the unit readings `fromCols 1 0` and the old-leg readings `fromCols 0 X`
  read together as `fromCols 1 X`.
* `AbelianGauge.fromCols_one_mul_shiftRows_fromBlocks`: the column algebra of the shift.
* `AbelianGauge.secondEvaluation_map_inr_map_pairMap_of_mul`: the evaluation after a substitution
  of the generators.
* `AbelianGauge.add_localInteraction_zero`,
  `AbelianGauge.secondEvaluation_sum_map_inr_shift_localInteraction`: the evaluated contour
  differences of `G₂ + G₃` are the differences of the evaluated local interaction terms.
* `AbelianGauge.evalMatrix_add_sub_eq`, `AbelianGauge.eq_sub_of_localInteraction_congr`: algebra.
* `AbelianGauge.exists_chargeCeiling_secondEvaluation_sum_weakenedFirstFamily_sharp_chamberStep`:
  `G₂ + G₃` at the step, in the frame of the step, at every box point, for every activity `E`,
  site weight and mass, a THEOREM: `ev_f ∑_X (G₂ + G₃)(1, X)` is the evaluation at `B(z)` of the
  local interaction terms of `E` at `(𝒜 + A_χ + Z(1), 𝒞)` minus the evaluation at `B` of those at
  `(𝒜 + A_χ, 𝒞)` (B1 (1), (2) at both connections,
  `exists_chargeCeiling_chamberWeakenedFamilies_one_eq_chamberStep`).
* `AbelianGauge.exists_chargeCeiling_secondEvaluation_sum_weakenedFirstFamily_sharp_eq_chamberStep`:
  at the chain's activities (the remainder `𝓔^r` of the extraction, the mass term, the site weight
  `η_k³/48`, any mass `m'`): `ev_f ∑_X (G₂ + G₃)(1, X) = Φ'(I(𝒜 + Sq_k z, 𝒞)) - Φ'(I(𝒜, 𝒞))`,
  `I = chamberStepInteraction` (`secondEvaluation_sum_map_inr_localInteraction_chamber` at both
  connections). A THEOREM; it holds for every insertion `Φ'`, so the value of the evaluation on
  the unit labels does not enter (label L5 of `secondEvaluation`).
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Localization

section Generic

/-- **The unit readings and the old-leg readings together**:
`fromCols 1 0 + fromCols 0 X = fromCols 1 X`. -/
theorem fromCols_one_add_fromCols_zero {G A : Type*} [DecidableEq G] (X : Matrix G A ℂ) :
    fromCols (1 : Matrix G G ℂ) 0 + fromCols 0 X = fromCols 1 X := by
  ext i j
  rcases j with j | j <;> simp

/-- **With equal insertions the evaluation reads `fromCols 1 X`** (the instances `ev`, `ev_f` of
`secondEvaluation`, label L5): `secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0) (fromCols 0 X)
(fromCols 0 Xb)` on an element `y` of the first localization is the exterior map of
`Φ ∘ pairMap (fromCols 1 X) (fromCols 1 Xb)`. -/
theorem secondEvaluation_map_inr_eq_map {G A E : Type*} [Fintype G] [DecidableEq G] [Fintype A]
    [AddCommGroup E] [Module ℂ E] (Φ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (G ×ₗ Fin 2 → ℂ) × E)
    (X Xb : Matrix G A ℂ) (y : ExteriorAlgebra ℂ ((G ⊕ A) ×ₗ Fin 2 → ℂ)) :
    secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0) (fromCols 0 X) (fromCols 0 Xb)
        (ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _) y) =
      ExteriorAlgebra.map (Φ ∘ₗ pairMap (fromCols 1 X) (fromCols 1 Xb)) y := by
  have h : pairMap (fromCols (1 : Matrix G G ℂ) 0) (fromCols 1 0) +
      pairMap (fromCols 0 X) (fromCols 0 Xb) = pairMap (fromCols 1 X) (fromCols 1 Xb) :=
    LinearMap.ext fun v ↦ by
      rw [LinearMap.add_apply, pairMap_add_pairMap_apply, fromCols_one_add_fromCols_zero,
        fromCols_one_add_fromCols_zero]
  rw [secondEvaluation_map_inr, ← LinearMap.comp_add, h]

/-- **The shift of the activity legs in the readings** (QED3.tex 31a47c5 l.12776–12779, the column
algebra of "evaluating `ψ^# + J_k^# Ψ`"): for `U` the activity legs (the right summand) and
`J = fromBlocks 0 0 Dᵀ 0` (`ψ_a ↦ ψ_a + ∑_g D g a Ψ_g` on an activity leg `a`),
`fromCols 1 X * shiftRows U J = fromCols 1 (X + D)`. -/
theorem fromCols_one_mul_shiftRows_fromBlocks {G A : Type*} [Fintype G] [DecidableEq G]
    [Fintype A] [DecidableEq (G ⊕ A)] {U : Finset (G ⊕ A)} (hU : ∀ j, j ∈ U ↔ j.isRight = true)
    (X D : Matrix G A ℂ) :
    fromCols (1 : Matrix G G ℂ) X * shiftRows U (fromBlocks 0 0 Dᵀ 0) = fromCols 1 (X + D) := by
  refine mul_shiftRows_eq (fun k' j hj ↦ ?_) (fun k' j hj ↦ ?_)
  · rcases j with g | a
    · simp [hU] at hj
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  · rcases j with g | a
    · simp
    · simp [hU] at hj

/-- **The evaluation after a substitution of the generators**: if the substitution `(S, Sb)`
carries the readings `fromCols 1 X`, `fromCols 1 Xb` to `fromCols 1 Xz`, `fromCols 1 Xbz`, the
evaluation with equal insertions after it is the evaluation with the readings `Xz`, `Xbz`. -/
theorem secondEvaluation_map_inr_map_pairMap_of_mul {G A E : Type*} [Fintype G] [DecidableEq G]
    [LinearOrder G] [Fintype A] [LinearOrder (G ⊕ A)] [AddCommGroup E] [Module ℂ E]
    (Φ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (G ×ₗ Fin 2 → ℂ) × E) {X Xb Xz Xbz : Matrix G A ℂ}
    {S Sb : Matrix (G ⊕ A) (G ⊕ A) ℂ} (hS : fromCols (1 : Matrix G G ℂ) X * S = fromCols 1 Xz)
    (hSb : fromCols (1 : Matrix G G ℂ) Xb * Sb = fromCols 1 Xbz)
    (y : ExteriorAlgebra ℂ ((G ⊕ A) ×ₗ Fin 2 → ℂ)) :
    secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0) (fromCols 0 X) (fromCols 0 Xb)
        (ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _)
          (ExteriorAlgebra.map (pairMap S Sb) y)) =
      secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0) (fromCols 0 Xz) (fromCols 0 Xbz)
        (ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _) y) := by
  rw [secondEvaluation_map_inr_eq_map, secondEvaluation_map_inr_eq_map, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, LinearMap.comp_assoc, pairMap_comp_pairMap, hS, hSb]

/-- **The local interaction terms are the activity and the mass terms** (`I(X) = 𝓔(X)` plus, on a
single cube, the mass form): `F X + I[m, 0](X) = I[m, F](X)`. -/
theorem add_localInteraction_zero {G C V s : Type*} [Finite G] [LinearOrder G] [DecidableEq C]
    [Fintype V] [Fintype s] [DecidableEq s] (cube : V → C) (ψ ψb : V × s → G)
    (ν : ℝ) (m : ℂ) (F : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (X : Finset C) :
    F X + localInteraction cube ψ ψb ν m 0 X = localInteraction cube ψ ψb ν m F X := by
  simp only [localInteraction, Pi.zero_apply, sub_eq_add_neg, zero_add]

/-- **The evaluated contour differences of the activity families** (QED3.tex 31a47c5
l.12776–12779): for an activity `E` read at the pairs `p₁` (shifted photon field) and `p₀`, and
the mass terms `I[m, 0]`, the evaluation with equal insertions at the readings `X`, `Xb` of
`∑_X (inr (S E(X, p₁) - E(X, p₀)) + inr (S I[m, 0](X) - I[m, 0](X)))`, with `S` carrying the
readings to `Xz`, `Xbz`, is the evaluation at `Xz`, `Xbz` of the local interaction terms of `E` at
`p₁` minus the evaluation at `X`, `Xb` of those at `p₀`. -/
theorem secondEvaluation_sum_map_inr_shift_localInteraction {G A E C V s P : Type*} [Fintype G]
    [DecidableEq G] [LinearOrder G] [Fintype A] [LinearOrder (G ⊕ A)] [AddCommGroup E]
    [Module ℂ E] [DecidableEq C] [Fintype V] [Fintype s] [DecidableEq s]
    (cube : V → C) (ψ ψb : V × s → (G ⊕ A) ×ₗ Fin 2) (ν : ℝ) (m : ℂ) (Pol : Finset (Finset C))
    (Φ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (G ×ₗ Fin 2 → ℂ) × E) {X Xb Xz Xbz : Matrix G A ℂ}
    {S Sb : Matrix (G ⊕ A) (G ⊕ A) ℂ} (hS : fromCols (1 : Matrix G G ℂ) X * S = fromCols 1 Xz)
    (hSb : fromCols (1 : Matrix G G ℂ) Xb * Sb = fromCols 1 Xbz)
    (Ef : Finset C → P → ExteriorAlgebra ℂ ((G ⊕ A) ×ₗ Fin 2 → ℂ)) (p₁ p₀ : P) :
    secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0) (fromCols 0 X) (fromCols 0 Xb)
        (∑ Y ∈ Pol, (ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _)
          (ExteriorAlgebra.map (pairMap S Sb) (Ef Y p₁) - Ef Y p₀) +
          ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _)
            (ExteriorAlgebra.map (pairMap S Sb) (localInteraction cube ψ ψb ν m 0 Y) -
              localInteraction cube ψ ψb ν m 0 Y))) =
      secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0) (fromCols 0 Xz) (fromCols 0 Xbz)
          (∑ Y ∈ Pol, ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _)
            (localInteraction cube ψ ψb ν m (fun Y ↦ Ef Y p₁) Y)) -
        secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0) (fromCols 0 X) (fromCols 0 Xb)
          (∑ Y ∈ Pol, ExteriorAlgebra.map (LinearMap.inr ℂ (G ×ₗ Fin 2 → ℂ) _)
            (localInteraction cube ψ ψb ν m (fun Y ↦ Ef Y p₀) Y)) := by
  simp only [← add_localInteraction_zero cube ψ ψb ν m (fun Y ↦ Ef Y p₁),
    ← add_localInteraction_zero cube ψ ψb ν m (fun Y ↦ Ef Y p₀), map_sum, map_add, map_sub,
    secondEvaluation_map_inr_map_pairMap_of_mul Φ hS hSb, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun Y _ ↦ by abel

/-- **Full strength in the evaluated readings**: if `W₀ = H₀` and `W₁ = H₁`, then
`evalMatrix H₀ δ₀ + (evalMatrix W₁ δ₁ - evalMatrix W₀ δ₀) = evalMatrix H₁ δ₁`. -/
theorem evalMatrix_add_sub_eq {C V Q : Type*} [Fintype C] {H₀ H₁ W₀ W₁ : Matrix C V ℂ}
    {δ₀ δ₁ : Matrix Q C ℂ} (h₀ : W₀ = H₀) (h₁ : W₁ = H₁) :
    evalMatrix H₀ δ₀ + (evalMatrix W₁ δ₁ - evalMatrix W₀ δ₀) = evalMatrix H₁ δ₁ := by
  rw [h₀, h₁]
  abel

/-- **Moving the pair of a local interaction difference** (algebra): if
`a = f₁ (∑_X g (I[m, E(·, (p₁', c))](X))) - f₀ (∑_X g (I[m, E(·, (p₀, c))](X)))`, `p₁' = p₁` and
the two evaluations are `v₁`, `v₀` at `(p₁, c)`, `(p₀, c)`, then `a = v₁ - v₀`. -/
theorem eq_sub_of_localInteraction_congr {G C V s P P' W T : Type*} [Finite G] [LinearOrder G]
    [DecidableEq C] [Fintype V] [Fintype s] [DecidableEq s] [AddCommMonoid W]
    [AddCommGroup T] {cube : V → C} {ψ ψb : V × s → G} {ν : ℝ} {m : ℂ} {Pol : Finset (Finset C)}
    (f₁ f₀ : W → T) (g : ExteriorAlgebra ℂ (G → ℂ) → W)
    (Ef : Finset C → P × P' → ExteriorAlgebra ℂ (G → ℂ)) {p₁ p₁' p₀ : P} {c : P'} {a v₁ v₀ : T}
    (h : a = f₁ (∑ X ∈ Pol, g (localInteraction cube ψ ψb ν m (fun X ↦ Ef X (p₁', c)) X)) -
      f₀ (∑ X ∈ Pol, g (localInteraction cube ψ ψb ν m (fun X ↦ Ef X (p₀, c)) X)))
    (hp : p₁' = p₁)
    (h₁ : f₁ (∑ X ∈ Pol, g (localInteraction cube ψ ψb ν m (fun X ↦ Ef X (p₁, c)) X)) = v₁)
    (h₀ : f₀ (∑ X ∈ Pol, g (localInteraction cube ψ ψb ν m (fun X ↦ Ef X (p₀, c)) X)) = v₀) :
    a = v₁ - v₀ := by
  rw [h, hp, h₁, h₀]

end Generic

section Step

open Classical in
/-- **`G₂ + G₃` at the step, a theorem** (route step B2 of thm:rgnl-current-step, QED3.tex
31a47c5 l.12776–12779: "For `G_2, G_3`, evaluating `ψ^# + J_k^#(1, B, Z) Ψ` gives
`H_k^#(B + Z) Ψ^f`", with B1 (1), (2) `H_k(1, B) = H_k(B)` at both connections, l.12748–12751).
In the frame of `exists_chargeCeiling_secondEvaluation_sum_weakenedFirstFamily_zero_chamberStep`
(charge ceiling `ē₀`, cube threshold `M₀`, `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}`, the background
`B = 𝒯 + A_χ`, the pair `ζ = (𝒜, 𝒞)`, a box point `z` with `B(z) = 𝒜 + Sq_k z + 𝒞 + A_χ`), for
every activity `E` of the families, site weight `ν'`, mass `m'` (the mass terms
`y = I[m', 0]`) and insertion `Φ`: with `ev_f = secondEvaluation Φ Φ` at the readings
`R = fromCols 0 (evalMatrix H_k(B) δ_k(B))`, `R̄` at `-B`, the evaluated families
`∑_{X ∈ 𝒫_k} (G₂ + G₃)(1, X)` are the evaluation at the readings of `B(z)` of the local
interaction terms of `E` at `(𝒜 + A_χ + Z(1), 𝒞)` minus the evaluation at the readings of `B` of
those at `(𝒜 + A_χ, 𝒞)`. Since the statement holds for every insertion `Φ`, the value of the
evaluation on the unit labels does not enter. -/
theorem exists_chargeCeiling_secondEvaluation_sum_weakenedFirstFamily_sharp_chamberStep {ρ : ℝ}
    (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ → 0 ≤ μ → μ ≤ 1 →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 + chamberSeamField
              (L ^ k * (L * (M * K'))) αχ →
      ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ = connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
          (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C') →
      ∀ p₀ : ℝ, p₀ ≤ q ^ (-ε / 4) →
      ∀ z ∈ Set.univ.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
          NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀,
      ∀ Bz : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
        Bz = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            chamberPhotonField L k (L * (M * K')) rfl
              (chamberBlockFluctuation L (M * K') k bE z) +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 + chamberSeamField
              (L ^ k * (L * (M * K'))) αχ →
      ∀ [LinearOrder
        (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))))]
        [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        (E : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ
            (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
        (ν' : ℝ) (m' : ℂ)
        (E' : Type*) [AddCommGroup E'] [Module ℂ E']
          (Φ : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
          (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E'),
      secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0)
        (fromCols 0
        (evalMatrix
        (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6]
        ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
        (chamberPairQuotient L k (L ^ k * M) q α B)))
        (fromCols 0
        (evalMatrix
        (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
        (chamberPairQuotient L k (L ^ k * M) q α (-B))))
        (∑ X ∈ connectedPolymers (L * K'),
          (ExteriorAlgebra.map
            (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
            (weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
            chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
            (torusBlockIndex L (M * K'))
            (expPhaseC q
            (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
            (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k) (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1))
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
            (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ) ζ.2 E
            (localInteraction
            (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) ν' m' 0) 1 X 1) +
            ExteriorAlgebra.map
              (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
              (weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K')))
              m₀ chamberGammaFive
              (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
              (torusBlockIndex L (M * K'))
              (expPhaseC q
              (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
              (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k)
              (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
              (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
              (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ) ζ.2 E
              (localInteraction
              (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 0)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 1) ν' m' 0) 2 X 1))) =
      secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0)
        (fromCols 0
        (evalMatrix
        (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6]
        ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q Bz) (chamberSitePhase L k q Bz))
        (chamberPairQuotient L k (L ^ k * M) q α Bz)))
        (fromCols 0
        (evalMatrix
        (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q Bz)
        (chamberSitePhase L k q Bz)) (chamberPairQuotient L k (L ^ k * M) q α (-Bz))))
          (∑ X ∈ connectedPolymers (L * K'), ExteriorAlgebra.map
            (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
            (localInteraction
              (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 0)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 1) ν' m'
              (fun X ↦ E X
              (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ +
              (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z) 1, ζ.2)) X)) -
        secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0)
          (fromCols 0
          (evalMatrix
          (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
          (chamberPairQuotient L k (L ^ k * M) q α B)))
          (fromCols 0
          (evalMatrix
          (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
          (chamberPairQuotient L k (L ^ k * M) q α (-B))))
          (∑ X ∈ connectedPolymers (L * K'), ExteriorAlgebra.map
            (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
            (localInteraction
              (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 0)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 1) ν' m'
              (fun X ↦ E X (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ.2)) X)) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_chamberWeakenedFamilies_one_eq_chamberStep hρ L hL hL38 hε hε' hα0 hα1 bE
  refine ⟨ē₀, hē₀, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ
    hμ0 hμ1 αχ B hB ζ hζ p₀ hp₀ z hz Bz hBz _ _ E ν' m' E' _ _ Φ ↦ ?_⟩
  have h₀ := H q hq hqē M k K' hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ
    (Fin 3 → ZMod (L * K')) cubeNeighbours B (Or.inr hB)
  have h₁ := H q hq hqē M k K' hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ
    (Fin 3 → ZMod (L * K')) cubeNeighbours Bz (Or.inl ⟨p₀, hp₀, z, hz, hBz⟩)
  have hBg : ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ + ζ.2 = B := by
    rw [hζ, hB]
    exact connectionScale_add_chamberSeamField_add_connectionScale L k (M * K') _ _ A' C' αχ
  have h2 : 2 ≤ L ^ k * M := le_trans (by omega) (Nat.le_mul_of_pos_left M
    (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) k))
  have hK : 2 ≤ L * K' := le_trans (by omega) (Nat.le_mul_of_pos_left K'
    (Nat.pos_of_ne_zero (NeZero.ne L)))
  have hZ : ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ + ζ.2 +
      (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
        (fun i ↦ (1 : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕
        (Fin 3 → ZMod (L * K')) → ℂ) (Sum.inl i)) = Bz := by
    have e1 : (fun i ↦ (1 : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕
        (Fin 3 → ZMod (L * K')) → ℂ) (Sum.inl i)) = 1 := rfl
    rw [e1, hBg, hBz, hB, chamberPhotonField_chamberBlockFluctuation_eq_weakenedBasisFluctuation L
      (M * K') k bE hL M K' (by ring) h2 hK z]
    abel
  subst hBg
  subst hZ
  simp only [weakenedFirstFamily, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  refine secondEvaluation_sum_map_inr_shift_localInteraction _ _ _ _ _ _ Φ ?_ ?_ _ _ _
  · exact (fromCols_one_mul_shiftRows_fromBlocks (fun j ↦ by simp [activityLegSet]) _ _).trans
      (congrArg (fromCols 1) (evalMatrix_add_sub_eq h₀.1 h₁.1))
  · exact (fromCols_one_mul_shiftRows_fromBlocks (fun j ↦ by simp [activityLegSet]) _ _).trans
      (congrArg (fromCols 1) (evalMatrix_add_sub_eq h₀.2.1 h₁.2.1))

open Classical in
/-- **`G₂ + G₃` at the chain's activities: the interaction of the step at the box point minus at
the background** (route step B2, QED3.tex 31a47c5 l.12776–12784 with eq:rg-step-interaction-action
l.10636–10639): in the frame of
`exists_chargeCeiling_secondEvaluation_sum_weakenedFirstFamily_sharp_chamberStep`, for the chain's
activities — the remainder `𝓔^r` of the extraction of the extension of `𝓔` read on the
generators of the first localization at `(ζ.1 - A_χ, ζ.2)`, the mass terms `I[m', 0]`, the site
weight `η_k³/48` — and every mass `m'` and insertion `Φ`:
`ev_f ∑_{X ∈ 𝒫_k} (G₂ + G₃)(1, X) = Φ(I_k^x[m', 𝓔^r](𝒜 + Sq_k z, 𝒞)) - Φ(I_k^x[m', 𝓔^r](𝒜, 𝒞))`
(`chamberStepInteraction`, at the remainder of lane C9-B's A1 on the activity legs;
`Z(1) = Sq_k z`, `chamberPhotonField_chamberBlockFluctuation_eq_weakenedBasisFluctuation`). A
THEOREM; the value of the evaluation on the unit labels does not enter. -/
theorem exists_chargeCeiling_secondEvaluation_sum_weakenedFirstFamily_sharp_eq_chamberStep {ρ : ℝ}
    (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ → 0 ≤ μ → μ ≤ 1 →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 + chamberSeamField
              (L ^ k * (L * (M * K'))) αχ →
      ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ = connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
          (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C') →
      ∀ p₀ : ℝ, p₀ ≤ q ^ (-ε / 4) →
      ∀ z ∈ Set.univ.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
          NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀,
      ∀ Bz : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
        Bz = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
              (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
            chamberPhotonField L k (L * (M * K')) rfl
              (chamberBlockFluctuation L (M * K') k bE z) +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 + chamberSeamField
              (L ^ k * (L * (M * K'))) αχ →
      ∀ [LinearOrder
        (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))))]
        [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
        (dom : Set
          ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)))
        (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom → ExteriorAlgebra ℂ
          (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (m' : ℂ)
        (E' : Type*) [AddCommGroup E'] [Module ℂ E']
          (Φ : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
          (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E'),
      secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0)
        (fromCols 0
        (evalMatrix
        (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma ![6, 6 * √2, 6 * √2, 6]
        ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
        (chamberPairQuotient L k (L ^ k * M) q α B)))
        (fromCols 0
        (evalMatrix
        (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
        (chamberPairQuotient L k (L ^ k * M) q α (-B))))
        (∑ X ∈ connectedPolymers (L * K'),
          (ExteriorAlgebra.map
            (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
            (weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
            chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
            (torusBlockIndex L (M * K'))
            (expPhaseC q
            (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
            (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k) (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1))
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
            (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ) ζ.2
            (fun X
            (ζ' : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦ remainderFamily
            (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L)
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K')) 0
            (fun X ζ ↦ ExteriorAlgebra.map
            (Function.ExtendByZero.linearMap ℂ ℂ
            (lexMap
            (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg
            (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
            (extendFamily _ 𝓔 X ζ)) X (ζ'.1 - chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ'.2))
            (localInteraction
            (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
            (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m' 0) 1 X 1) +
            ExteriorAlgebra.map
              (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _)
              (weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K')))
              m₀ chamberGammaFive
              (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
              (torusBlockIndex L (M * K'))
              (expPhaseC q
              (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
              (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k)
              (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
              (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
              (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ) ζ.2
              (fun X
              (ζ' : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦ remainderFamily
              (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 0)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L)
              (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K')) 0
              (fun X ζ ↦ ExteriorAlgebra.map
              (Function.ExtendByZero.linearMap ℂ ℂ
              (lexMap
              (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔 X ζ)) X
              (ζ'.1 - chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ'.2))
              (localInteraction
              (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 0)
              (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) 1) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m' 0) 2 X 1))) =
      ExteriorAlgebra.map Φ
        (chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
        (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ
        m' (connectedPolymers (L * K'))
        (remainderFamily
        (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
        (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
        (toLex (Sum.inl a, 0) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2))
        (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
        (toLex (Sum.inl a, 1) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2)) (smallPolymers (L * K') L) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (polymerLiftSign (L ^ k * M) (L * K')) 0 (extendFamily _ 𝓔))
        (ζ.1 + chamberPhotonField L k (L * (M * K')) rfl
        (chamberBlockFluctuation L (M * K') k bE z)) ζ.2) -
        ExteriorAlgebra.map Φ
          (chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
          (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α
          αχ m' (connectedPolymers (L * K'))
          (remainderFamily
          (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
          (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl a, 0) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2))
          (fun a : ChamberSite (L ^ k * (L * (M * K'))) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl a, 1) : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          ×ₗ Fin 2)) (smallPolymers (L * K') L) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ k * M) (L * K')) 0 (extendFamily _ 𝓔)) ζ.1 ζ.2) := by
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_secondEvaluation_sum_weakenedFirstFamily_sharp_chamberStep hρ L hL hL38 hε
      hε' hα0 hα1 bE
  refine ⟨ē₀, hē₀, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ
    hμ0 hμ1 αχ B hB ζ hζ p₀ hp₀ z hz Bz hBz _ _ _ dom 𝓔 m' E' _ _ Φ ↦ ?_⟩
  have hBg : ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ + ζ.2 = B := by
    rw [hζ, hB]
    exact connectionScale_add_chamberSeamField_add_connectionScale L k (M * K') _ _ A' C' αχ
  have h2 : 2 ≤ L ^ k * M := le_trans (by omega) (Nat.le_mul_of_pos_left M
    (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) k))
  have hK : 2 ≤ L * K' := le_trans (by omega) (Nat.le_mul_of_pos_left K'
    (Nat.pos_of_ne_zero (NeZero.ne L)))
  have hZ1 : (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z) 1 =
      chamberPhotonField L k (L * (M * K')) rfl (chamberBlockFluctuation L (M * K') k bE z) :=
    (chamberPhotonField_chamberBlockFluctuation_eq_weakenedBasisFluctuation L (M * K') k bE hL M K'
      (by ring) h2 hK z).symm
  have hBz' : Bz = ζ.1 + chamberPhotonField L k (L * (M * K')) rfl
    (chamberBlockFluctuation L (M * K') k bE z) + ζ.2 + chamberSeamField (L ^ k * (L * (M * K')))
    αχ := by
    have hBzB : Bz = B + chamberPhotonField L k (L * (M * K')) rfl
      (chamberBlockFluctuation L (M * K') k bE z) := by
      rw [hBz, hB]
      abel
    rw [hBzB, ← hBg]
    abel
  have hB' : B = ζ.1 + ζ.2 + chamberSeamField (L ^ k * (L * (M * K'))) αχ := by
    rw [← hBg]
    abel
  have hp : ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ +
    (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z) 1 =
      ζ.1 + chamberPhotonField L k (L * (M * K')) rfl (chamberBlockFluctuation L (M * K') k bE z) +
        chamberSeamField (L ^ k * (L * (M * K'))) αχ := by
    rw [hZ1]
    abel
  exact eq_sub_of_localInteraction_congr _ _ _
    (fun X
    (ζ' : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
    (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦ remainderFamily
    (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))
    0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
    (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
    (polymerLiftSign (L ^ k * M) (L * K')) 0
    (fun X ζ ↦ ExteriorAlgebra.map
    (Function.ExtendByZero.linearMap ℂ ℂ
    (lexMap
    (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg
    (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
    (extendFamily _ 𝓔 X ζ)) X (ζ'.1 - chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ'.2))
    (H q hq hqē M k K' hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ hμ0 hμ1 αχ B hB ζ hζ p₀ hp₀
      z
      hz Bz hBz
        (fun X
        (ζ' : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦ remainderFamily
        (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (polymerLiftSign (L ^ k * M) (L * K')) 0
        (fun X ζ ↦ ExteriorAlgebra.map
        (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap
        (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg
        (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
        (extendFamily _ 𝓔 X ζ)) X (ζ'.1 - chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ'.2))
        (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m' E' Φ) hp
    (secondEvaluation_sum_map_inr_localInteraction_chamber L k M K' ρ μ q α αχ m' 𝓔
      (ζ.1 + chamberPhotonField L k (L * (M * K')) rfl (chamberBlockFluctuation L (M * K') k bE z))
        ζ.2 Bz hBz' Φ Φ)
    (secondEvaluation_sum_map_inr_localInteraction_chamber L k M K' ρ μ q α αχ m' 𝓔 ζ.1 ζ.2 B hB' Φ
      Φ)

end Step

end AbelianGauge
