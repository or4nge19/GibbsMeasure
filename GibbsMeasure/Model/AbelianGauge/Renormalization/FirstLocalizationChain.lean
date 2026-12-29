/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalizationVertices
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalizationActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationEquation
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepPhotonDomain

/-!
# The component restriction of the first localization at the chain, and route step B2

NLM1 prop:rgnl-finite-locality (QED3.tex 31a47c5 l.11593, proof l.11602–11692): "The disconnected
terms in both localizations vanish". This file proves its first-localization half `h𝒴` at the
chain for all three first families `G₁, G₂, G₃` (`G₁, G₃`:
`interpolate_weakenedFirstFamily_chamber_eq_zero_of_ne_one`, FirstLocalizationFamilies), and with
it route step B2 (QED3.tex 31a47c5 l.12744–12810) as a theorem.

* `remainderFamily_add_sub_eq_of_agreeOnMeets_of_mem_chamberActivitySpace`: the remainder of the
  incoming activity at the shifted pairs `(𝒜 + s + Z - s, 𝒞)` depends on `Z` only on the links
  meeting the polymer, when both unshifted pairs `(𝒜 + Z, 𝒞)` lie in the domain;
* `interpolate_weakenedFirstFamily_chamber_one_eq_zero`: `h𝒴` for `G₂` at the chain, given that
  the incoming activity takes equal values at the two shifted connections of photon parameter
  vectors of the unit polydisc that agree on the links meeting the polymer, through the
  vertex-restricted supplier (FirstLocalizationVertices) at the unit polydisc;
* `interpolate_weakenedFirstFamily_chamber_eq_zero_of_forall`: `h𝒴` for all three families;
* `exists_chargeCeiling_chamberStep_eq_secondEvaluation_sum_chamberFiniteActivity`: route step B2
  as a theorem, the equation of record with `h𝒴` discharged.

## References

* NLM1 (*The nonlinear renormalization step*), §5.2, prop:rgnl-finite-locality, and the proof of
  thm:rgnl-current-step.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Localization

section ShiftedActivity

variable {n N M K : ℕ} [NeZero n] [NeZero N] {B₁ : Type*} [Fintype B₁]
  [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
  [LinearOrder (FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁)]

/-- **The remainder of the incoming activity at the shifted connections reads the photon field
only on the links meeting the polymer** (QED3.tex 31a47c5 l.11678–11680, the value of `G₂` at the
connection `(𝒜 + s) + Z` read back through the seam `s`): for `𝓔 ∈ K_k^{x,ℂ}`, if `(𝒜 + Z, 𝒞)` and
`(𝒜 + Z', 𝒞)` lie in `R̃_k × 𝔛_k` and `Z = Z'` on the links meeting the cubes of `X`, then
`𝓔^r(X; (𝒜 + s + Z - s, 𝒞)) = 𝓔^r(X; (𝒜 + s + Z' - s, 𝒞))`. -/
theorem remainderFamily_add_sub_eq_of_agreeOnMeets_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) (𝒮 : Finset (Finset (Fin 3 → ZMod K)))
    (ν : ℝ) (σs : Finset (Fin 3 → ZMod K) → ChamberSite (n * N) → ℂ)
    (X : Finset (Fin 3 → ZMod K)) {𝒜 𝒞 s Z Z' : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ}
    (hp : (𝒜 + Z, 𝒞) ∈ connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)))
    (hp' : (𝒜 + Z', 𝒞) ∈ connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)))
    (hZ : ∀ l : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3),
      l.Meets (Pi.single · 1) (cubeIndex (n * M) K ⁻¹' X) → Z l = Z' l) :
    remainderFamily (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) 𝒮 ν σs 0
        (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ)) X
        (𝒜 + s + Z - s, 𝒞) =
      remainderFamily (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) 𝒮 ν σs 0
        (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ)) X
        (𝒜 + s + Z' - s, 𝒞) := by
  have e : ∀ W : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ, 𝒜 + s + W - s = 𝒜 + W :=
    fun W ↦ by rw [add_sub_right_comm, add_sub_cancel_right]
  rw [e Z, e Z']
  exact remainderFamily_eq_of_agreeOnMeets_of_mem_chamberActivitySpace h𝓔 𝒮 ν σs X hp hp'
    fun l hl ↦ ⟨congrArg (𝒜 l + ·) (hZ l hl), rfl⟩

end ShiftedActivity

/-- **The component restriction `h𝒴` of the first localization at the chain, for `G₂`** (NLM1
prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11593 with the proof l.11602–11692, checked at the
indicator families of eq:rgnl-finite-difference, l.11435–11441; at a level `k ≥ 1`, `L > 1` odd,
`L ∣ M`, `M/L` odd, `4 L < M`): let the incoming activity `E` have legs admissible for `X`, and
take equal values at the two shifted connections `A + Z(σ; z)`, `A + Z(σ'; z)` whenever the photon
parameter vectors `σ, σ'` lie in the closed unit polydisc and `Z(σ; z) = Z(σ'; z)` on the links
meeting the cubes of `X`. Then for every connected `X` and every `P` outside `P₀(X)` with
`Y'(X, P)` not connected, the interpolated term of `G₂` vanishes. Proof: the vertex-restricted
supplier (`Polymer.interpolate_weakeningCells_eq_zero_of_not_connected_adj_of_mem`) on the unit
polydisc, which contains the vertices (`norm_vertex_add_sum_single_le_one`, `P ∩ P₀(X) = ∅`),
with `weakenedFirstFamily_one_congr_of_weakeningCells` and the photon field in the parameters
(`weakenedBasisFluctuation_apply_congr_of_weakeningCells`) on the bonds meeting `X` and on those
meeting `X ∪ {c | π_k-parameter c ∈ Y}`. -/
theorem interpolate_weakenedFirstFamily_chamber_one_eq_zero {L : ℕ} [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) {k : ℕ} (hk : 1 ≤ k) {M K' : ℕ} [NeZero M] [NeZero K'] (hLM : L ∣ M)
    (hML : 4 * L < M) (hodd : Odd (M / L))
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (ρ m₀ q α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ExteriorAlgebra ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    {X : Finset (Fin 3 → ZMod (L * K'))}
    (hEs : ∀ ζ, E X ζ ∈ supportAlg ℂ (Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X
        ξ}))
    (hE : ∀ σ σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ, (∀ i, ‖σ i‖ ≤ 1) →
      (∀ i, ‖σ' i‖ ≤ 1) → (∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
        l.Meets (Pi.single · 1) (cubeIndex (L ^ k * M) (L * K') ⁻¹' X) →
        weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z σ l =
          weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z σ' l) →
      E X (A + weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z σ, Cc) =
        E X (A + weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z σ', Cc))
    (hX : X ∈ connectedPolymers (L * K'))
    {P : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))}
    (hP : P ⊆ univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
    (hXP : X ∪ P.biUnion (Polymer.weakeningCells L) ∉ connectedPolymers (L * K')) :
    interpolate ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) P
      (weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
        chamberGammaFive
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (M * K'))
        (expPhaseC q
          (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k)
        (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
        (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z) A Cc E y 1 X) = 0 := by
  have hn : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hR : 2 * (L * L ^ k) ≤ L ^ k * M := by
    rw [show 2 * (L * L ^ k) = L ^ k * (2 * L) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hk' : L * L ^ k ∣ L ^ k * M := by
    rw [mul_comm L (L ^ k)]
    exact Nat.mul_dvd_mul_left _ hLM
  have hodd' : Odd (L ^ k * M / (L * L ^ k)) := by
    rwa [mul_comm L (L ^ k), Nat.mul_div_mul_left _ _ (pow_pos (NeZero.pos L) k)]
  have hS : ∀ T ⊆ P, vertex ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) +
      ∑ j ∈ T, Pi.single j (1 : ℂ) ∈
        {t : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) → ℂ |
          ∀ q, ‖t q‖ ≤ 1} := fun T hT ↦
    norm_vertex_add_sum_single_le_one (Finset.disjoint_left.2 fun a ha haT ↦
      (Finset.mem_sdiff.1 (hP (hT haT))).2 ha)
  refine Polymer.interpolate_weakeningCells_eq_zero_of_not_connected_adj_of_mem
    (mem_connectedPolymers.1 hX) (fun h ↦ hXP (mem_connectedPolymers.2 h)) hS
    fun Y t ht t' ht' hc ha hat ↦ ?_
  have hσ : ∀ i, ‖t (.inl i)‖ ≤ 1 := fun i ↦ ht (.inl i)
  have hσ' : ∀ i, ‖t' (.inl i)‖ ≤ 1 := fun i ↦ ht' (.inl i)
  refine weakenedFirstFamily_one_congr_of_weakeningCells chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ m₀
    chamberGammaFive q (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k) hL hn hR hk' hk'
    hodd' hc ha hat _ _ (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
    (fun l hl ↦ ?_) A Cc E y (hE _ _ hσ hσ' fun l hl ↦
      weakenedBasisFluctuation_apply_congr_of_weakeningCells hL hL1 hk hLM bE z hc ha hat
        (D := X) (fun d hd ↦ Or.inl hd) l hl) (hEs _)
  refine weakenedBasisFluctuation_apply_congr_of_weakeningCells hL hL1 hk hLM bE z hc ha hat
    (fun d hd ↦ ?_) l hl
  rcases mem_union.1 hd with hd | hd
  · exact Or.inl hd
  · exact Or.inr ⟨Sum.inr d, (mem_filter.1 hd).2,
      show d ∈ ({d} : Finset (Fin 3 → ZMod (L * K'))) from mem_singleton_self d⟩

/-- **The component restriction `h𝒴` of the first localization at the chain, for the three first
families** (NLM1 prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11593 with the proof
l.11602–11692): under the hypotheses of `interpolate_weakenedFirstFamily_chamber_one_eq_zero` at
every polymer, and with the mass form `y` having legs admissible for every polymer, the
interpolated terms of `G₁`, `G₂`, `G₃` vanish for every connected `X` and every `P` outside
`P₀(X)` with `Y'(X, P)` not connected (`G₁`, `G₃`:
`interpolate_weakenedFirstFamily_chamber_eq_zero_of_ne_one`). -/
theorem interpolate_weakenedFirstFamily_chamber_eq_zero_of_forall {L : ℕ} [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) {k : ℕ} (hk : 1 ≤ k) {M K' : ℕ} [NeZero M] [NeZero K'] (hLM : L ∣ M)
    (hML : 4 * L < M) (hodd : Odd (M / L))
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (ρ m₀ q α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ExteriorAlgebra ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (hy : ∀ X, y X ∈ supportAlg ℂ (Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X
        ξ}))
    (hEs : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X
        ξ}))
    (hE : ∀ X : Finset (Fin 3 → ZMod (L * K')),
      ∀ σ σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ, (∀ i, ‖σ i‖ ≤ 1) →
      (∀ i, ‖σ' i‖ ≤ 1) → (∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
        l.Meets (Pi.single · 1) (cubeIndex (L ^ k * M) (L * K') ⁻¹' X) →
        weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z σ l =
          weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z σ' l) →
      E X (A + weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z σ, Cc) =
        E X (A + weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z σ', Cc)) :
    ∀ i, ∀ X ∈ connectedPolymers (L * K'),
      ∀ P ⊆ univ \ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _),
      X ∪ P.biUnion (Polymer.weakeningCells L) ∉ connectedPolymers (L * K') →
      interpolate ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) P
        (weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
          chamberGammaFive
          (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
          (torusBlockIndex L (M * K'))
          (expPhaseC q
            (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k)
          (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
          (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z) A Cc E y i X) = 0 := by
  intro i X hX P hP hXP
  by_cases hi : i = 1
  · subst hi
    exact interpolate_weakenedFirstFamily_chamber_one_eq_zero hL hL1 hk hLM hML hodd ρ m₀ q α bE z
      A Cc E y (hEs X) (hE X) hX hP hXP
  · exact interpolate_weakenedFirstFamily_chamber_eq_zero_of_ne_one hL hL1 hk hLM hML hodd ρ m₀ q
      α bE z A Cc E y (hy X) hX hXP hi

open Classical in
/-- **Route step B2 at the step, a THEOREM** (QED3.tex 31a47c5 l.12744–12810 with
l.10734–10740; the form of record, review RV106, coordinator ruling 17 item 4): the statement of
`exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_eq_chamberStep` without its premise
`h𝒴`, which is discharged here (the first-localization clause of prop:rgnl-finite-locality,
l.11593, proof l.11602–11692: `interpolate_weakenedFirstFamily_chamber_eq_zero_of_forall`, with the
locality of the incoming activity,
`remainderFamily_add_sub_eq_of_agreeOnMeets_of_mem_chamberActivitySpace`,
and the shifted pairs in the connection domain on the unit polydisc,
`exists_chargeCeiling_mem_connectionDomain_add_weakenedBasisFluctuation`). For `ρ > 0`, odd `L`
with `L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis there are a charge ceiling
`ē₀ > 0` (the minimum of the ceiling of the reduction and of the domain ceiling) and a cube
threshold `M₀` such that for every charge `0 < q ≤ ē₀`, level `k ≥ 1`, side `M ≥ 9` (`L ∣ M`, `M/L`
odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`, `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q`,
printed mass `μ = L^k m₀ ∈ [0, 1]`, character `α_χ`, the background `B = 𝒯 + A_χ`, the pair
`ζ = (𝒜, 𝒞)`, a box point `z` (radius `p₀ ≤ q^{-ε/4}`) with the connection
`B(z) = 𝒜 + Sq_k z + 𝒞 + A_χ`, every `𝓔 ∈ K_k^x` (any decay `κ`), mass `m'` and insertion `Φ`:
`Φ'(I_k^x[m', 𝓔^r](𝒜 + Sq_k z, 𝒞) + gaussianForm (D_k(B(z)) - D_k(B))) =
ev ∑_{Y ∈ 𝒫_k} F(Y) + Φ(I_k^x[m', 𝓔^r](𝒜, 𝒞))`, with `ev = secondEvaluation Φ Φ` at the readings
`fromCols 1 0` and `R = fromCols 0 (evalMatrix H_k(B) δ_k(B))`, `R̄` at `-B`
(`gaussianForm D = -⟨Ψ̄, D Ψ⟩`). GENERALISATION, not claims of the print: every mass `m'` (print:
`m' = m + m(𝓔)`), every `𝓔 ∈ K_k^{x,ℂ}` of any rate without the ball, every insertion `Φ`, every
real character, `μ = L^k m₀ ∈ [0, 1]`, one ceiling uniform in the level and in `M ≥ M₀`.

Label RV115-j (review RV115, coordinator ruling 36), verbatim: "REDUCTION on h𝒴; READING /
GENERALISATION. QED3.tex 31a47c5 l.12807–12809 with l.10733–10740: ev Σ_{Y ∈ 𝒫_k} F(Y) = V_k^x in
the form of record (ruling 17 item 4), at every box point z, k ≥ 1: Φ′(I_k^x[m′, 𝓔^r](𝒜 + 𝒵(z), 𝒞) −
⟨Ψ̄, (D_k(𝒯 + 𝒵(z) + A_χ) − D_k(𝒯 + A_χ))Ψ⟩) = ev Σ_{Y ∈ connectedPolymers (L K′)} F(Y) +
Φ(I_k^x[m′, 𝓔^r](𝒜, 𝒞)), ev = secondEvaluation Φ Φ at the background (label L5), Φ′ = Ψ^f and Φ =
Ψ^c at the insertion of the step. THEOREM: h𝒴 is discharged for G_1, G_2, G_3 through the
vertex-restricted component argument (READING of l.11440–11441 with l.11687–11692: locality checked
at indicator families; the links are the carrier's, label L7). The charge ceiling is the minimum of
the reduction's and of the domain ceiling at the unit polydisc, both fixed by (ρ, L, ε, α, b) before
M (GENERALISATION: the print fixes its ceiling after M). GENERALISATION, not claims of the print:
every mass m′ (print: m′ = m + m(𝓔)), every 𝓔 ∈ K_k^{x,ℂ} of any rate without the ball, every
insertion Φ, every real character, μ = L^k m₀ ∈ [0,1], one ceiling uniform in the level and in M ≥
M₀." -/
theorem exists_chargeCeiling_chamberStep_eq_secondEvaluation_sum_chamberFiniteActivity
    {ρ : ℝ}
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
        [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))] (κ : ℝ)
        (𝓔 : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K'))
          M ((L : ℝ) * M) α
          (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
          (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
          ExteriorAlgebra ℂ
            (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κ ((L : ℝ) * M) →
      ∀ (m' : ℂ)
        (E' : Type*) [AddCommGroup E'] [Module ℂ E']
          (Φ : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
          (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E'),
      ExteriorAlgebra.map (LinearMap.inl ℂ _ E' ∘ₗ pairMap ((ChamberDirac.terminalFineMaps
            (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
              (chamberSitePhase L k q B))
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q B)) (1 / (L : ℝ)))⁻¹ᵀ * 1) 1 + Φ)
        ((chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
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
          (polymerLiftSign (L ^ k * M) (L * K')) 0 (extendFamily _ 𝓔))
          (ζ.1 + chamberPhotonField L k (L * (M * K')) rfl
          (chamberBlockFluctuation L (M * K') k bE z)) ζ.2) +
        (gaussianForm
          (coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q Bz)
            (chamberSitePhase L k q Bz) -
          coarseOperatorC (ZMod.torusCast (L ^ k * (L * (M * K')))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
            (chamberSitePhase L k q B)))) =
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
        (∑ Y ∈ connectedPolymers (L * K'), chamberFiniteActivity chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (ZMod.torusCast (L ^ k * (L * (M * K'))))
          (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
          chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
          (torusBlockIndex L (M * K'))
          (expPhaseC q
            (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹
          (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k)
          (((L ^ k : ℕ) : ℝ) * m₀) ((1 / ((L ^ k : ℕ) : ℝ)) ^ α) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m'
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
            (Fin 3 → ZMod (L * (M * K'))) 1) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m' 0)
          (connectedPolymers (L * K')) (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z)
            (ζ.1 + chamberSeamField (L ^ k * (L * (M * K'))) αχ, ζ.2)
            Y) +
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
    exists_chargeCeiling_secondEvaluation_sum_chamberFiniteActivity_eq_chamberStep hρ L hL hL38 hε
      hε' hα0 hα1 bE
  obtain ⟨ē₁, hē₁, H₁⟩ :=
    exists_chargeCeiling_mem_connectionDomain_add_weakenedBasisFluctuation hL
      (three_le_of_odd_of_le_rpow hL hL38) hε hε' hα0 hα1 bE
  have hL1 : 1 < L := by
    have := three_le_of_odd_of_le_rpow hL hL38
    omega
  refine ⟨min ē₀ ē₁, lt_min hē₀ hē₁, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4L hM₀ A' hA'
    C' hC' μ m₀ hμ hμ0 hμ1 αχ B hB ζ hζ p₀ hp₀ z hz Bz hBz _ _ _ κ 𝓔 h𝓔K m' E' _ _ Φ ↦
    H q hq (hqē.trans (min_le_left _ _)) M k K' hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ
      hμ0 hμ1 αχ B hB ζ hζ p₀ hp₀ z hz Bz hBz κ 𝓔 h𝓔K m' E' Φ ?_⟩
  have hdom := H₁ q hq (hqē.trans (min_le_right _ _)) M k K' hM hK' A' hA' C' hC' ζ hζ p₀ hp₀ z hz
  refine interpolate_weakenedFirstFamily_chamber_eq_zero_of_forall hL hL1 hk hLM h4L hodd ρ m₀ q α
    bE z _ _ _ _ (fun X ↦ ?_) (fun X ζ' ↦ ?_) fun X σ σ' hσ hσ' hZ ↦ ?_
  · exact supportAlg_mono Set.subset_union_right
      (localInteraction_zero_mem_supportAlg_isActivityLeg _ _ X)
  · exact supportAlg_mono Set.subset_union_right
      (remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace h𝓔K _ _ _ X _)
  · exact remainderFamily_add_sub_eq_of_agreeOnMeets_of_mem_chamberActivitySpace h𝓔K _ _ _ X
      (hdom σ hσ) (hdom σ' hσ') hZ

end AbelianGauge
