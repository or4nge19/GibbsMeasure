/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMap
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMembership

/-!
# The extraction at the evaluated interaction of the step

Route step A1 of the proof of prop:rg-step-density-identity (QED3.tex 31a47c5 l.10766–10770:
"Extraction gives `I_k^x[m, 𝓔](A, C; Ψ) = -ε_v(𝓔) n_k + I_k^x[m', 𝓔^r](A, C; Ψ)`. This is the
image of eq:rg-exact-extraction-identity under the field evaluation homomorphism"), with
`m' = m + m(𝓔)` and `𝓔^r = R𝓔` (l.10711–10713). The print states and proves the identity (the
evaluation of eq:rg-exact-extraction-identity); here it is the carrier's exact extraction identity
`sum_eq_sub_add_sum_remainder` at lane C9's scalar counterterms (`chamberVacuumExtraction`,
`chamberMassExtraction`, read through the activity legs of the first localization by
`massCounterterm_map_eq_of_single`), carried by the evaluation of `chamberStepInteraction`.

* `card_chamberSite`, `chamberSiteMeasure_mul_card_chamberSite`: the torus `(ℤ/T)³` has `48 T³`
  chamber sites, and the site measure `η_k³/48` of `T = L^k N` gives the volume `N³ = n_k`.
* `mem_even_remainderFamily`: the normalized remainder of an even family is even (the remainder
  `R𝓔` is an admissible activity of `chamberStepInteraction`).
* `chamberStepInteraction_extendFamily_eq_smul_one_add_remainder`: route step A1 at the data of
  the step.
* `chamberStepExtraction_hypotheses_of_odd`: its hypotheses hold at data of the printed regime.

## References

* QED3.tex 31a47c5: prop:rg-step-density-identity l.10707–10763, proof l.10765–10770;
  eq:rg-exact-extraction-identity; eq:rg-step-interaction-action l.10636–10646.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer

section Volume

/-- **The chamber sites of a torus**: `(ℤ/T)³` carries `48 T³` chamber sites, the `48` signed
permutations of `Fin 3` at each photon site (QED3.tex 31a47c5 l.10248–10251). -/
theorem card_chamberSite (T : ℕ) [NeZero T] : Fintype.card (ChamberSite T) = T ^ 3 * 48 := by
  have h48 : Fintype.card (SignedPerm (Fin 3)) = 48 := by
    rw [← Nat.card_eq_fintype_card, SignedPerm.card, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, prod_const, card_univ,
    Fintype.card_fin, h48]

/-- **The volume of the level-`k` torus in the chamber site measure** (QED3.tex 31a47c5 l.8154,
l.10645–10646): the site measure `η_k³/48`, `η_k = L^{-k}`, of the `48 (L^k N)³` chamber sites of
`(ℤ/L^k N)³` sums to `N³ = n_k`. -/
theorem chamberSiteMeasure_mul_card_chamberSite (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] :
    ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 * (Fintype.card (ChamberSite (L ^ k * N)) : ℝ) =
      (N : ℝ) ^ 3 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have ha : ((L : ℝ) ^ k) ^ 3 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hL)
  rw [card_chamberSite]
  push_cast
  calc ((L : ℝ) ^ k)⁻¹ ^ 3 / 48 * (((L : ℝ) ^ k * N) ^ 3 * 48) =
        (((L : ℝ) ^ k) ^ 3)⁻¹ * ((L : ℝ) ^ k) ^ 3 * (N : ℝ) ^ 3 := by ring
    _ = (N : ℝ) ^ 3 := by rw [inv_mul_cancel₀ ha, one_mul]

end Volume

section Remainder

/-- **The normalized remainder of an even family is even** (QED3.tex 31a47c5
eq:rg-normalized-remainder): `R F(X) = F(X) - a₀(X) Vol(X) - ∫_X ψ̄ᵀ a₂(X) ψ` subtracts a scalar
and a sum of products of two generators, so `R𝓔` is an activity of the evaluated interaction
whenever `𝓔` is. -/
theorem mem_even_remainderFamily {G C V s D : Type*} [Fintype G] [LinearOrder G] [DecidableEq C]
    [Fintype V] [Fintype s] (cube : V → C) (ψ ψb : V × s → G) (𝒮 : Finset (Finset C)) (ν : ℝ)
    (σ : Finset C → V → ℂ) (ζ₀ : D) {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ))) (X : Finset C)
    (ζ : D) :
    remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E X ζ ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ)) := by
  have hD : ∀ A : Matrix s s ℂ, diagBilin cube ψ ψb ν A X ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (G → ℂ)) := fun A ↦
    Subalgebra.sum_mem _ fun _ _ ↦ Subalgebra.sum_mem _ fun _ _ ↦ Subalgebra.sum_mem _ fun _ _ ↦
      Subalgebra.smul_mem _ (mem_even_of_mem_exteriorPower_two (ι_mul_ι_mem_exteriorPower _ _)) _
  unfold remainderFamily remainder
  split_ifs
  · exact sub_mem (sub_mem (hE X ζ) (Subalgebra.smul_mem _ (one_mem _) _)) (hD _)
  · exact hE X ζ

end Remainder

section Step

variable (L : ℕ) [NeZero L] (k M K' : ℕ) [NeZero M] [NeZero K']

/-- **Route step A1 at the data of the step: the extraction at the evaluated interaction**
(QED3.tex 31a47c5 l.10766–10770: "Extraction gives `I_k^x[m, 𝓔](A, C; Ψ) = -ε_v(𝓔) n_k +
I_k^x[m', 𝓔^r](A, C; Ψ)`. This is the image of eq:rg-exact-extraction-identity under the field
evaluation homomorphism"; `m' = m + m(𝓔)`, `𝓔^r = R𝓔`, l.10711–10713): for `𝓔 ∈ K_k^{x,ℂ}`
(`chamberActivitySpace` at any `e > 0`), odd cube side `L^k M` and `2 (L + 2) ≤ L K'`, the evaluated
interaction of the level-`k` density (`chamberStepInteraction` on the torus `(ℤ/L^k (L M K'))³`,
the polymers `𝒫_k = connectedPolymers (L K')`, the zero extension `G = extendFamily _ 𝓔`, any
connection pair) at the mass `m` is the vacuum term `-ε_v(𝓔) n_k`, `n_k = (L M K')³`, plus the
evaluated interaction at the mass `m + m(𝓔)` and the normalized remainder `R G` of the small
polymers `d_M(X) ≤ L` (antiperiodic extraction signs `polymerLiftSign`, site measure `η_k³/48`,
the extracted coefficients read at the zero connection). `ε_v(𝓔) = chamberVacuumExtraction`,
`m(𝓔) = chamberMassExtraction` (lane C9, RN1 eq:rg-counterterm-maps). Witness of the hypotheses:
`chamberStepExtraction_hypotheses_of_odd`. -/
theorem chamberStepInteraction_extendFamily_eq_smul_one_add_remainder (ρ μ : ℝ)
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    {e ε θ κ R₀ : ℝ} (he : 0 < e) (hnM : Odd (L ^ k * M)) (hK : 2 * (L + 2) ≤ L * K')
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀)
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ)
    (𝒜 C : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) :
    chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
        (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ m (connectedPolymers (L * K'))
        (extendFamily _ 𝓔) 𝒜 C =
      (-(chamberVacuumExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔 *
          ((L * (M * K') : ℕ) : ℂ) ^ 3)) • 1 +
        chamberStepInteraction ρ μ L k (L * (M * K')) (L ^ k * M) rfl
          (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ
          (m + chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔)
          (connectedPolymers (L * K'))
          (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
              cubeIndex (L ^ k * M) (L * K') x.1)
            (fun a ↦ (toLex (Sum.inl a, 0) :
              ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
            (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers (L * K') L)
            (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K')) 0
            (extendFamily _ 𝓔)) 𝒜 C := by
  have hg : Function.Injective (lexMap (Sum.inr :
      ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
        FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))))) :=
    lexMap_injective Sum.inr_injective
  have hm : ∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
      (fun a ↦ (toLex (Sum.inl a, 0) :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers (L * K') L) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
      (polymerLiftSign (L ^ k * M) (L * K')) (fun X ↦ extendFamily _ 𝓔 X 0) c =
      chamberMassExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔 • 1 := fun c ↦
    (massCounterterm_map_eq_of_single hg (fun i ↦ extendByZero_single hg i 1)
      (cube := fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
      (ψ := fun a ↦ (toLex (Sum.inl a, 0) :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (ψb := fun a ↦ toLex (Sum.inl a, 1)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun a b h ↦ by simpa using congrArg (fun j ↦ (ofLex j).2) h) (smallPolymers (L * K') L)
      (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ k * M) (L * K'))
      (fun X ↦ extendFamily _ 𝓔 X 0) c).symm.trans
      (massCounterterm_eq_chamberMassExtraction_smul_one he hnM hK
        (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) h𝓔 c)
  have hv : ∀ c, vacuumCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1) (smallPolymers (L * K') L)
      (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (fun X ↦ extendFamily _ 𝓔 X 0) c =
      chamberVacuumExtraction L k M K' (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) 𝓔 := fun c ↦
    vacuumCounterterm_eq_chamberVacuumExtraction he hnM (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) h𝓔 c
  have h𝒮 : smallPolymers (L * K') L ⊆ connectedPolymers (L * K') := by
    rw [← filter_connectedPolymers_size_le]
    exact filter_subset _ _
  have hn : (((((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 *
      (Fintype.card (ChamberSite (L ^ k * (L * (M * K')))) : ℝ) : ℝ)) : ℂ) =
      ((L * (M * K') : ℕ) : ℂ) ^ 3 := by
    rw [chamberSiteMeasure_mul_card_chamberSite L k (L * (M * K'))]
    norm_cast
  have hsum := sum_eq_sub_add_sum_remainder
    (cube := fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (ψ := fun a ↦ (toLex (Sum.inl a, 0) :
      ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
    (ψb := fun a ↦ toLex (Sum.inl a, 1)) h𝒮 (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
    (polymerLiftSign (L ^ k * M) (L * K')) (fun X ↦ extendFamily _ 𝓔 X 0)
    (fun X ↦ extendFamily _ 𝓔 X (𝒜, C)) hv hm
  rw [hn] at hsum
  simp only [chamberStepInteraction, stepInteraction]
  try beta_reduce at hsum
  rw [hsum]
  simp only [remainderFamily, map_add, map_sub, map_neg, map_smul, map_one, add_smul, neg_add]
  abel

/-- **Witness of the hypotheses of route step A1** (data of the printed regime: odd `L` and `M`,
`K' ≥ 13`, any charge, the vacuum family): `L^k M` is odd, `2 (L + 2) ≤ L K'`, and the constant
family `1` lies in `K_k^{x,ℂ}` (`one_mem_chamberActivitySpace_of_mul_eq`). -/
theorem chamberStepExtraction_hypotheses_of_odd
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hM : Odd M) (hK' : 13 ≤ K') {e ε θ κ R₀ : ℝ} :
    Odd (L ^ k * M) ∧ 2 * (L + 2) ≤ L * K' ∧
      (fun _ _ ↦ 1) ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀ := by
  have hL1 : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  refine ⟨hL.pow.mul hM, ?_, one_mem_chamberActivitySpace_of_mul_eq (by ring) hL.pow hM⟩
  calc 2 * (L + 2) ≤ L * 13 := by omega
    _ ≤ L * K' := Nat.mul_le_mul_left L hK'

end Step

end AbelianGauge
