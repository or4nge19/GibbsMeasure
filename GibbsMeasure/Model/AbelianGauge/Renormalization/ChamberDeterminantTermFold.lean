/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTermLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMembership

/-!
# The reblocked determinant term in the activity space `K_{k+1}^x`

[NL1, §RGNL step] (QED3.tex 31a47c5 l.12666–12690): "The reblocked determinant term belongs to
`K_{k+1}^x`", with eq:rgnl-reblocked-determinant `‖𝓛δE_k^det‖_{k+1}^x ≤ 8 c_rb L³ C_d M³ e_k^{1/4}`.
This file folds the clauses proved at the step data (R/ChamberDeterminantTerm,
R/ChamberDeterminantTermMembership, R/ChamberDeterminantTermLattice) into the membership, through
the generic assembly `restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn` of
R/ChamberScaledCorrectionMembership.

* `fermionThreshold_le_of_le`: FBM1's fermion threshold `M_F(a', C_V, κ')` is monotone in `a'` and
  in `κ'`.
* **`exists_chargeCeiling_reblockFamily_determinantShift_constants`**: ONE tuple of constants
  `(γd, a')`, and for every rate `κ` one charge ceiling, for the norm bound
  eq:rgnl-reblocked-determinant
  (`exists_chargeCeiling_activityNorm_reblockFamily_determinantShift_le`) and the holomorphy clause
  (`exists_chargeCeiling_isAnalyticOn_reblockFamily_determinantShift`): `a'` is the larger of the
  two constants, the ceiling the smaller of the two ceilings.
* **`exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_mem_chamberActivitySpace`**:
  `𝓛δE_k^det`, restricted to `R̃_{k+1} × 𝔛_{k+1}`, is in `K_{k+1}^{x,ℂ}` (`chamberActivitySpace` at
  charge `L^{1/2} e_k`, cubes of side `L^{k+1} M`, radius `L M`), with the norm bound, and is real
  (`IsRealFamily` of its extension, hence in `K_{k+1}^x` by `mk_mem_chamberRealActivitySpace`), at
  every level `k` and every real character, for the source's polymer family (the wall-connected
  polymers) and every generator map.
* `restrictFamily_apply_zero_mem_chamberSingleActivitySpace`, `isRealFamily_apply_zero`: the
  restriction to `𝒞 = 0` of a family with the requirements of `K_k^{x,ℂ}` (read on all pairs)
  has those of `K_k^ℂ` and keeps reality (generic, any level).
* **`exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_zero_mem`**: the
  one-connection form (l.12691–12692, "Restriction to `𝒞 = 0` gives the same result for
  `𝓛E_k^det`"): `𝒜 ↦ 𝓛δE_k^det(Y; 𝒜, 0)` restricted to `R̃_{k+1}` is in `K_{k+1}^ℂ`
  (`chamberSingleActivitySpace`) with the same bound, and real.

The norm conjunct is that of `exists_chargeCeiling_activityNorm_reblockFamily_determinantShift_le`,
a REDUCTION on the carrier's cornered convention (Divergences DEF-W111-CHAR (a), QED3-CHAR-EVENNESS,
DEF-W111-SCALE): finite norm is all the membership uses. No clause takes a premise that is
another theorem's conclusion: the lattice clause is
`isLatticeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm_of_right_eq_one`.

* Witnesses: `exists_rate_le_mul_sub_decay` (a rate with `κ₀ ≤ κ ≤ L(κ - κ₀ - 1)`),
  `exists_finset_iff_connected` (the wall-connected polymers), with
  `exists_chamberDeterminantStep_data` (block scale, charge, torus),
  `exists_antiperiodic_character_comp_right` (the antiperiodic character).

## References

* [NL1] QED3.tex 31a47c5, §RGNL "The step identity and bounds" (l.12637–12693).
* [RN1] the activity space `K_k^{x,ℂ}`, QED3.tex 31a47c5 l.8611–8671.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell CubicalCochain EuclideanSpace LatticeGauge
open LatticeGauge.Abelian ZMod SimpleGraph AffineSignedPerm ExteriorAlgebra
open scoped Kronecker

namespace AbelianGauge


section Constants

/-- **FBM1's fermion threshold is monotone** in the polymer-propagator constant and in the rate:
`M_F(a, C_V, κ₁) ≤ M_F(b, C_V, κ₂)` for `0 ≤ a ≤ b`, `κ₁ ≤ κ₂`, `C_V ≥ 0`. -/
theorem fermionThreshold_le_of_le {L CV a b κ₁ κ₂ : ℝ} (hCV : 0 ≤ CV) (ha : 0 ≤ a) (hab : a ≤ b)
    (hκ : κ₁ ≤ κ₂) : fermionThreshold L CV a κ₁ ≤ fermionThreshold L CV b κ₂ := by
  refine (fermionThreshold_mono hCV ha hab).trans ?_
  unfold fermionThreshold
  refine max_le_max le_rfl (max_le_max le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
    (mul_nonneg (mul_nonneg (by positivity) hCV) (ha.trans hab))

/-- **One tuple of constants for the norm and the holomorphy of `𝓛δE_k^det`** (QED3.tex 31a47c5
l.12666–12690 at the step data, every level `k`): there are a rate `γd > 0` and a constant
`a' ≥ 0` of FBM1's eq:zero-row-bounds (`IsZeroRowConstant`) such that for every rate `κ` with
`κ₀ ≤ κ ≤ L(κ - κ₀ - 1)` (l.12687) one charge ceiling `ē₀` serves both
`exists_chargeCeiling_activityNorm_reblockFamily_determinantShift_le` (the norm bound
eq:rgnl-reblocked-determinant, a REDUCTION on the cornered convention, with its two consequences)
and `exists_chargeCeiling_isAnalyticOn_reblockFamily_determinantShift` (holomorphy on
`R̃_{k+1} × 𝔛_{k+1}`): `a' = max a'₁ a'₂` (`IsZeroRowConstant.mono_right`,
`fermionThreshold_le_of_le`: `M ≥ M_F(a', C_V, κ + 2)` gives both thresholds) and the ceiling is
the smaller of the two. The data hypotheses are those of the norm theorem (the printed
eq:determinant-gain-conditions, l.8436–8441, and `ε ≤ 1/200`). -/
theorem exists_chargeCeiling_reblockFamily_determinantShift_constants {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 200) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ κ : ℝ, Polymer.decay₀ ≤ κ → κ ≤ L * (κ - Polymer.decay₀ - 1) →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ CF CPph γw : ℝ, 0 ≤ γw →
      32 * a' * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤ (M : ℝ) →
      Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
      8 * (M : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
      (M : ℝ) * (-Real.log e) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      ∀ θ : ℝ, 0 ≤ θ → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ {G J : Type*} [Fintype J] [LinearOrder J] (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (w' : J → ℝ),
      0 ≤ w' → ∀ 𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))),
      (∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      Extraction.activityNorm w' κ (Polymer.size K')
          (Extraction.connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
            (Extraction.connectionScale L (L ^ k) (M * K'))
            (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
              (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m e αχ) X ζ))) ≤
        ENNReal.ofReal (8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (1 / 4 : ℝ)) ∧
      (8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (2 * ε) ≤ 1 →
        8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (1 / 4 : ℝ) ≤
            e ^ (1 / 4 - 2 * ε)) ∧
      e ^ (1 / 4 - 2 * ε) ≤ ((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 2 * ε) ∧
      Extraction.IsAnalyticOn
        (Extraction.connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
          (Extraction.connectionScale L (L ^ k) (M * K'))
          (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
            (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m e αχ) X ζ))) := by
  obtain ⟨γd, hγd, a₁, ha₁, hZ, H₁⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_determinantShift_le hρ hρ1 L hL hL5 hε hε1
      hαh0 hαh1
  obtain ⟨a₂, ha₂, ē₂, hē₂, H₂⟩ :=
    exists_chargeCeiling_isAnalyticOn_reblockFamily_determinantShift hρ hρ1 L hL hL5 hε
      (hε1.trans (by norm_num)) hαh0 hαh1
  have hCV : (0 : ℝ) ≤ 2 * Real.exp 1 * (42 + 6 * 1) := by positivity
  have hd0 : 0 ≤ Polymer.decay₀ := by
    rw [Polymer.decay₀]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  refine ⟨γd, hγd, max a₁ a₂, ha₁.trans (le_max_left _ _),
    fun t ↦ IsZeroRowConstant.mono_right ρ (hZ t) (le_max_left _ _), fun κ hκ0 hκL ↦ ?_⟩
  obtain ⟨ē₁, hē₁, H₁⟩ := H₁ κ hκ0 hκL
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun CF CPph γw hγw hCF M K' _ _ hLM hoddM h4 hthr hoddK h13
    k m hm0 hm1 e he he₀ hv heε hgain hℓ θ hθ αχ hχ G J _ _ f w' hw' 𝒳 h𝒳 ↦ ?_⟩
  have hCF₁ : 32 * a₁ * Real.exp (27 * (κ + 2)) ≤ CF :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      (Real.exp_pos _).le).trans hCF
  have hthr₁ := (fermionThreshold_le_of_le hCV ha₁ (le_max_left a₁ a₂) le_rfl).trans hthr
  have hthr₂ := (fermionThreshold_le_of_le hCV ha₂ (le_max_right a₁ a₂)
    (by linarith : (2 : ℝ) ≤ κ + 2)).trans hthr
  obtain ⟨h1, h2, h3⟩ := H₁ CF CPph γw hγw hCF₁ M K' hLM hoddM h4 hthr₁ hoddK h13 k m hm0 hm1 e he
    (he₀.trans (min_le_left _ _)) hv heε hgain hℓ θ hθ αχ hχ f w' hw' 𝒳 h𝒳
  exact ⟨h1, h2, h3, H₂ M K' hLM hoddM h4 hthr₂ hoddK h13 k m hm0 hm1 e he
    (he₀.trans (min_le_right _ _)) hv heε θ hθ αχ hχ f 𝒳 h𝒳⟩

end Constants

section Fold

/-- **`𝓛δE_k^det ∈ K_{k+1}^x`** ([NL1] QED3.tex 31a47c5 l.12666–12677, "The reblocked
determinant term belongs to `K_{k+1}^x`", with eq:rgnl-reblocked-determinant l.12678–12690) at the
step data, every level `k`: with the constants of
`exists_chargeCeiling_reblockFamily_determinantShift_constants` (one `(γd, a')`, for every rate `κ`
with `κ₀ ≤ κ ≤ L(κ - κ₀ - 1)` one charge ceiling), for every block scale `M`, odd `K' ≥ 13`, level
`k`, mass `0 ≤ m ≤ L^{-k}`, charge `e` below the ceiling with eq:determinant-gain-conditions,
Hölder exponent `θ ≥ 0`, real character `α_χ` (`χ_ν = ±1`; the step's antiperiodic one),
generator map `f` into the level-`(k+1)` chamber generators and the family `𝒳` of the
wall-connected fine polymers, the reblocked scalar family
`𝓛δE_k^det(Y; ζ) = ∑_{X̄^L = LY} δE_k^det(X; ζ_L)` restricted to `R̃_{k+1} × 𝔛_{k+1}` (charge
`L^{1/2} e`, radius `L M`):
* belongs to `K_{k+1}^{x,ℂ}` (`chamberActivitySpace (L L^k) (M K') M K' (L^{1/2} e) ε θ κ (L M)`);
* has `‖𝓛δE_k^det‖_{k+1}^x ≤ 8 c_rb L³ C_d M³ e^{1/4}` (eq:rgnl-reblocked-determinant; a
  REDUCTION on the cornered convention, Divergences DEF-W111-CHAR (a), QED3-CHAR-EVENNESS,
  DEF-W111-SCALE);
* is real for `𝐊 = conj ∘ map (chamberReality (γ₅ (i γ₂)))` (`IsRealFamily` of its extension; with
  the first conjunct this is membership in `K_{k+1}^x` by `mk_mem_chamberRealActivitySpace`).
The clauses: holomorphy and norm from the constants theorem, legs
`isLocal_reblockFamily_determinantShift_chamberDeterminantTerm`, read-locality
`isReadLocal_reblockFamily_determinantShift_chamberDeterminantTerm`, local gauge
`isGaugeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm` (radius `L L^k`), charge
`isChargeConjugate_reblockFamily_determinantShift_chamberDeterminantTerm`, lattice
`isLatticeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm_of_right_eq_one` (the
connected polymers are invariant, `connected_induce_finsetCongr_toPerm`), balance
`repr_reblockFamily_determinantShift_chamberDeterminantTerm_eq_zero_of_card_ne`, reality
`isRealFamily_reblockFamily_determinantShift_chamberDeterminantTerm`; assembled by
`restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn`. -/
theorem exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_mem_chamberActivitySpace
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ κ : ℝ, Polymer.decay₀ ≤ κ → κ ≤ L * (κ - Polymer.decay₀ - 1) →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ CF CPph γw : ℝ, 0 ≤ γw →
      32 * a' * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤ (M : ℝ) →
      Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
      8 * (M : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
      (M : ℝ) * (-Real.log e) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      ∀ θ : ℝ, 0 ≤ θ → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ {G : Type*}
        [LinearOrder
          (Extraction.ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
        (f : (G → ℂ) →ₗ[ℂ] (Extraction.ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
      (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      Extraction.restrictFamily
          (Extraction.connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
          (Extraction.connectionScale L (L ^ k) (M * K'))
          (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
            (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m e αχ) X ζ))) ∈
        Extraction.chamberActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κ
          ((L : ℝ) * M) ∧
      Extraction.activityNorm (fun g : Extraction.ActivityLeg (L * L ^ k * (M * K'))
          (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
            Extraction.activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (Polymer.size K') Set.univ
        (Extraction.restrictFamily
          (Extraction.connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
          (Extraction.connectionScale L (L ^ k) (M * K'))
          (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
            (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m e αχ) X ζ)))) ≤
        ENNReal.ofReal (8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (1 / 4 : ℝ)) ∧
      Extraction.IsRealFamily (Extraction.chamberReality
          (Extraction.chamberGammaFive * (Complex.I • Extraction.chamberGamma 1)))
        (Extraction.connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (Extraction.extendFamily _ (Extraction.restrictFamily
          (Extraction.connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
            (Extraction.connectionScale L (L ^ k) (M * K'))
            (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
              (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m e αχ) X ζ))))) := by
  obtain ⟨γd, hγd, a', ha', hZ, H⟩ :=
    exists_chargeCeiling_reblockFamily_determinantShift_constants hρ hρ1 L hL hL5 hε hε1 hαh0
      hαh1
  refine ⟨γd, hγd, a', ha', hZ, fun κ hκ0 hκL ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ0 hκL
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF M K' _ _ hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he
    he₀ hv heε hgain hℓ θ hθ αχ hχ G _ f 𝒳 h𝒳 ↦ ?_⟩
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hw : 0 ≤ fun g : Extraction.ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        Extraction.activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Extraction.activityLegWeight_nonneg (Real.rpow_pos_of_pos he' _).le
      (Real.rpow_pos_of_pos he' _).le _
  have h𝒳' : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ (h𝒳 X).1 hX
  obtain ⟨hnorm, -, -, han⟩ := H CF CPph γw hγw hCF M K' hLM hoddM h4 hthr hoddK h13 k m hm0 hm1
    e he he₀ hv heε hgain hℓ θ hθ αχ hχ f _ hw 𝒳 h𝒳'
  have h3 := three_mul_add_le_mul_mul_of_thirteen_le (L := L) (M := M) (by omega) (by omega) h13
  have hModd : Odd M := by
    obtain ⟨c, rfl⟩ := hLM
    rw [Nat.mul_div_cancel_left c (NeZero.pos L)] at hoddM
    exact hL.mul hoddM
  refine ⟨restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn (hL.mul hL.pow) hModd he' hθ
    han (isLocal_reblockFamily_determinantShift_chamberDeterminantTerm (ρ := ρ) k m e αχ f _ 𝒳)
    (fun X ζ ζ' h ↦ isReadLocal_reblockFamily_determinantShift_chamberDeterminantTerm (ρ := ρ) hL
      hLM hoddM h4 h3 k m e αχ f 𝒳 X ζ ζ' h.2.2)
    (hnorm.trans_lt ENNReal.ofReal_lt_top)
    (isGaugeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm (ρ := ρ) hL hLM hoddM
      h4 h3 k m e αχ f _ _ _ (L * L ^ k) 𝒳 _)
    (isChargeConjugate_reblockFamily_determinantShift_chamberDeterminantTerm (ρ := ρ) k m e αχ f _
      𝒳 _)
    (fun S _ r hr _ a ↦
      isLatticeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm_of_right_eq_one
        (ρ := ρ) hL hLM hoddM h4 h3 k m e hχ f _ r hr a 𝒳
        (fun X ↦ by rw [h𝒳, h𝒳]; exact Extraction.connected_induce_finsetCongr_toPerm _ X) _)
    (fun Y ζ T hT ↦ repr_reblockFamily_determinantShift_chamberDeterminantTerm_eq_zero_of_card_ne
      (ρ := ρ) k m e αχ f 𝒳 _ _ hT Y ζ), ?_, ?_⟩
  · rw [Extraction.activityNorm_restrictFamily]
    exact hnorm
  · exact (isRealFamily_reblockFamily_determinantShift_chamberDeterminantTerm (ρ := ρ) k m e αχ f _
      𝒳 _).extendFamily_restrictFamily fun ζ hζ ↦ Extraction.neg_star_mem_connectionDomain hζ

end Fold

section OneConnection

open Extraction Polymer OddCover

variable {n M K : ℕ} [NeZero n] [NeZero M] [NeZero K]
  [LinearOrder (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2))]

/-- **The restriction to `𝒞 = 0` keeps the requirements** (QED3.tex 31a47c5 l.12691–12692,
"Restriction to `𝒞 = 0` gives the same result"; the spaces `K_k^ℂ` of l.8673–8674): a family `E`
of connection pairs that is analytic on `R̃_k × 𝔛_k`, leg-local, reads only the bonds meeting its
polymer (on all pairs), has finite norm on `R̃_k × 𝔛_k`, is gauge covariant, charge conjugate,
lattice covariant there and balanced gives, read at `(𝒜, 0)`, a member of `K_k^ℂ`
(`chamberSingleActivitySpace`) after restriction to `R̃_k`: `(𝒜, 0) ∈ R̃_k × 𝔛_k` for `𝒜 ∈ R̃_k`
(`zero_mem_differenceDomain_chamber`, `e > 0`), the gauge clause at `λ' = 0`, `-(𝒜, 0) = (-𝒜, 0)`,
`g (𝒜, 0) = (g 𝒜, 0)`; assembled by
`restrictFamily_mem_chamberSingleActivitySpace_of_isAnalyticOn`. -/
theorem restrictFamily_apply_zero_mem_chamberSingleActivitySpace (hn : Odd n) (hM : Odd M)
    {e ε α κ R₀ : ℝ} (he : 0 < e) (hα : 0 ≤ α)
    {E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (han : IsAnalyticOn (connectionDomain (ι := Fin 3) n (M * K) M R₀ α
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E)
    (hloc : IsLocal (activityLegs ((Int.castAddHom (ZMod (n * (M * K)))).compLeft (Fin 3))
      (n * M) K) E)
    (hrd : IsReadLocal (fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) K) X ζ ζ') E)
    (hfin : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
      (ofLex g).1) κ (size K) (connectionDomain (ι := Fin 3) n (M * K) M R₀ α
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E < ⊤)
    (hgauge : IsGaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) K))
      (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E)
    (hcharge : IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1))
      (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E)
    (hlat : ∀ S ∈ chamberSpinGroup, ∀ r : SignedPerm (Fin 3), r.right = 1 →
      (∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
        ((r.left μ : ℤ) : ℂ) • chamberGamma μ) → ∀ a : Fin 3 → ℤ,
      IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
          (blockSymm 1 r a)).finsetCongr
        (connectionPairAct (blockSymm (n * M) r a))
        (chamberLatticeSubst (blockSymm (n * M) r a)
          (latticeSymmetrySign (n * (M * K)) (blockSymm (n * M) r a))
          ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ])
        (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε))) E)
    (hbal : ∀ X ζ (T : Finset (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)),
      (T.filter fun g ↦ (ofLex g).2 = 0).card ≠ (T.filter fun g ↦ (ofLex g).2 = 1).card →
      (Pi.basisFun ℂ _).ExteriorAlgebra.repr (E X ζ) T = 0) :
    restrictFamily (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) (fun X A ↦ E X (A, 0)) ∈
      chamberSingleActivitySpace n (M * K) M K e ε α κ R₀ := by
  have hmaps : Set.MapsTo (fun A : LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ ↦
      (A, (0 : LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ)))
      (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3))
      (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) := fun A hA ↦ ⟨hA, zero_mem_differenceDomain_chamber he⟩
  have hd : Differentiable ℂ fun A : LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ ↦
      (A, (0 : LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ)) :=
    differentiable_id.prodMk (differentiable_const _)
  refine restrictFamily_mem_chamberSingleActivitySpace_of_isAnalyticOn hn hM he hα
    (fun X S ↦ (han X S).comp hd.differentiableOn hmaps) (fun X A ↦ hloc X (A, 0))
    (fun X A A' h ↦ hrd X (A, 0) (A', 0) fun l hl ↦ ⟨h.2.2 l hl, rfl⟩)
    ((activityNorm_comp_le_of_mapsTo hmaps E).trans_lt hfin) (fun X lam A hA A₁ hA₁ h ↦ ?_)
    (fun X A hA ↦ ?_) (fun S hS r hr hSr a X A hA ↦ ?_) fun X A T hT ↦ hbal X (A, 0) T hT
  · have h' := hgauge X lam 0 (A, 0) (hmaps hA) (A₁, 0) (hmaps hA₁) h fun l _ ↦ by simp
    rwa [add_zero] at h'
  · have h' := hcharge X (A, 0) (hmaps hA)
    rwa [Prod.neg_mk, neg_zero] at h'
  · have h' := hlat S hS r hr hSr a X (A, 0) (hmaps hA)
    simp only [connectionPairAct, LinearMap.prodMap_apply, map_zero] at h'
    exact h'

omit [NeZero n] [NeZero M] [NeZero K]
  [LinearOrder (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2))] in
/-- **The reality requirement passes to the restriction to `𝒞 = 0`**: if `E` is real on
`R̃_k × 𝔛_k`, then `𝒜 ↦ E(X; 𝒜, 0)` is real on `R̃_k` (`-(𝒜, 0)‾ = (-𝒜̄, 0)`). -/
theorem isRealFamily_apply_zero {kr : (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2
      → ℂ) →ₗ[ℂ] (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    {e ε α R₀ : ℝ} (he : 0 < e)
    {E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hr : IsRealFamily kr (connectionDomain (ι := Fin 3) n (M * K) M R₀ α
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E) :
    IsRealFamily kr (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3)) (fun X A ↦ E X (A, 0)) :=
  fun X A hA ↦ by
    have h' := hr X (A, 0) ⟨hA, zero_mem_differenceDomain_chamber he⟩
    rwa [show -star ((A, 0) : (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ)) = (-star A, 0) from
      Prod.ext rfl (by simp)] at h'

end OneConnection

section OneConnectionStep

/-- **`𝓛E_k^det ∈ K_{k+1}` with the same bound** ([NL1] QED3.tex 31a47c5 l.12691–12692:
"Restriction to `𝒞 = 0` gives the same result for `𝓛E_k^det`") at the step data, every level `k`:
with the constants, data and polymer family of
`exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_mem_chamberActivitySpace`, the
one-connection family `𝒜 ↦ 𝓛δE_k^det(Y; 𝒜, 0)` (`= 𝓛E_k^det(Y, 𝒜)`,
`Extraction.determinantShift_zero_snd`) restricted to `R̃_{k+1}` belongs to `K_{k+1}^ℂ`
(`chamberSingleActivitySpace`), has norm at most `8 c_rb L³ C_d M³ e^{1/4}` (a REDUCTION on the
cornered convention, as the two-connection bound), and is real (`IsRealFamily` of its extension;
with the first conjunct, membership in `K_{k+1}` by `mk_mem_chamberRealSingleActivitySpace`). Proof:
the clauses of the two-connection fold, read at `(𝒜, 0)`
(`restrictFamily_apply_zero_mem_chamberSingleActivitySpace`, `isRealFamily_apply_zero`,
`activityNorm_comp_le_of_mapsTo`). -/
theorem exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_zero_mem
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 200) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ κ : ℝ, Polymer.decay₀ ≤ κ → κ ≤ L * (κ - Polymer.decay₀ - 1) →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ CF CPph γw : ℝ, 0 ≤ γw →
      32 * a' * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤ (M : ℝ) →
      Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
      8 * (M : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
      (M : ℝ) * (-Real.log e) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      ∀ θ : ℝ, 0 ≤ θ → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ {G : Type*}
        [LinearOrder
          (Extraction.ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
        (f : (G → ℂ) →ₗ[ℂ] (Extraction.ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
      (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      Extraction.restrictFamily (Extraction.gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M
          ((L : ℝ) * M) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (fun Y A ↦ Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
          (Extraction.connectionScale L (L ^ k) (M * K'))
          (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
            (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m e αχ) X ζ)) Y
          (A, 0)) ∈
        Extraction.chamberSingleActivitySpace (L * L ^ k) (M * K') M K'
          ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κ ((L : ℝ) * M) ∧
      Extraction.activityNorm (fun g : Extraction.ActivityLeg (L * L ^ k * (M * K'))
          (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
            Extraction.activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (Polymer.size K')
          Set.univ
        (Extraction.restrictFamily (Extraction.gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M
          ((L : ℝ) * M) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (fun Y A ↦ Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
          (Extraction.connectionScale L (L ^ k) (M * K'))
          (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
            (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m e αχ) X ζ)) Y
          (A, 0))) ≤
        ENNReal.ofReal (8 * (Polymer.sizeConst * Polymer.count₀) * (L : ℝ) ^ 3 *
          determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 * e ^ (1 / 4 : ℝ)) ∧
      Extraction.IsRealFamily (Extraction.chamberReality
          (Extraction.chamberGammaFive * (Complex.I • Extraction.chamberGamma 1)))
        (Extraction.gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M
          ((L : ℝ) * M) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (Extraction.extendFamily _ (Extraction.restrictFamily
          (Extraction.gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M
            ((L : ℝ) * M) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
          (fun Y A ↦ Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
            (Extraction.connectionScale L (L ^ k) (M * K'))
            (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
              (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m e αχ) X ζ)) Y
            (A, 0)))) := by
  obtain ⟨γd, hγd, a', ha', hZ, H⟩ :=
    exists_chargeCeiling_reblockFamily_determinantShift_constants hρ hρ1 L hL hL5 hε hε1 hαh0
      hαh1
  refine ⟨γd, hγd, a', ha', hZ, fun κ hκ0 hκL ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ0 hκL
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF M K' _ _ hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he
    he₀ hv heε hgain hℓ θ hθ αχ hχ G _ f 𝒳 h𝒳 ↦ ?_⟩
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hw : 0 ≤ fun g : Extraction.ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        Extraction.activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Extraction.activityLegWeight_nonneg (Real.rpow_pos_of_pos he' _).le
      (Real.rpow_pos_of_pos he' _).le _
  have h𝒳' : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ (h𝒳 X).1 hX
  obtain ⟨hnorm, -, -, han⟩ := H CF CPph γw hγw hCF M K' hLM hoddM h4 hthr hoddK h13 k m hm0 hm1
    e he he₀ hv heε hgain hℓ θ hθ αχ hχ f _ hw 𝒳 h𝒳'
  have h3 := three_mul_add_le_mul_mul_of_thirteen_le (L := L) (M := M) (by omega) (by omega) h13
  have hModd : Odd M := by
    obtain ⟨c, rfl⟩ := hLM
    rw [Nat.mul_div_cancel_left c (NeZero.pos L)] at hoddM
    exact hL.mul hoddM
  refine ⟨restrictFamily_apply_zero_mem_chamberSingleActivitySpace (hL.mul hL.pow) hModd he' hθ
    han (isLocal_reblockFamily_determinantShift_chamberDeterminantTerm (ρ := ρ) k m e αχ f _ 𝒳)
    (isReadLocal_reblockFamily_determinantShift_chamberDeterminantTerm (ρ := ρ) hL hLM hoddM h4
      h3 k m e αχ f 𝒳)
    (hnorm.trans_lt ENNReal.ofReal_lt_top)
    (isGaugeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm (ρ := ρ) hL hLM hoddM
      h4 h3 k m e αχ f _ _ _ (L * L ^ k) 𝒳 _)
    (isChargeConjugate_reblockFamily_determinantShift_chamberDeterminantTerm (ρ := ρ) k m e αχ f _
      𝒳 _)
    (fun S _ r hr _ a ↦
      isLatticeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm_of_right_eq_one
        (ρ := ρ) hL hLM hoddM h4 h3 k m e hχ f _ r hr a 𝒳
        (fun X ↦ by rw [h𝒳, h𝒳]; exact Extraction.connected_induce_finsetCongr_toPerm _ X) _)
    (fun Y ζ T hT ↦ repr_reblockFamily_determinantShift_chamberDeterminantTerm_eq_zero_of_card_ne
      (ρ := ρ) k m e αχ f 𝒳 _ _ hT Y ζ), ?_, ?_⟩
  · rw [Extraction.activityNorm_restrictFamily]
    refine (Extraction.activityNorm_comp_le_of_mapsTo (f := fun A ↦ (A, 0)) ?_ _).trans hnorm
    exact fun A hA ↦ ⟨hA, Extraction.zero_mem_differenceDomain_chamber he'⟩
  · exact (isRealFamily_apply_zero he'
      (isRealFamily_reblockFamily_determinantShift_chamberDeterminantTerm (ρ := ρ) k m e αχ f _ 𝒳
        _)).extendFamily_restrictFamily
      fun A hA ↦ Extraction.neg_star_mem_gaugeDomain hA

end OneConnectionStep

section Witness

/-- **A rate with `κ₀ ≤ κ ≤ L(κ - κ₀ - 1)`** (witness of the rate hypotheses of
`exists_chargeCeiling_reblockFamily_determinantShift_constants`; the printed `L(κ - κ₀ - 1) ≥ κ`,
l.12687): `κ = 2 κ₀ + 2` for every `L ≥ 2`. -/
theorem exists_rate_le_mul_sub_decay {L : ℝ} (hL : 2 ≤ L) :
    ∃ κ : ℝ, Polymer.decay₀ ≤ κ ∧ κ ≤ L * (κ - Polymer.decay₀ - 1) := by
  have hd0 : 0 ≤ Polymer.decay₀ := by
    rw [Polymer.decay₀]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  refine ⟨2 * Polymer.decay₀ + 2, by linarith, ?_⟩
  nlinarith

/-- **The wall-connected polymers form a finite family** (witness of the polymer hypothesis of
`exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_mem_chamberActivitySpace`). -/
theorem exists_finset_iff_connected (K : ℕ) [NeZero K] :
    ∃ 𝒳 : Finset (Finset (Fin 3 → ZMod K)), ∀ X, X ∈ 𝒳 ↔
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected := by
  classical
  exact ⟨Finset.univ.filter fun X : Finset (Fin 3 → ZMod K) ↦
    ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected,
    fun X ↦ by simp⟩

end Witness

end AbelianGauge
