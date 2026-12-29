/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberContractionFstMembership
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleStepDifference
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SingleStepActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroStepActivity
public import GibbsMeasure.Model.ChamberDirac.FreeCoercivity

/-!
# The printed one-connection step map at levels `k ≥ 1`: its three parts and its membership

The flow moves the one-connection activities by the printed map
`Φ_k(m, E) = 𝓛(R E)^nat + 𝓛 E^det + E^*(m, E)` (QED3.tex 31a47c5 eq:rgfl-activity-recursion
l.13533–13535; lane QED-FLOW's `chamberSingleStepActivity`). Its window estimates
(eq:rgfl-window-estimates l.13560–13573), with the membership of its output (thm:rgnl-current-step,
l.12717), are statements about this map: (a) membership of its output in `K_{k+1}` on the ball, (b)
the size line, (c) the Lipschitz line.
This file states (a) at the chamber objects.

* `chamberSingleStepActivity_eq_add`: `Φ_k(m, E)` in its three parts at the data of the map (the
  identity `stepActivity_extendFamily_fst_apply_zero_eq` of `ChamberSingleStepDifference`);
* `exists_chargeCeiling_contractionConditions`: the charge conditions of the contraction below
  one ceiling;
* `exists_chargeCeiling_restrictFamily_chamberSingleStepActivity_mem_chamberSingleActivitySpace`:
  (a) at every level `k ≥ 1`, on `Ball_k(4)`: the restriction of `Φ_k(m, E)` to `R̃_{k+1}` lies in
  `K_{k+1}^ℂ`, at one decay rate (weaker than the print, which allows every admissible rate). The
  three parts are the contraction on `K_k`
  (`chamberContraction_extendFamily_fst_mem_chamberSingleActivitySpace`, READING / OPEN: the pair
  proof of prop:rg-activity-contraction, l.10041–10203, read at one connection), the reblocked
  determinant term of lane C9-B
  (`exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_zero_mem`, bridged to the
  determinant summand by `reblockFamily_algebraMap`) and the one-connection correction
  (`exists_restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace`).

The size line (b) and the Lipschitz line (c) are not stated here.

## References

* QED3.tex (31a47c5): §RG prop:rg-activity-contraction; §RGNL thm:rgnl-current-step,
  prop:rgnl-scaled-correction; §RGFL eq:rgfl-activity-recursion, eq:rgfl-window-estimates.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer OddCover SimpleGraph

section Parts

/-- **The printed one-connection step map in its three parts** (QED3.tex 31a47c5
eq:rgfl-activity-recursion l.13533–13535, `Φ_k(m, E) = 𝓛(R E)^nat + 𝓛 E^det + E^*(m, E)`): at the
data of `chamberSingleStepActivity` (the extraction signs `polymerLiftSign`, the weight
`ν = (L^k)^{-3}/48`, the wall-connected polymers, the determinant term
`chamberDeterminantTerm ρ L M K' k m₀ q αχ`, `E_k^♯` at the incoming mass `m`), `Φ_k(m, E)(Y; 𝒜')`
is the contraction of the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)` at `(𝒜', 0)`, plus the reblocked
determinant shift at `(𝒜', 0)_L`, plus `chamberSingleScaledCorrection` of `E` at `𝒜'`
(`stepActivity_extendFamily_fst_apply_zero_eq` at these data; the selection of the pair part is
decidable in one way only). -/
theorem chamberSingleStepActivity_eq_add (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m₀ q ε : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ)
    [Fact (0 < p₀)]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
      (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
      (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false]
    (m : ℝ) {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (E : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (Y : Finset (Fin 3 → ZMod K'))
    (A : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m E Y A =
      chamberContraction (rfl : M * K' = M * K') q α (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
          (polymerLiftSign (L ^ k * M) (L * K')) (connectedPolymers (L * K'))
          (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily dom₁ E X ζ.1) Y (A, 0) +
        algebraMap ℂ _ (∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
          determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X
            (connectionScale L (L ^ k) (M * K') (A, 0))) +
        chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
          (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
            (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
          (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
          (connectedPolymers (L * K')) (connectedPolymers (L * K')) (connectedPolymers (L * K'))
          (m : ℂ) E Y A := by
  unfold chamberSingleStepActivity
  convert stepActivity_extendFamily_fst_apply_zero_eq L k M K' ![6, 6 * √2, 6 * √2, 6] ρ α bE m₀ q
    αχ (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
    (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
    (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
    (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
    (connectedPolymers (L * K')) (connectedPolymers (L * K')) (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
    (polymerLiftSign (L ^ k * M) (L * K')) (chamberDeterminantTerm ρ L M K' k m₀ q αχ) E
    (m : ℂ) Y A using 2

/-- **The charge conditions of the contraction below one ceiling**
(eq:rg-adjustment-charge-condition and the charge part of eq:rg-contraction-parameters, QED3.tex
31a47c5 l.9365–9367, l.9481–9488): for `ε > 0` and fixed `L`, `M`, every small positive charge has
`e^ε ≤ 1/4`, `160 L^{1+3ε/2} M e^ε ≤ 1`, `9 M L^ε e^{2ε} ≤ 1` and `90 c_X L M e^ε ≤ 1`. -/
theorem exists_chargeCeiling_contractionConditions {ε : ℝ} (hε : 0 < ε) (L M : ℝ) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē → e ^ ε ≤ 1 / 4 ∧
      160 * L ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1 ∧ 9 * M * L ^ ε * e ^ (2 * ε) ≤ 1 ∧
      90 * sizeConst * L * M * e ^ ε ≤ 1 := by
  refine exists_pos_forall_le_of_eventually_nhdsGT ?_
  filter_upwards [eventually_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 4) hε,
    eventually_mul_rpow_le (160 * L ^ (1 + 3 * ε / 2) * M) one_pos hε,
    eventually_mul_rpow_le (9 * M * L ^ ε) one_pos (by linarith : (0 : ℝ) < 2 * ε),
    eventually_mul_rpow_le (90 * sizeConst * L * M) one_pos hε] with e h1 h2 h3 h4
  exact ⟨by rwa [one_mul] at h1, h2, h3, h4⟩

end Parts

section Membership

/-- Weaker than the print: at ONE decay rate `κ_d` (the existential rate of the one-connection
correction, `exists_restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace`),
not at every rate of eq:rg-contraction-polymer-parameters.

**The membership (a): `Φ_k(m, E) ∈ K_{k+1}^ℂ` on `Ball_k(4)` at every level `k ≥ 1`**
(QED3.tex 31a47c5 thm:rgnl-current-step, "Moreover `𝓔⁺ ∈ K_{k+1}^x`", l.12717, in the one-connection
form of eq:rgfl-activity-recursion l.13533–13535; READING / OPEN for its contraction part: the
contraction on `K_k` is the pair proof of prop:rg-activity-contraction, l.10041–10203, read at one
connection). The quantifiers
follow the print's order of constants: the fixed parameters (`0 < ρ ≤ 1`; odd `L ≥ 4^8` with RN1's
`L^{1/8-3/400} ≥ 2400`; the exponent `0 ≤ α < 1` of the domains and the chain images; FBM1's
Hölder exponent `0 < αh < 1`; MBM1's reflection eigenbasis); then ONE decay rate `κ_d` with
eq:rg-contraction-polymer-parameters (that of the one-connection correction); then
`0 < ε ≤ 1/200` with `1 - ε < α` (eq:rg-contraction-parameters); then every large block side
`M = L^j`; then ONE charge ceiling `ē > 0` (the least of the ceilings of the correction, of the
determinant term, of `exists_chargeCeiling_contractionConditions` and of
`exists_chargeCeiling_levelZeroDeterminantGain`). For every charge `0 < q ≤ ē`, level `k ≥ 1`,
odd torus side `K' ≥ 13 L` (`ℓ ≥ 13 L² M`, l.9479–9480) with the volume condition
`M (-log q)² ≤ L M K'` of the determinant term, bare mass `0 ≤ m₀ ≤ L^{-k}`, box radius
`p₀ ≤ q^{-ε/4}`, antiperiodic character `e^{iqα_χ} = -1`, the generator orders, and every
`(m, E) ∈ Ball_k(4)` (`E ∈ K_k^ℂ` with `‖E‖_k ≤ 4 q^{1/4-7ε}`, real `|m| ≤ 4 q^{3/4-8ε}`), the
restriction of `chamberSingleStepActivity … m E` to `R̃_{k+1}` lies in `K_{k+1}^ℂ`. -/
theorem exists_chargeCeiling_restrictFamily_chamberSingleStepActivity_mem_chamberSingleActivitySpace
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE) :
    ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M], ∃ ē : ℝ, 0 < ē ∧ ∀ q : ℝ, 0 < q → q ≤ ē →
      ∀ {k K' : ℕ} [NeZero K'] (m₀ : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ)
        [Fact (0 < p₀)]
        [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))))]
        [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
          (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
          (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
        [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
          (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
          (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
        [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false],
      1 ≤ k → Odd K' → 13 * L ≤ K' → (M : ℝ) * (-Real.log q) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      0 ≤ m₀ → m₀ ≤ 1 / (L ^ k : ℕ) → p₀ ≤ q ^ (-ε / 4) →
      (∀ I, Complex.exp (Complex.I * q * αχ I) = -1) →
      ∀ (m : ℝ) (E : Finset (Fin 3 → ZMod (L * K')) → gaugeDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
        (connectionThreshold q ε 3) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M) →
      activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
        κd (size (L * K')) Set.univ E ≤ ENNReal.ofReal (4 * q ^ (1 / 4 - 7 * ε)) →
      |m| ≤ 4 * q ^ (3 / 4 - 8 * ε) →
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
        (fun Y A ↦ chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m E Y A) ∈
        chamberSingleActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α κd
          ((L : ℝ) * M) := by
  have hL5 : 5 ≤ L := le_trans (by norm_num) hL8
  have hL1 : 1 < L := by omega
  obtain ⟨κd, hκd1, hκd2, HE⟩ :=
    exists_restrictFamily_chamberSingleScaledCorrection_mem_chamberSingleActivitySpace
      ![6, 6 * √2, 6 * √2, 6] ρ sum_smul_bondDirection_standard hρ standardWeights_pos
      (by rw [show (Fin.last (2 + 1) : Fin 4) = 3 from rfl]; norm_num)
      (abs_le.2 ⟨by linarith, hρ1⟩) L hL hL8 hα0 hα1 hα0 hα1 bE hbE
  have hd0 : 0 ≤ decay₀ := by
    unfold decay₀
    have := Real.log_nonneg (show (1 : ℝ) ≤ 72 by norm_num)
    positivity
  have hκ0 : decay₀ ≤ κd := by linarith
  have hκL : κd ≤ L * (κd - decay₀ - 1) := by
    have h : (L : ℝ) * (κd - 6 * decay₀ - 4) ≤ L * (κd - decay₀ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  refine ⟨κd, hκd1, hκd2, fun ε hε hεbar hα ↦ ?_⟩
  obtain ⟨γd, -, a', -, -, H⟩ :=
    exists_chargeCeiling_restrictFamily_reblockFamily_determinantShift_zero_mem hρ hρ1 L hL hL5 hε
      hεbar hαh0 hαh1
  obtain ⟨ē₀, hē₀, H2⟩ := H κd hκ0 hκL
  have hT : ∀ᶠ M in Filter.map (L ^ ·) atTop, L ∣ M ∧ Odd (M / L) ∧ 4 * L < M ∧ Odd M ∧
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κd + 2) ≤ (M : ℝ) := by
    rw [Filter.eventually_map]
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt
      (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κd + 2))
      (by exact_mod_cast hL1 : (1 : ℝ) < L)
    filter_upwards [eventually_ge_atTop (j + 2)] with i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hdiv : L ^ (j + 2 + d) / L = L ^ (j + 1 + d) := by
      rw [show j + 2 + d = (j + 1 + d) + 1 by ring, pow_succ, Nat.mul_div_cancel _ (by omega)]
    refine ⟨dvd_pow_self L (by omega), by rw [hdiv]; exact hL.pow, ?_, hL.pow, ?_⟩
    · calc 4 * L < L * L := by nlinarith
        _ = L ^ 2 := (sq L).symm
        _ ≤ L ^ (j + 2 + d) := Nat.pow_le_pow_right (by omega) (by omega)
    · calc fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κd + 2) ≤ (L : ℝ) ^ j := hj.le
        _ ≤ (L : ℝ) ^ (j + 2 + d) :=
          pow_le_pow_right₀ (by exact_mod_cast hL1.le) (by omega)
        _ = ((L ^ (j + 2 + d) : ℕ) : ℝ) := by push_cast; rfl
  filter_upwards [HE, hT] with M hME hMT
  intro _
  obtain ⟨hLM, hMLodd, h4L, hModd, hthr⟩ := hMT
  obtain ⟨ē₁, hē₁, H1⟩ := hME ε hε hεbar
  obtain ⟨ē₂, hē₂, H3⟩ := exists_chargeCeiling_contractionConditions hε (L : ℝ) (M : ℝ)
  obtain ⟨ē₃, hē₃, H4⟩ := exists_chargeCeiling_levelZeroDeterminantGain hε (M : ℝ)
  refine ⟨min (min ē₁ ē₀) (min ē₂ ē₃), lt_min (lt_min hē₁ hē₀) (lt_min hē₂ hē₃),
    fun q hq hqē k K' _ m₀ αχ p₀ _ _ _ _ _ _ _ _ hk hK'o hK'L hvol hm0 hm1 hp₀ hχ m E hE hEB hm ↦
      ?_⟩
  have hq1 : q ≤ ē₁ := hqē.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hq0 : q ≤ ē₀ := hqē.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hq2 : q ≤ ē₂ := hqē.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hq3 : q ≤ ē₃ := hqē.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨he4, h160, h9, h90⟩ := H3 q hq hq2
  obtain ⟨hlog, -, hgain⟩ := H4 q hq hq3
  have hN : 13 * L ^ 2 * M ≤ L * (M * K') := by
    calc 13 * L ^ 2 * M = L * M * (13 * L) := by ring
      _ ≤ L * M * K' := Nat.mul_le_mul_left _ hK'L
      _ = L * (M * K') := by ring
  have hν : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 := by
    have : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega) k
    positivity
  have hν48 : ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 * (48 * ((L ^ k * M : ℕ) : ℝ) ^ 3) =
      (M : ℝ) ^ 3 := by
    have : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (by omega) k
    push_cast at this ⊢
    have h' : (L : ℝ) ^ k ≠ 0 := this.ne'
    field_simp
  -- the contraction on `K_k`
  have hcon := (chamberContraction_extendFamily_fst_mem_chamberSingleActivitySpace
    (n := L ^ k) (L := L) (M := M) (Nc := K') hL.pow hL hModd hε hεbar hα hα1 hL2400 hq he4 h160 h9
    h90 hN hκd1 hκd2 hν hE).1
  -- the determinant term of lane C9-B, bridged to the determinant summand
  have hdet := (H2 (32 * a' * Real.exp (27 * (κd + 2))) 0 0 le_rfl le_rfl M K' hLM hMLodd h4L hthr
    hK'o (by omega) k m₀ hm0 hm1 q hq hq0 hlog he4 hgain hvol α hα0 αχ
    (fun I ↦ by rw [hχ I]; norm_num)
    (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
      (show L ^ k * M ≤ L * L ^ k * M by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
    (connectedPolymers (L * K')) (fun X ↦ mem_connectedPolymers)).1
  simp only [reblockFamily_algebraMap] at hdet
  -- the one-connection correction
  have hcor := (H1 q hq hq1 (k := k) (K' := K') m₀ (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
    (connectedPolymers (L * K')) p₀ 1
    (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
    le_rfl (by omega) hK'o hk (𝒴 := connectedPolymers (L * K')) (fun Y ↦ mem_connectedPolymers)
    hm0 hm1 (CT := reconstructionRowConstant L (1 - (L : ℝ)⁻¹)) (fun X ↦ mem_connectedPolymers)
    (by norm_num) rfl hν.le hν48 rfl (Λp := connectedPolymers (L * K'))
    (fun Y ↦ mem_connectedPolymers) (𝒳' := connectedPolymers (L * K'))
    (fun X ↦ mem_connectedPolymers) hp₀ (fun ν ↦ hχ _) (m : ℂ) E hE hEB
    (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hm)).1
  have hsplit : restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (fun Y A ↦ chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m E Y A) =
    restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (fun Y A ↦ chamberContraction (rfl : M * K' = M * K') q α (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (polymerLiftSign (L ^ k * M) (L * K')) (connectedPolymers (L * K'))
        (fun X (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
          extendFamily _ E X ζ.1) Y (A, 0)) +
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (fun Y A ↦ algebraMap ℂ _ (∑ X ∈ connectedPolymers (L * K') with
        X.image (torusCoarse L K') = Y, determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ)
          X (connectionScale L (L ^ k) (M * K') (A, 0)))) +
      restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
      (chamberSingleScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
        (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
        (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
        (connectedPolymers (L * K')) (connectedPolymers (L * K')) (connectedPolymers (L * K'))
        (m : ℂ) E) := by
    funext Y A
    simp only [restrictFamily, Pi.add_apply]
    exact chamberSingleStepActivity_eq_add ρ L α bE M k K' m₀ q ε αχ p₀ m E Y A
  rw [hsplit]
  exact add_mem (add_mem hcon hdet) hcor

end Membership

end AbelianGauge
