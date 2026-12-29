/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrection
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSingleActivitySpace
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionGauge
public import GibbsMeasure.Model.ChamberDirac.BoundaryCharacter

/-!
# The scaled correction `E_k^*` as a map of the incoming activity

[NL1, eq:rgnl-scaled-correction] (QED3.tex 31a47c5 l.12509–12515) defines the nonlinear correction
`E_k^*(m, 𝓔)(Y; 𝒜, 𝒞) = ∑_{X̄^L = L Y} S_L E_k^#(m, 𝓔)(X; 𝒜_L, 𝒞_L)` by field scaling and
reblocking of `E_k^#`. The carrier's chamber chain
(`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber`) bounds
this expression written out at the first-localization data, with RN1's scalar mass extraction
`m₀` existential. This file owns the three objects as data, at the chamber data of that chain
and an incoming family `𝓔` on any domain of connection pairs:

* `chamberMassExtraction`: RN1's scalar mass extraction `m(𝓔)` ([RN1, prop:rg-scalar-counterterms],
  eq:rg-counterterm-maps): the `(inl 0, inl 0)` entry of the mass counterterm of the
  first-localization image of `𝓔` at the cube `0`; for `𝓔 ∈ K_k^{x,ℂ}` the counterterm is
  `m(𝓔) 1` at every cube (`massCounterterm_eq_chamberMassExtraction_smul_one`);
* `chamberVacuumExtraction`: RN1's vacuum extraction `ε_v(𝓔)` at the cube `0`; for
  `𝓔 ∈ K_k^{x,ℂ}` it is the counterterm at every cube
  (`vacuumCounterterm_eq_chamberVacuumExtraction`);
* `chamberActivityLogarithm`: `E_k^#(m, 𝓔)` pulled back to the activity legs (`funLeft` along
  `Sum.inr`; the chain proves that `E_k^#` has no unit legs,
  `chamberFluctuationLogarithm_mem_supportAlg`, and on that subalgebra the extension by zero
  inverts the restriction, `ExteriorAlgebra.map_extendByZero_map_funLeft_of_mem_supportAlg`);
* `chamberScaledCorrection`: `E_k^*(m, 𝓔)`, the reblocking of `E_k^#` along `S_L`
  (`chamberLegScaling`) and the connection scaling (`connectionScale`), written as the chain's
  term (`chamberScaledCorrection_eq_reblockFamily`: the same as reblocking
  `chamberActivityLogarithm` along `S_L`).
* `exists_chargeCeiling_activityNorm_chamberScaledCorrection_le`: the chain's norm clause and
  eq:rgnl-coupling-Lipschitz for this map (the chain's `∃ m₀` is `m(𝓔)`,
  `chamberMassExtraction_eq_of_massCounterterm_eq`), at every fermion boundary character `α_χ`
  (the source's antiperiodic `α_χ = π / e` included); a reduction, NOT the source statement (the
  other clauses of `K_{k+1}^{x,ℂ}`, real data, `k = 0`, `𝒞 = 0`).
* the extractions on the one-connection space `K_k^ℂ` (`…_of_mem_chamberSingleActivitySpace`),
  their linearity and `m(𝓔|₀) = m(𝓔)` (`chamberMassExtraction_restrictZeroFamily`);
* `chamberSingleScaledCorrection`: the one-connection correction formed from `(m, E)`, and
  `chamberScaledCorrection_apply_zero_eq`: the restriction of `E_k^*(m, 𝓔)` to `𝒞 = 0` is the
  one-connection correction of `𝓔|₀` (prop:rgnl-scaled-correction, l.12542–12543), from the
  slice congruences `chamberFiniteActivity_congr_snd`, `chamberFluctuationLogarithm_congr_snd`,
  `chamberScaledCorrection_congr_zero`.
* `isGaugeCovariant_chamberScaledCorrection_of_mem_chamberActivitySpace`: the gauge clause of
  `E_k^* ∈ K_{k+1}^{x,ℂ}` at the source frame, for `𝓔 ∈ K_k^{x,ℂ}` (a reduction: the domain
  premises of the chain are premises).
* `isGaugeCovariantSingle_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace`: the
  gauge clause of `K_{k+1}` for the one-connection correction of `E ∈ K_k^ℂ` (the sum lift
  `(𝒜, 𝒞) ↦ E(𝒜 + 𝒞)`, `IsGaugeCovariantSingle.isGaugeCovariant_add`; a reduction).
* RN1's counterterm bounds on `K_k^ℂ`
  (`norm_chamberMassExtraction_le_of_mem_chamberSingleActivitySpace`,
  `norm_chamberVacuumExtraction_le_of_mem_chamberSingleActivitySpace`), the mass window
  `norm_chamberMassExtraction_sub_le_window`, and the reality of `m`, `ε_v` on `K_k`
  (`im_chamberMassExtraction_eq_zero_of_isRealFamily`,
  `im_chamberVacuumExtraction_eq_zero_of_isRealFamily`).
* `exists_chargeCeiling_activityNorm_chamberSingleScaledCorrection_le`: the norm and Lipschitz
  clauses on `K_k`, the chain (`…_le_analytic`) run on the first-connection lift
  (`restrictFamily_extendFamily_fst_premises_of_mem_chamberSingleActivitySpace`,
  `activityNorm_restrictFamily_extendFamily_fst_le`) and read at `𝒞 = 0`
  (`activityNorm_apply_zero_le`), at every fermion boundary character `α_χ`; a reduction.

The incoming mass enters as `m_k + m(𝓔)`, as in the chain (the mass after the extraction); `m` is
the lattice mass of the level-`k` operator.

**The fermion boundary character.** QED3's fermions are antiperiodic (QED3.tex 31a47c5 l.948–949;
the rows map antiperiodic fields to antiperiodic coarse fields, l.9056–9058). The three objects
take the seam angles `α_χ` of W111's flat seam connection `A_χ = seam α_χ`
(`CubicalCochain.seam`) and evaluate the generic `chamberFluctuationLogarithm` at `(𝒜 + A_χ, 𝒞)`
with the incoming remainder read at `(𝒜' - A_χ, 𝒞')`: every fermion object of the step (the rows
of `sub_{Y,B}`, `G₁`, `J^#`, `W^#`, `Γ_k`, `H_k`) reads `e^{iq(𝒜 + 𝒞 + A_χ)}`, the photon activity
reads `(𝒜 + Z, 𝒞)`. The source instance is `α_χ = π / e` (`e^{i e α_χ} = -1`); `α_χ = 0` is the
periodic instance (`chamberScaledCorrection_zero_char`), at which the charge clauses are still
stated (ChamberScaledCorrectionCharge; the antiperiodic instance is owed, Divergences NLM1-8.1-M′
(m)); the norm and Lipschitz clauses hold at every character
(`exists_chargeCeiling_activityNorm_chamberScaledCorrection_le`). The seam keeps the
connection domains (`add_seam_mem_splitGaugeDomain`, `sub_seam_mem_splitGaugeDomain`,
`chamber_seam_noWrap`), and gauge covariance travels along the translations
(`IsGaugeCovariant.comp_add_fst`, `IsGaugeCovariant.comp_sub_fst`), so the gauge clauses hold at
every character.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace AbelianGauge

section ScaledCorrectionMap

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **RN1's scalar mass extraction of a chamber activity** (data; [RN1,
prop:rg-scalar-counterterms], QED3.tex 31a47c5, with the counterterm map eq:rg-counterterm-maps):
the `(inl 0, inl 0)` entry of the mass counterterm `M(𝓔, 0)` (small polymers `d_M(X) ≤ L`,
antiperiodic extraction signs, site measure `ν'`) of the image of `𝓔` along the activity legs
`Sum.inr` of the first localization, read at the zero connection pair. For `𝓔 ∈ K_k^{x,ℂ}`,
`M(𝓔, q) = m(𝓔) 1` at every cube (`massCounterterm_eq_chamberMassExtraction_smul_one`). -/
def chamberMassExtraction (L k M K' : ℕ) [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (ν' : ℝ)
    {D : Type*} [Zero D] {dom : Set D}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) : ℂ :=
  massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex (L ^ k * M) (L * K') x.1)
    (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))
      0)
    (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))
      1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k * M) (L * K'))
    (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
      ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
        FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))))))
      (extendFamily _ 𝓔 X 0)) 0 (Sum.inl 0) (Sum.inl 0)

/-- **The scalar extraction is the counterterm's scalar**: if the mass counterterm of the
first-localization image of `𝓔` is `m₀ 1` at every cube, then `m(𝓔) = m₀`. -/
theorem chamberMassExtraction_eq_of_massCounterterm_eq {L k M K' : ℕ} [NeZero L] [NeZero M]
    [NeZero K'] [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (ν' : ℝ)
    {D : Type*} [Zero D] {dom : Set D}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) {m₀ : ℂ}
    (hc : ∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
      (polymerLiftSign (L ^ k * M) (L * K'))
      (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
          FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))))))
        (extendFamily _ 𝓔 X 0)) c = m₀ • 1) :
    chamberMassExtraction L k M K' ν' 𝓔 = m₀ := by
  have h := congrFun (congrFun (hc 0) (Sum.inl 0)) (Sum.inl 0)
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  exact h

/-- **RN1's mass counterterm of a chamber activity is `m(𝓔) 1`** ([RN1,
prop:rg-scalar-counterterms]): for `𝓔 ∈ K_k^{x,ℂ}` (`e > 0`, odd cube side `L^k M`,
`2 (L + 2) ≤ L K'`) the mass counterterm of its first-localization image is
`chamberMassExtraction 𝓔 • 1` at every cube
(`exists_massCounterterm_ordinaryGen_eq_smul_one_of_mem_chamberActivitySpace`, read at the cube
`0` and the entry `(inl 0, inl 0)`). -/
theorem massCounterterm_eq_chamberMassExtraction_smul_one {L k M K' : ℕ} [NeZero L] [NeZero M]
    [NeZero K'] [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] {e ε θ κ R₀ : ℝ} (he : 0 < e) (hnM : Odd (L ^ k * M))
    (hK : 2 * (L + 2) ≤ L * K') (ν' : ℝ)
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀)
    (q : Fin 3 → ZMod (L * K')) :
    massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
      (polymerLiftSign (L ^ k * M) (L * K'))
      (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
          FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))))))
        (extendFamily _ 𝓔 X 0)) q = chamberMassExtraction L k M K' ν' 𝓔 • 1 := by
  obtain ⟨m, hm⟩ := exists_massCounterterm_ordinaryGen_eq_smul_one_of_mem_chamberActivitySpace
    he hnM (by ring : M * (L * K') = L * (M * K')) hK h𝓔 ν'
  rw [chamberMassExtraction_eq_of_massCounterterm_eq ν' 𝓔 hm]
  exact hm q

/-- **RN1's vacuum extraction of a chamber activity** (data; [RN1, eq:rg-counterterm-maps]):
`ε_v(𝓔) = ε_v(𝓔, 0) = -∑_{X ∋ 0 small} a₀(X)` read at the zero connection pair (small polymers
`d_M(X) ≤ L`, site measure `ν'`). For `𝓔 ∈ K_k^{x,ℂ}` the counterterm does not depend on the cube
(`vacuumCounterterm_eq_chamberVacuumExtraction`). -/
def chamberVacuumExtraction (L k M K' : ℕ) [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))] (ν' : ℝ)
    {D : Type*} [Zero D] {dom : Set D}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) : ℂ :=
  vacuumCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
      cubeIndex (L ^ k * M) (L * K') x.1) (smallPolymers (L * K') L) ν'
    (fun X ↦ extendFamily _ 𝓔 X 0) 0

/-- **RN1's vacuum counterterm of a chamber activity is one scalar** ([RN1, before
prop:rg-scalar-counterterms]): for `𝓔 ∈ K_k^{x,ℂ}` (`e > 0`, odd cube side `L^k M`) the vacuum
counterterm at every cube is `chamberVacuumExtraction 𝓔`
(`vacuumCounterterm_eq_of_mem_chamberActivitySpace` against the cube `0`). -/
theorem vacuumCounterterm_eq_chamberVacuumExtraction {L k M K' : ℕ} [NeZero L] [NeZero M]
    [NeZero K'] [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] {e ε θ κ R₀ : ℝ} (he : 0 < e) (hnM : Odd (L ^ k * M))
    (ν' : ℝ)
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀)
    (q : Fin 3 → ZMod (L * K')) :
    vacuumCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1) (smallPolymers (L * K') L) ν'
      (fun X ↦ extendFamily _ 𝓔 X 0) q = chamberVacuumExtraction L k M K' ν' 𝓔 :=
  vacuumCounterterm_eq_of_mem_chamberActivitySpace he hnM (by ring) L h𝓔 ν' q 0

/-! ### The scalar extractions on the one-connection space `K_k^ℂ` -/

/-- **The zero-connection family of a one-connection activity is lattice covariant** ([RN1, §2.2],
QED3.tex 31a47c5 L8673–8678, and the proof of prop:rg-scalar-counterterms): for `E ∈ K_k^ℂ`
(`chamberSingleActivitySpace`, `e > 0`) the zero connection lies in `R̃_k` and is fixed by the
symmetries, so the lattice clause at `0` is `IsChamberZeroCovariant`. -/
theorem isChamberZeroCovariant_of_mem_chamberSingleActivitySpace {n N M K : ℕ} [NeZero n]
    [NeZero N] [NeZero M] [NeZero K] [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
    {e ε α κ R₀ : ℝ} (he : 0 < e)
    {E : Finset (Fin 3 → ZMod K) →
      gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace n N M K e ε α κ R₀) :
    IsChamberZeroCovariant n N M K (fun X ↦ extendFamily _ E X 0) := by
  have h0 : (0 : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ∈
      gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) :=
    (zero_mem_connectionDomain (M := M) (R := R₀) (θ := α) n N (Real.rpow_pos_of_pos he _)
      (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _)
      (Real.rpow_pos_of_pos he (-1 + 2 * ε)) (Real.rpow_pos_of_pos he (-1 + 3 * ε))).1
  obtain ⟨-, -, -, hLat, -⟩ := mem_chamberSingleActivitySpace_iff.1 hE
  intro S hS r hr hSr a X
  have h := hLat S hS r hr hSr a X 0 h0
  rw [map_zero] at h
  exact h

/-- **RN1's mass counterterm of a one-connection activity is `m(E) 1`** ([RN1,
prop:rg-scalar-counterterms] on `K_k^ℂ`, QED3.tex 31a47c5 L8673–8674): for `E ∈ K_k^ℂ`
(`chamberSingleActivitySpace`, `e > 0`, odd cube side `L^k M`, `2 (L + 2) ≤ L K'`) the mass
counterterm of its first-localization image is `chamberMassExtraction E • 1` at every cube. -/
theorem massCounterterm_eq_chamberMassExtraction_smul_one_of_mem_chamberSingleActivitySpace
    {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] {e ε θ κ R₀ : ℝ} (he : 0 < e) (hnM : Odd (L ^ k * M))
    (hK : 2 * (L + 2) ≤ L * K') (ν' : ℝ)
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀)
    (q : Fin 3 → ZMod (L * K')) :
    massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
      (polymerLiftSign (L ^ k * M) (L * K'))
      (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
          FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))))))
        (extendFamily _ E X 0)) q = chamberMassExtraction L k M K' ν' E • 1 := by
  obtain ⟨m, hm⟩ := exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant
    hnM (by ring : M * (L * K') = L * (M * K')) hK
    (isChamberZeroCovariant_of_mem_chamberSingleActivitySpace he hE) ν'
  rw [chamberMassExtraction_eq_of_massCounterterm_eq ν' E hm]
  exact hm q

/-- **RN1's vacuum counterterm of a one-connection activity is one scalar** ([RN1, before
prop:rg-scalar-counterterms] on `K_k^ℂ`): for `E ∈ K_k^ℂ` (`e > 0`, odd cube side `L^k M`) the
vacuum counterterm at every cube is `chamberVacuumExtraction E`
(`vacuumCounterterm_eq_of_isChamberZeroCovariant` against the cube `0`). -/
theorem vacuumCounterterm_eq_chamberVacuumExtraction_of_mem_chamberSingleActivitySpace
    {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    {e ε θ κ R₀ : ℝ} (he : 0 < e) (hnM : Odd (L ^ k * M)) (ν' : ℝ)
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀)
    (q : Fin 3 → ZMod (L * K')) :
    vacuumCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1) (smallPolymers (L * K') L) ν'
      (fun X ↦ extendFamily _ E X 0) q = chamberVacuumExtraction L k M K' ν' E :=
  vacuumCounterterm_eq_of_isChamberZeroCovariant hnM (by ring) L
    (isChamberZeroCovariant_of_mem_chamberSingleActivitySpace he hE) ν' q 0

/-! ### Linearity and the restriction to the zero second connection -/

/-- **The mass extraction is additive** ([RN1, prop:rg-scalar-counterterms]: "the complex linearity
of `m`"; `massCounterterm_add`, the extension by zero and `ExteriorAlgebra.map` being linear). -/
theorem chamberMassExtraction_add {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (ν' : ℝ) {D : Type*} [Zero D] {dom : Set D}
    (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberMassExtraction L k M K' ν' (𝓔₁ + 𝓔₂) =
      chamberMassExtraction L k M K' ν' 𝓔₁ + chamberMassExtraction L k M K' ν' 𝓔₂ := by
  have h := congrFun (congrFun (massCounterterm_add
    (cube := fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (ψ := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 0)
    (ψb := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 1) (𝒮 := smallPolymers (L * K') L) (ν := ν')
    (σ := polymerLiftSign (L ^ k * M) (L * K'))
    (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
      ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
        FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₁ X 0))
    (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
      ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
        FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₂ X 0)) 0)
    (Sum.inl 0)) (Sum.inl 0)
  rw [Matrix.add_apply] at h
  simp only [chamberMassExtraction, map_add, Pi.add_apply]
  exact h

/-- **The mass extraction is homogeneous**: `m(c 𝓔) = c m(𝓔)` (`massCounterterm_smul`). -/
theorem chamberMassExtraction_smul {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (ν' : ℝ) {D : Type*} [Zero D] {dom : Set D} (c : ℂ)
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberMassExtraction L k M K' ν' (c • 𝓔) = c * chamberMassExtraction L k M K' ν' 𝓔 := by
  have h := congrFun (congrFun (massCounterterm_smul
    (cube := fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (ψ := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 0)
    (ψb := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) 1) (𝒮 := smallPolymers (L * K') L) (ν := ν')
    (σ := polymerLiftSign (L ^ k * M) (L * K')) c
    (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
      ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
        FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔 X 0)) 0)
    (Sum.inl 0)) (Sum.inl 0)
  rw [Matrix.smul_apply, smul_eq_mul] at h
  simp only [chamberMassExtraction, map_smul, Pi.smul_apply]
  exact h

/-- **The mass extraction of a difference**: `m(𝓔₁ - 𝓔₂) = m(𝓔₁) - m(𝓔₂)` (the window estimate
`|m(E) - m(Ẽ)|` of eq:rg-counterterm-bounds is a bound on `m(E - Ẽ)`). -/
theorem chamberMassExtraction_sub {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (ν' : ℝ) {D : Type*} [Zero D] {dom : Set D}
    (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberMassExtraction L k M K' ν' (𝓔₁ - 𝓔₂) =
      chamberMassExtraction L k M K' ν' 𝓔₁ - chamberMassExtraction L k M K' ν' 𝓔₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ 𝓔₂, chamberMassExtraction_add, chamberMassExtraction_smul]
  ring

/-- **`m(0) = 0`** ([NL1, eq:rgfl-window-estimates] at `E = 0`). -/
theorem chamberMassExtraction_zero {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (ν' : ℝ) {D : Type*} [Zero D] (dom : Set D) :
    chamberMassExtraction L k M K' ν' (0 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) = 0 := by
  simpa using chamberMassExtraction_smul (L := L) (k := k) (M := M) (K' := K') ν' (0 : ℂ)
    (0 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))

/-- **The vacuum extraction is additive** (`vacuumCounterterm_add`). -/
theorem chamberVacuumExtraction_add {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))] (ν' : ℝ)
    {D : Type*} [Zero D] {dom : Set D}
    (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberVacuumExtraction L k M K' ν' (𝓔₁ + 𝓔₂) =
      chamberVacuumExtraction L k M K' ν' 𝓔₁ + chamberVacuumExtraction L k M K' ν' 𝓔₂ := by
  have h := vacuumCounterterm_add
    (cube := fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (𝒮 := smallPolymers (L * K') L) (ν := ν') (fun X ↦ extendFamily _ 𝓔₁ X 0)
    (fun X ↦ extendFamily _ 𝓔₂ X 0) 0
  simp only [chamberVacuumExtraction, map_add, Pi.add_apply]
  exact h

/-- **The vacuum extraction is homogeneous**: `ε_v(c 𝓔) = c ε_v(𝓔)` (`vacuumCounterterm_smul`). -/
theorem chamberVacuumExtraction_smul {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))] (ν' : ℝ)
    {D : Type*} [Zero D] {dom : Set D} (c : ℂ)
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberVacuumExtraction L k M K' ν' (c • 𝓔) = c * chamberVacuumExtraction L k M K' ν' 𝓔 := by
  have h := vacuumCounterterm_smul
    (cube := fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (𝒮 := smallPolymers (L * K') L) (ν := ν') c (fun X ↦ extendFamily _ 𝓔 X 0) 0
  simp only [chamberVacuumExtraction, map_smul, Pi.smul_apply]
  exact h

/-- **The vacuum extraction of a difference**: `ε_v(𝓔₁ - 𝓔₂) = ε_v(𝓔₁) - ε_v(𝓔₂)`. -/
theorem chamberVacuumExtraction_sub {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))] (ν' : ℝ)
    {D : Type*} [Zero D] {dom : Set D}
    (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberVacuumExtraction L k M K' ν' (𝓔₁ - 𝓔₂) =
      chamberVacuumExtraction L k M K' ν' 𝓔₁ - chamberVacuumExtraction L k M K' ν' 𝓔₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ 𝓔₂, chamberVacuumExtraction_add,
    chamberVacuumExtraction_smul]
  ring

/-- **`ε_v(0) = 0`** ([NL1, eq:rgfl-window-estimates] at `E = 0`). -/
theorem chamberVacuumExtraction_zero {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))] (ν' : ℝ)
    {D : Type*} [Zero D] (dom : Set D) :
    chamberVacuumExtraction L k M K' ν' (0 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) = 0 := by
  simpa using chamberVacuumExtraction_smul (L := L) (k := k) (M := M) (K' := K') ν' (0 : ℂ)
    (0 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))

/-- **The extractions see only the zero second connection** ([RN1, §2.2], QED3.tex 31a47c5
L8675: "restriction to `𝒞 = 0`"; [NL1, prop:rgnl-scaled-correction]: the one-connection
correction is formed from `(m, 𝓔|₀)`): for a product domain (`(𝒜, 0) ∈ dom → 𝒜 ∈ dom₁`, as for
`connectionDomain` and `gaugeDomain`), `m(𝓔|₀) = m(𝓔)` (`extendFamily_restrictZeroFamily`). -/
theorem chamberMassExtraction_restrictZeroFamily {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (ν' : ℝ) {D₁ D₂ : Type*} [Zero D₁] [Zero D₂]
    {dom : Set (D₁ × D₂)} {dom₁ : Set D₁} (hdom : ∀ A, (A, (0 : D₂)) ∈ dom → A ∈ dom₁)
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberMassExtraction L k M K' ν' (restrictZeroFamily dom dom₁ 𝓔) =
      chamberMassExtraction L k M K' ν' 𝓔 := by
  simp only [chamberMassExtraction, extendFamily_restrictZeroFamily 𝓔 hdom, Prod.mk_zero_zero]

/-- **The vacuum extraction sees only the zero second connection**: `ε_v(𝓔|₀) = ε_v(𝓔)` for a
product domain (`extendFamily_restrictZeroFamily`). -/
theorem chamberVacuumExtraction_restrictZeroFamily {L k M K' : ℕ} [NeZero L] [NeZero M]
    [NeZero K'] [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) {D₁ D₂ : Type*} [Zero D₁] [Zero D₂] {dom : Set (D₁ × D₂)} {dom₁ : Set D₁}
    (hdom : ∀ A, (A, (0 : D₂)) ∈ dom → A ∈ dom₁)
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberVacuumExtraction L k M K' ν' (restrictZeroFamily dom dom₁ 𝓔) =
      chamberVacuumExtraction L k M K' ν' 𝓔 := by
  simp only [chamberVacuumExtraction, extendFamily_restrictZeroFamily 𝓔 hdom, Prod.mk_zero_zero]

/-- **`E_k^#(m, 𝓔)` at the activity legs** (data; [NL1, eq:rgnl-log-activity], NLM1's
`E_k^#(m, 𝓔)`, QED3.tex 31a47c5 §RGNL): the connected logarithm of the fluctuation integral
`chamberFluctuationLogarithm` at the chamber data of
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber` (the
chamber Dirac matrices, `p = torusCast`, the unit blocks `torusBlockIndex (L^k)`, `Γ = γ₅`, the
frame `τ_f`, `τ_c` with coarse phases `e^{iqτ_c}`, FBM1's penalty data at mesh `L^{-k}`, the
charge conjugation `𝖢 = iγ₂` of the barred rows), at the incoming mass `m_k + m(𝓔)`
(`chamberMassExtraction`), the remainder of the extraction of the first-localization image of
`𝓔` and the local interaction, pulled back to the activity legs along `funLeft (lexMap Sum.inr)`.
The chain proves that the logarithm has no unit legs (`chamberFluctuationLogarithm_mem_supportAlg`),
so the extension by zero recovers it from this pull-back
(`ExteriorAlgebra.map_extendByZero_map_funLeft_of_mem_supportAlg`). -/
def chamberActivityLogarithm (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (X : Finset (Fin 3 → ZMod (L * K')))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) :
    ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2 → ℂ) :=
  map (LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
      (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
      (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
    (chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
      (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
      τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
      (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
      (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
      ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
      (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
        (polymerLiftSign (L ^ k * M) (L * K')) 0
        (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))))))
          (extendFamily _ 𝓔 X ζ)) X
        (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
      (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0)
      𝒳 bE p₀ wW wl 𝒴 Λp X
      (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))

/-- **The scaled correction `E_k^*(m, 𝓔)`** (data; [NL1, eq:rgnl-scaled-correction], QED3.tex
31a47c5 l.12509–12515): `E_k^*(Y; ζ) = ∑_{X ∈ 𝒳', X̄^L = Y} S_L E_k^#(X; ζ_L)`, the reblocking
(`reblockFamily`, classes `X ↦ X.image (torusCoarse L K')`) of `E_k^#` along RN1's leg map
`S_L` (`chamberLegScaling`, eq:rg-leg-scaling) after the restriction to the activity legs, at the
scaled connections `ζ_L = connectionScale L (L^k) (M K') ζ` (eq:rg-connection-scaling). It is
the term bounded by
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber`, at the
incoming mass `m_k + m(𝓔)`; equivalently the reblocking of `chamberActivityLogarithm` along `S_L`
(`chamberScaledCorrection_eq_reblockFamily`). -/
def chamberScaledCorrection (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    Finset (Fin 3 → ZMod K') →
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ) :=
  reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
    (chamberLegScaling
      (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
      (show L ^ k * M ≤ L * L ^ k * M by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
      LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
        (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
        (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
    (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
      chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
      (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
      τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
      (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
      (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
      ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
      (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
        (polymerLiftSign (L ^ k * M) (L * K')) 0
        (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))))))
          (extendFamily _ 𝓔 X ζ)) X
        (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
      (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0)
      𝒳 bE p₀ wW wl 𝒴 Λp X
      (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))

/-- **`E_k^*` is the reblocking of `E_k^#` at the activity legs**: `chamberScaledCorrection` is
`reblockFamily` along `S_L` of `chamberActivityLogarithm` (`ExteriorAlgebra.map_comp_map`). -/
theorem chamberScaledCorrection_eq_reblockFamily (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L]
    (α : ℝ) {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (M : ℕ) [NeZero M] (k K' : ℕ) [NeZero K'] (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔 =
      reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
        (chamberLegScaling
          (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
          (show L ^ k * M ≤ L * L ^ k * M by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
        (connectionScale L (L ^ k) (M * K'))
        (chamberActivityLogarithm w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp mₖ 𝓔) := by
  funext Y ζ
  simp only [chamberScaledCorrection, chamberActivityLogarithm, reblockFamily]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [← map_comp_map, AlgHom.comp_apply]


/-- **`E_k^*` at the periodic character** (`α_χ = 0`, `χ ≡ 1`): the seam connection of the zero
character vanishes, so `chamberScaledCorrection` at `α_χ = 0` is the reblocking of the periodic
`E_k^#` (the fermion objects read `e^{iq(𝒜+𝒞)}`). The source's fermions are antiperiodic
(QED3.tex 31a47c5 l.948–949); this form serves only the clauses still stated at `χ ≡ 1` (the
charge clauses, ChamberScaledCorrectionCharge; Divergences NLM1-8.1-M′ (m)). -/
theorem chamberScaledCorrection_zero_char (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ)
    {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m q : ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberScaledCorrection w ρ L α bE M k K' m q 0 ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔 =
    reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
      (chamberLegScaling
        (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
        (show L ^ k * M ≤ L * L ^ k * M by
          rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
        LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
          (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
          (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
      (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
        chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
        τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
        (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
        (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
        ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
        (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
          (polymerLiftSign (L ^ k * M) (L * K')) 0
          (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))))))
            (extendFamily _ 𝓔 X ζ)))
        (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L ^ k * M) (L * K') x.1)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0)
        𝒳 bE p₀ wW wl 𝒴 Λp X ζ)
 := by
  have h0 : (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) ↦
      ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K')))
        (0 : Set.powersetCard (Fin 3) 1 → ℝ) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) = 0 := by
    funext l
    simp
  simp only [chamberScaledCorrection, h0, sub_zero, add_zero, Prod.mk.eta]

/-- **[NL1, prop:rgnl-scaled-correction] for the map `E_k^*`: the norm clause and
eq:rgnl-coupling-Lipschitz** (reduction, NOT the source statement, for the reasons of
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber`: QED3.tex
31a47c5 l.12525–12544 also requires `E_k^* ∈ K_{k+1}^{x,ℂ}`, the real-data membership, `k = 0` and
the restriction to `𝒞 = 0`; Divergences NLM1-8.1-M′): that theorem's norm clause on
`Ball_k^x(4)` (l.12526–12530) and eq:rgnl-coupling-Lipschitz on `Ball_k^x(1)` (l.12533–12538),
stated for the data `chamberScaledCorrection` at the incoming mass `m_k + m(𝓔)`, at EVERY fermion
boundary character `α_χ`, in particular the source's antiperiodic `α_χ = π / e` (QED3.tex 31a47c5
l.948–949; `E_k^#` at `(𝒜 + A_χ, 𝒞)` with the remainder at `(𝒜' - A_χ, 𝒞')`). The chain's
existential mass extraction is `chamberMassExtraction`
(`chamberMassExtraction_eq_of_massCounterterm_eq`); the continuity, counterterm and no-unit-leg
clauses of the chain are not repeated. -/
theorem exists_chargeCeiling_activityNorm_chamberScaledCorrection_le
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k K' : ℕ} [NeZero K']
          (m : ℝ)
          (q : ℝ)
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
            (L * (M * K'))))]
          [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M
            * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      13 ≤ K' →
      1 ≤ k →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (Λc : ℝ),
      (∀ A v, nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift A v =
        τf A v + τc A (torusBlockIndex (L ^ k) (L * (M * K')) v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      2 * Λc ≤ 3 * (L * (L ^ k : ℕ)) →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      0 ≤ m →
      m ≤ 1 / (L ^ k : ℕ) →
      ∀ {θ₀ θ₁ : ℝ},
      ∀ {CT : ℝ},
      |q| = e →
      θ₀ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) →
      θ₁ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce (X : Set (Fin 3 → ZMod (L *
        K')))).Connected) →
      wW ≤ 7 →
      wl = legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 →
      reconstructionRowConstant L (1 - (L : ℝ)⁻¹) = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      p₀ ≤ e ^ (-ε / 4) →
      (∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
        connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold
        e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
          activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
            ×ₗ Fin 2 ↦
            activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
            (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
            (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔) ≤
            ENNReal.ofReal (e ^ (1 / 4 - 6 * ε))) ∧
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m₁ m₂ : ℂ)
        (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      𝓔₁ ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      𝓔₂ ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * K')) Set.univ 𝓔₁ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * K')) Set.univ 𝓔₂ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) →
      activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
            ×ₗ Fin 2 ↦
            activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
          (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' m₁ 𝓔₁ -
            chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' m₂ 𝓔₂) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) + (activityNorm
            (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd (size
            (L * K')) Set.univ (𝓔₁ - 𝓔₂)).toReal / e ^ (1 / 4 - 7 * ε))) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ, hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber w ρ hw
      hρ hw0 hw3 hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ,
    hev.mono fun M hM ↦ ?_⟩
  intro _ ε hε hε'
  refine (hM ε hε hε').elim fun ē hē ↦ ⟨ē, hē.1, fun e he heē ↦ ?_⟩
  intro k K' _ m q _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hk τf τc Λc hfr hτcr hτcb hΛcL 𝒴 h𝒴
    hm0 hm1 θ₀ θ₁ CT hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀
  have H := hē.2 e he heē m q ν' 𝒳 p₀ wW wl hwW hK' hk τf τc Λc hfr hτcr hτcb hΛcL h𝒴 hm0 hm1
    hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT hΛp h𝒳' hp₀
  refine ⟨fun αχ mₖ 𝓔 h𝓔 hn hm ↦ ?_, fun αχ m₁ m₂ 𝓔₁ 𝓔₂ h₁ h₂ hn₁ hn₂ hm₁ hm₂ ↦ ?_⟩
  · refine (H.2.2.1 αχ mₖ 𝓔 h𝓔 hn hm).elim fun m₀ hm₀ ↦ ?_
    have h0 := chamberMassExtraction_eq_of_massCounterterm_eq ν' 𝓔 hm₀.1
    subst h0
    exact hm₀.2.2
  · refine (H.2.2.2 αχ m₁ m₂ 𝓔₁ 𝓔₂ h₁ h₂ hn₁ hn₂ hm₁ hm₂).elim fun m₀₁ h ↦ h.elim fun m₀₂ h' ↦ ?_
    have h01 := chamberMassExtraction_eq_of_massCounterterm_eq ν' 𝓔₁ h'.1
    have h02 := chamberMassExtraction_eq_of_massCounterterm_eq ν' 𝓔₂ h'.2.1
    subst h01 h02
    exact h'.2.2

/-! ### The restriction of `E_k^*` to the zero second connection -/

/-- **The localized fluctuation activity reads the incoming activity only on the slice of its own
second connection** ([NL1, eq:rgnl-finite-activity]): `F(Y; 𝒜, 𝒞)` reads `𝓔` only at pairs
`(·, 𝒞)`: the first families shift the first connection by the photon field
(`𝓔(X; 𝒜 + Z, 𝒞) - 𝓔(X; 𝒜, 𝒞)`, `weakenedFirstFamily`) and the local terms read `𝓔(X; 𝒜, 𝒞)`. -/
theorem chamberFiniteActivity_congr_snd {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K]
    [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s] {γ : Fin 3 → Matrix s s ℂ}
    {w : Fin 4 → ℝ} {ρ : ℝ} {Bc : Type*} [DecidableEq Bc]
    {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N'))}
    {β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N'} {m : ℝ} {Γ : Matrix s s ℂ}
    {τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ)}
    {π : (Fin 3 → ZMod N') → Bc}
    {ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N') → ℂˣ}
    {q a b' α : ℝ} {ℓ₁ : ℕ} [NeZero ℓ₁]
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] {c' : ℝ} {V V' : Matrix s s ℂ}
    {bT μT hT ν' : ℝ} {m' : ℂ}
    {E E' : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    {𝒳 : Finset (Finset (Fin 3 → ZMod K))}
    {Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ}
    {ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)} {Y : Finset (Fin 3 → ZMod K)}
    (h : ∀ X x, E X (x, ζ.2) = E' X (x, ζ.2)) :
    chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 Zf ζ Y =
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E' y 𝒳 Zf
        ζ Y := by
  have hE : ∀ X, E X ζ = E' X ζ := fun X ↦ h X ζ.1
  have hw : ∀ i X σ, weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf ζ.1 ζ.2
      E y i X σ =
      weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf ζ.1 ζ.2 E' y i X σ := by
    intro i X σ
    fin_cases i <;> simp only [weakenedFirstFamily, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, h]
  simp only [chamberFiniteActivity, hw, hE]

/-- **`E_k^#` reads the incoming activity only on the slice of its own second connection**
([NL1, eq:rgnl-log-activity]): `E_k^#(X; 𝒜, 𝒞)` is the connected logarithm of the local terms
`F(Y; 𝒜, 𝒞)` at the same pair (`chamberFiniteActivity_congr_snd`). -/
theorem chamberFluctuationLogarithm_congr_snd {L k M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K]
    [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s] {γ : Fin 3 → Matrix s s ℂ}
    {w : Fin 4 → ℝ} {ρ : ℝ} {Bc : Type*} [DecidableEq Bc]
    {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K'))))}
    {β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))} {m : ℝ}
    {Γ : Matrix s s ℂ}
    {τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ)}
    {π : (Fin 3 → ZMod (L * (M * K'))) → Bc}
    {ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →
      (Fin 3 → ZMod (L * (M * K'))) → ℂˣ}
    {q a b' α : ℝ} {ℓ₁ : ℕ} [NeZero ℓ₁]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] {c' : ℝ} {V V' : Matrix s s ℂ}
    {bT μT hT ν' : ℝ} {m' : ℂ}
    {E E' : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)}
    {𝒳 : Finset (Finset (Fin 3 → ZMod K))} {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} {p₀ : ℝ} [Fact (0 < p₀)] {wW : ℝ}
    {wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ}
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    {𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))} {X : Finset (Fin 3 → ZMod K)}
    {ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (h : ∀ X x, E X (x, ζ.2) = E' X (x, ζ.2)) :
    chamberFluctuationLogarithm γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 b
        p₀ wW wl 𝒴 Λ X ζ =
      chamberFluctuationLogarithm γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E' y 𝒳
        b p₀ wW wl 𝒴 Λ X ζ := by
  have key : ∀ (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) Y,
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 Zf ζ Y =
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E' y 𝒳 Zf
        ζ Y :=
    fun _ _ ↦ chamberFiniteActivity_congr_snd h
  simp only [chamberFluctuationLogarithm, fluctuationActivity, key]

/-- **`E_k^*` at `𝒞 = 0` sees only the zero-connection slice of the incoming activity**
([NL1, prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12542–12543): two incoming families whose
extensions by zero agree on every pair `(𝒜, 0)` give the same `E_k^*(m, ·)(Y; 𝒜, 0)`. The
scaling keeps `𝒞 = 0` (`connectionScale_fst_zero`), `E_k^#` reads the remainder only on the slice of
its own second connection (`chamberFluctuationLogarithm_congr_snd`), and the extracted
coefficients and the mass `m(𝓔)` are read at the zero pair. -/
theorem chamberScaledCorrection_congr_zero (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ)
    {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom dom' : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (𝓔' : Finset (Fin 3 → ZMod (L * K')) → dom' →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (h : ∀ X A, extendFamily dom 𝓔 X (A, 0) = extendFamily dom' 𝓔' X (A, 0))
    (Y : Finset (Fin 3 → ZMod K'))
    (A : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔 Y (A, 0) =
      chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔' Y
        (A, 0) := by
  have h0 : ∀ X, extendFamily dom 𝓔 X 0 = extendFamily dom' 𝓔' X 0 := fun X ↦ h X 0
  have hm : chamberMassExtraction L k M K' ν' 𝓔 = chamberMassExtraction L k M K' ν' 𝓔' := by
    simp only [chamberMassExtraction, h0]
  have hζ : connectionScale L (L ^ k) (M * K') (A, 0) =
      ((connectionScale L (L ^ k) (M * K') (A, 0)).1, 0) :=
    connectionScale_fst_zero L (L ^ k) (M * K') (A, 0)
  simp only [chamberScaledCorrection, reblockFamily, hm]
  refine Finset.sum_congr rfl fun X _ ↦ congrArg _ ?_
  rw [hζ]
  exact chamberFluctuationLogarithm_congr_snd fun X x ↦ by simp only [remainderFamily, h, h0]

/-- **The one-connection correction formed from `(m, E)`** (data; [NL1,
prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12542–12543, "Restriction to `𝒞 = 0` gives the
one-connection correction formed from `(m, 𝓔|₀)`"): for a family `E` of one connection on `dom₁`
(e.g. `E ∈ K_k`, `chamberRealSingleActivitySpace`), `E_k^*` at `𝒞 = 0` of the pair family reading
`E` (extended by zero) in the first connection. By `chamberScaledCorrection_apply_zero_eq` it is the
restriction to `𝒞 = 0` of `E_k^*(m, 𝓔)` for every pair family `𝓔` on a product domain with
`𝓔|₀ = E`; its incoming mass is `m_k + m(E)` (`chamberMassExtraction_restrictFamily_fst`). -/
def chamberSingleScaledCorrection (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ)
    {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (E : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    Finset (Fin 3 → ZMod K') → (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ) :=
  fun Y A ↦ chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳'
    mₖ
    (restrictFamily Set.univ fun X
      (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
        extendFamily dom₁ E X ζ.1) Y (A, 0)

/-- **The mass extraction of the first-connection lift is the mass extraction of `E`**: the pair
family `(𝒜, 𝒞) ↦ E(𝒜)` of `chamberSingleScaledCorrection` has `m = m(E)` (both read the zero
connection). -/
theorem chamberMassExtraction_restrictFamily_fst {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (ν' : ℝ)
    {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (E : Finset (Fin 3 → ZMod (L * K')) → dom₁ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)) :
    chamberMassExtraction L k M K' ν' (restrictFamily Set.univ fun X
      (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
        extendFamily dom₁ E X ζ.1) = chamberMassExtraction L k M K' ν' E := by
  simp only [chamberMassExtraction, extendFamily_apply_of_mem _ (Set.mem_univ _), restrictFamily,
    Prod.fst_zero]

/-- **[NL1, prop:rgnl-scaled-correction], the restriction clause** (QED3.tex 31a47c5 l.12542–12543,
"Restriction to `𝒞 = 0` gives the one-connection correction formed from `(m, 𝓔|₀)`"), as an
identity of the carrier's maps: for a pair family `𝓔` on a product domain (`(𝒜, 0) ∈ dom →
𝒜 ∈ dom₁`, as for `connectionDomain` over `gaugeDomain`), `E_k^*(m, 𝓔)(Y; 𝒜, 0)` is the
one-connection correction of `𝓔|₀ = restrictZeroFamily dom dom₁ 𝓔` at `𝒜`. No hypothesis on the
data: it holds for every `𝓔`, at every level-`k+1` connection. -/
theorem chamberScaledCorrection_apply_zero_eq (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ)
    {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (hdom : ∀ A,
      (A, (0 : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))) ∈ dom →
        A ∈ dom₁)
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (Y : Finset (Fin 3 → ZMod K'))
    (A : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔 Y (A, 0) =
      chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
        (restrictZeroFamily dom dom₁ 𝓔) Y A :=
  chamberScaledCorrection_congr_zero w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔 _
    (fun X a ↦ by
      rw [extendFamily_apply_of_mem _ (Set.mem_univ _)]
      exact (extendFamily_restrictZeroFamily 𝓔 hdom X a).symm) Y A

/-- **Gauge covariance along a translation of the first connection** (home: `ActivityGauge`):
if `E` is gauge covariant on `dom`, so is `(𝒜, 𝒞) ↦ E(𝒜 + c, 𝒞)` on the translated domain. -/
theorem Extraction.IsGaugeCovariant.comp_add_fst {ι C G T : Type*} [AddCommGroup T]
    {e : ι → T} {q : ℝ} {sgn : G → ℤˣ} {site : G → T} {near : Finset C → Set (LatticeLink T ι)}
    {dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ))}
    {E : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsGaugeCovariant e q sgn site near dom E) (c : LatticeLink T ι → ℂ) :
    IsGaugeCovariant e q sgn site near {p | (p.1 + c, p.2) ∈ dom}
      fun X p ↦ E X (p.1 + c, p.2) := by
  intro X lam lam' p hp p₁ hp₁ h₁ h₂
  exact hE X lam lam' (p.1 + c, p.2) hp (p₁.1 + c, p₁.2) hp₁
    (fun l hl ↦ by simp only [Pi.add_apply, h₁ l hl]; ring) h₂

/-- `IsGaugeCovariant.comp_add_fst` for `(𝒜, 𝒞) ↦ E(𝒜 - c, 𝒞)`. -/
theorem Extraction.IsGaugeCovariant.comp_sub_fst {ι C G T : Type*} [AddCommGroup T]
    {e : ι → T} {q : ℝ} {sgn : G → ℤˣ} {site : G → T} {near : Finset C → Set (LatticeLink T ι)}
    {dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ))}
    {E : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsGaugeCovariant e q sgn site near dom E) (c : LatticeLink T ι → ℂ) :
    IsGaugeCovariant e q sgn site near {p | (p.1 - c, p.2) ∈ dom}
      fun X p ↦ E X (p.1 - c, p.2) := by
  intro X lam lam' p hp p₁ hp₁ h₁ h₂
  exact hE X lam lam' (p.1 - c, p.2) hp (p₁.1 - c, p₁.2) hp₁
    (fun l hl ↦ by simp only [Pi.sub_apply, h₁ l hl]; ring) h₂

/-! ### The gauge clause of `E_k^*` -/

/-- **The local gauge requirement of `E_k^*(m, 𝓔)`** ([NL1, prop:rgnl-scaled-correction], the
gauge clause of `E_k^* ∈ K_{k+1}^{x,ℂ}`, QED3.tex 31a47c5 l.12528 with the requirement l.8656–8664
at level `k+1`, at every fermion boundary character `α_χ`, in particular the source's antiperiodic
`α_χ = π / e`; reduction, NOT the source statement: the domain premises
`hcharge`, `hr₁`, `hZbox`, `hc` and the side constants `hR`, `hk`, `hodd` are premises here; they
hold below the chain's charge ceiling: `hr₁` by `contourRadii_le`, `hZbox` by
`exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation`, `hc` by
`eventually_mul_rpow_le` as in `…_le_connected`, the side constants at `M = L^{i+2}` by
`chamberLocality_conditions`). At the source frame `τ_f = τ_k`, `τ_c = τ(z', z)`
(`coarseTransportMap`), the charge `q = e` and the radius `R = L M`, for `𝓔 ∈ K_k^{x,ℂ}` the
scaled correction (at the incoming mass `m_k + m(𝓔)`) is gauge covariant at `e_{k+1} = L^{1/2} e`
on the bonds at distance at most one from its polymers (`nearLinks (L L^k)`), on the level-`k+1`
connection domain. This is the source's argument (l.12575–12585: "For gauges,
`Λ_L(c) = L^{1/2} Λ(c/L)` and `(dΛ)_L = dΛ_L` … prop:rgnl-symmetries therefore gives"): the gauge
identity eq:rgnl-gauge-symmetry of `E_k^#` on `R̃_k^- × 𝔛_k` at the chain's local interaction
`I(m_k + m(𝓔), 0)`
(`isGaugeCovariant_chamberFluctuationLogarithm_nearLinks_of_mem_splitGaugeDomain`; the remainder
of `𝓔` is covariant, `isGaugeCovariant_remainderFamily_of_mem_chamberActivitySpace`, and local,
`remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace`; the mass term is
gauge invariant, `map_gaugeSubst_localInteraction`, and local,
`localInteraction_zero_mem_supportAlg_isActivityLeg`), carried through the restriction to the
activity legs, `S_L` and the reblocking (`isGaugeCovariant_reblockFamily_chamberLegScaling_funLeft`)
by the domain inclusion eq:rg-scaled-domain-inclusion (`connectionScale_mem_splitGaugeDomain`). At
the character, `E_k^#` is the generic one at `(𝒜 + A_χ, 𝒞)` with the remainder read at
`(𝒜' - A_χ, 𝒞')`: gauge covariance is carried along both translations
(`IsGaugeCovariant.comp_sub_fst`, `IsGaugeCovariant.comp_add_fst`), and the domains are invariant
under `± A_χ` because the enlarged cubes do not wrap (`chamber_seam_noWrap`,
`add_seam_mem_splitGaugeDomain`, `sub_seam_mem_splitGaugeDomain`). -/
theorem isGaugeCovariant_chamberScaledCorrection_of_mem_chamberActivitySpace (w : Fin 4 → ℝ)
    (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ) {e ε θ κ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ ((L : ℝ) * M))
    (hL : Odd L) (hL3 : 3 ≤ L) (hK' : 13 ≤ K') (hR : 2 * (L * L ^ k) ≤ L ^ k * M)
    (hk : L * L ^ k ∣ L ^ k * M) (hodd : Odd (L ^ k * M / (L * L ^ k)))
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hθ : 0 ≤ θ)
    (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) (hr₁ : 1 ≤ contourRadius₁ e ε)
    (hZbox : ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) σ, (∀ c, σ c = 0 ∨ σ c = 1) → IsLocallyRegular (L ^ k) Set.univ θ
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE (fun c ↦ (z c : ℝ)) σ))
    (hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2)) :
    IsGaugeCovariant (Pi.single · 1) ((L : ℝ) ^ (1 / 2 : ℝ) * e) (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks (L * L ^ k) (cubeIndex (L * L ^ k * M) K'))
      (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
      (chamberScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ 𝓔) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL3
  have hsc := chamberScale_conditions (L := L) (M := M) hL3 NeZero.one_le hK'
  have hnw := chamber_seam_noWrap (L := L) (M := M) (K' := K') hL3 NeZero.one_le hK'
  set Sχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ := fun l ↦
    ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) with hSχ
  have hEk := isGaugeCovariant_chamberFluctuationLogarithm_nearLinks_of_mem_splitGaugeDomain
    (sc := L ^ k * M) (K := L * K') chamberGamma w ρ m chamberGammaFive e (1 / (L ^ k : ℕ))
    (blockPenaltyCoeff L k) α (L ^ k) hL (by ring) hR hk hk hodd (L : ℝ)⁻¹
    (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k)
    ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
    (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
    ((isGaugeCovariant_remainderFamily_of_mem_chamberActivitySpace h𝓔 (firstLegSite k)
      (fun _ ↦ rfl) (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1) (smallPolymers (L * K') L) ν'
      (polymerLiftSign (L ^ k * M) (L * K'))).comp_sub_fst Sχ)
    (fun _ ↦ subset_rfl)
    (fun X ζ ↦ remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace h𝓔 _ _ _ X
      _)
    (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0)
    (fun lam _ ↦ map_gaugeSubst_localInteraction (sgn := fun g ↦ barSign (ofLex g).2)
      (site := fun g ↦ firstLegSite k (ofLex g).1)
      (ψ := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ψb := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) Prod.fst
      (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) lam ν' _ (map_zero _))
    (fun X ↦ localInteraction_zero_mem_supportAlg_isActivityLeg _ _ X) 𝒳 bE p₀ wW wl 𝒴 Λp
    he he1 hε hcharge hr₁
    (fun p hp ↦ ⟨Extraction.sub_seam_mem_splitGaugeDomain hp.1 hnw αχ, hp.2⟩) hZbox
  exact isGaugeCovariant_reblockFamily_chamberLegScaling_funLeft (n := L ^ k) (Nu := M * K')
    (Nc := K') rfl (Nat.le_mul_of_pos_left _ (NeZero.pos L)) e α 𝒳'
    (fun ζ hζ ↦ by
      have h := connectionScale_mem_splitGaugeDomain (ι := Fin 3) (n := L ^ k) (N' := M * K')
        (M := M) hL1 he hε1 hθ (NeZero.pos M) (by positivity) hsc.1 hsc.2 hc hζ
      exact ⟨Extraction.add_seam_mem_splitGaugeDomain h.1 hnw αχ, h.2⟩)
    (fun g ↦ firstLegSite k (ofLex g).1) (fun _ ↦ rfl) (hEk.comp_add_fst Sχ)

/-- **The sum lift of a one-connection family is gauge covariant** (home:
`ChamberSingleActivitySpace`, after `IsGaugeCovariantSingle`): if `E` satisfies the
one-connection gauge requirement on `dom₁`, the pair family `(𝒜, 𝒞) ↦ E(𝒜 + 𝒞)` satisfies the
pair requirement on `{(𝒜, 𝒞) | 𝒜 + 𝒞 ∈ dom₁}`: a gauge `(λ, λ')` of the pair is the gauge
`λ + λ'` of the sum, and both requirements act by `G_{λ+λ'}`. -/
theorem Extraction.IsGaugeCovariantSingle.isGaugeCovariant_add {ι C G T : Type*}
    [AddCommGroup T] {e : ι → T} {q : ℝ} {sgn : G → ℤˣ} {site : G → T}
    {near : Finset C → Set (LatticeLink T ι)} {dom₁ : Set (LatticeLink T ι → ℂ)}
    {E : Finset C → (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsGaugeCovariantSingle e q sgn site near dom₁ E) :
    IsGaugeCovariant e q sgn site near {ζ | ζ.1 + ζ.2 ∈ dom₁} fun X ζ ↦ E X (ζ.1 + ζ.2) :=
  fun X lam lam' _ hp _ hp₁ h₁ h₂ ↦ hE X (lam + lam') _ hp _ hp₁ fun l hl ↦ by
    simp only [Pi.add_apply, h₁ l hl, h₂ l hl, map_add, Complex.ofReal_add]
    ring

/-- **The remainder of a one-connection chamber activity read along any map of the connections
has its legs admissible for its polymer** (one-connection form of
`remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace`; home:
`ChamberSubvolume`, after it): for `E ∈ K_k^ℂ` and any `f` from connection pairs to connections,
the remainder of `(X, ζ) ↦ E(X; f ζ)` (extended by zero off `R̃_k` and to the first-localization
generators) lies in the subalgebra of the activity legs admissible for `X`. -/
theorem remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberSingleActivitySpace
    {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero M] [NeZero K] {B₁ : Type*} [Fintype B₁]
    [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁)] {e ε α κ R₀ : ℝ}
    {E : Finset (Fin 3 → ZMod K) →
      gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace n N M K e ε α κ R₀)
    (f : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)
    (𝒮 : Finset (Finset (Fin 3 → ZMod K))) (ν : ℝ)
    (σs : Finset (Fin 3 → ZMod K) → ChamberSite (n * N) → ℂ) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)) :
    remainderFamily (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) 𝒮 ν σs 0
        (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ E X (f ζ))) X ζ ∈
      supportAlg ℂ (Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (n * N)) (n * M) K X ξ}) := by
  have hloc := (mem_chamberSingleActivitySpace_iff.1 hE).1.2.1
  have hF : map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
      ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
        FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ E X (f ζ)) ∈
      supportAlg ℂ (Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (n * N)) (n * M) K X ξ}) := by
    refine map_extendByZero_lexMap_mem_supportAlg_image Sum.inr_injective ?_
    by_cases h : f ζ ∈ gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)
    · rw [extendFamily_apply_of_mem _ h]
      exact mem_supportAlg_of_mem_adjoin_gen (hloc X ⟨f ζ, h⟩)
    · rw [extendFamily_apply_of_notMem _ h]
      exact zero_mem _
  exact remainder_mem_supportAlg_of_mem (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
    (ψ := ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
    (ψb := ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) (X := X)
    (A := Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (n * N)) (n * M) K X ξ})
    (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩) (fun a ha ↦ ⟨Sum.inl a, ha, rfl⟩) 𝒮 ν σs _ hF

/-- **The local gauge requirement of the one-connection correction `E_k^*(m, E)`** (at every
fermion boundary character `α_χ`, in particular the antiperiodic `α_χ = π / e`, as
`isGaugeCovariant_chamberScaledCorrection_of_mem_chamberActivitySpace`;
[NL1, prop:rgnl-scaled-correction] read on `K_k`, QED3.tex 31a47c5
l.12528, l.12619–12625 ("setting `𝒞 = 0` gives exactly the finite expressions, connected series
and scaled correction for the activity `𝓔|₀`, analytic in `A` alone"), the gauge requirement of
`K_{k+1}`, l.8673–8678 with
l.8656–8664: the second connection and its gauge function set to zero; reduction, NOT the source
statement: the domain premises are those of
`isGaugeCovariant_chamberScaledCorrection_of_mem_chamberActivitySpace`, Divergences
NLM1-8.1-M′). At the source frame, the charge `q = e` and the radius `R = L M`, for `E ∈ K_k^ℂ`
the one-connection correction `chamberSingleScaledCorrection` is gauge covariant at
`e_{k+1} = L^{1/2} e` on the bonds at distance at most one from its polymers, on `R̃_{k+1}`.
Proof: the correction is `E_k^*` at `𝒞 = 0` of the sum lift `(𝒜, 𝒞) ↦ E(𝒜 + 𝒞)`
(`chamberScaledCorrection_congr_zero`: both lifts read `E(𝒜)` at `𝒞 = 0`), which is pair gauge
covariant on `{𝒜 + 𝒞 ∈ R̃_k}` (`IsGaugeCovariantSingle.isGaugeCovariant_add`); the gauge identity
of `E_k^#` on `R̃_k^- × {0}` (`isGaugeCovariant_chamberFluctuationLogarithm_nearLinks`, the photon
shifts kept in `R̃_k` by `contourDomain_mem`) is carried through `S_L` and the reblocking
(`isGaugeCovariant_reblockFamily_chamberLegScaling_funLeft`, the scaling keeps `𝒞 = 0`,
`connectionScale_fst_zero`), and `λ' = 0` gives the one-connection requirement. -/
theorem isGaugeCovariantSingle_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace
    (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M]
    (k K' : ℕ) [NeZero K'] (m : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ) {e ε θ κ : ℝ}
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ ((L : ℝ) * M))
    (hL : Odd L) (hL3 : 3 ≤ L) (hK' : 13 ≤ K') (hR : 2 * (L * L ^ k) ≤ L ^ k * M)
    (hk : L * L ^ k ∣ L ^ k * M) (hodd : Odd (L ^ k * M / (L * L ^ k)))
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hθ : 0 ≤ θ)
    (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) (hr₁ : 1 ≤ contourRadius₁ e ε)
    (hZbox : ∀ (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) σ, (∀ c, σ c = 0 ∨ σ c = 1) → IsLocallyRegular (L ^ k) Set.univ θ
        (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE (fun c ↦ (z c : ℝ)) σ))
    (hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2)) :
    IsGaugeCovariantSingle (Pi.single · 1) ((L : ℝ) ^ (1 / 2 : ℝ) * e)
      (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1)
      (nearLinks (L * L ^ k) (cubeIndex (L * L ^ k * M) K'))
      (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
      (chamberSingleScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ E) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL3
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos L) _) he
  have hsc := chamberScale_conditions (L := L) (M := M) hL3 NeZero.one_le hK'
  have hnw := chamber_seam_noWrap (L := L) (M := M) (K' := K') hL3 NeZero.one_le hK'
  set Sχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ := fun l ↦
    ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) with hSχ
  have hext : extendFamily Set.univ (restrictFamily Set.univ fun X
      (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
        extendFamily _ E X (ζ.1 + ζ.2)) = fun X ζ ↦ extendFamily _ E X (ζ.1 + ζ.2) :=
    funext fun _ ↦ funext fun ζ ↦ extendFamily_apply_of_mem _ (Set.mem_univ ζ)
  have hG : IsGaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks (L ^ k) (cubeIndex (L ^ k * M) (L * K')))
      {ζ | ζ.1 + ζ.2 ∈ gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)}
      (extendFamily Set.univ (restrictFamily Set.univ fun X
        (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
          extendFamily _ E X (ζ.1 + ζ.2))) := by
    rw [hext]
    exact (mem_chamberSingleActivitySpace_iff.1 hE).2.1.isGaugeCovariant_add
  have hRem : IsGaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) (nearLinks (L ^ k) (cubeIndex (L ^ k * M) (L * K')))
      {ζ | ζ.1 + ζ.2 ∈ gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)}
      (remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0)
        (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
        (polymerLiftSign (L ^ k * M) (L * K')) 0
        (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))))))
          (extendFamily Set.univ (restrictFamily Set.univ fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily _ E X (ζ.1 + ζ.2)) X ζ))) :=
    (hG.map_extendByZero (lexMap_injective Sum.inr_injective) (fun _ ↦ rfl)
      fun _ ↦ rfl).remainderFamily Prod.fst (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) _ _ _ 0
  have hEk := isGaugeCovariant_chamberFluctuationLogarithm_nearLinks
    (sc := L ^ k * M) (K := L * K') chamberGamma w ρ m chamberGammaFive e (1 / (L ^ k : ℕ))
    (blockPenaltyCoeff L k) α (L ^ k) hL (by ring) hR hk hk hodd (L : ℝ)⁻¹
    (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k)
    ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
    (mₖ + chamberMassExtraction L k M K' ν' (restrictFamily Set.univ fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily _ E X (ζ.1 + ζ.2)))
    (hRem.comp_sub_fst Sχ)
    (fun _ ↦ subset_rfl)
    (fun X ζ ↦ by
      rw [hext]
      exact remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberSingleActivitySpace hE
        (fun ζ ↦ ζ.1 + ζ.2) _ ν' _ X _)
    (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
        cubeIndex (L ^ k * M) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + chamberMassExtraction L k M K' ν'
          (restrictFamily Set.univ fun X
            (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
              extendFamily _ E X (ζ.1 + ζ.2))) 0)
    (fun lam _ ↦ map_gaugeSubst_localInteraction (sgn := fun g ↦ barSign (ofLex g).2)
      (site := fun g ↦ firstLegSite k (ofLex g).1)
      (ψ := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0)
      (ψb := ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 1) Prod.fst
      (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩) lam ν' _ (map_zero _))
    (fun X ↦ localInteraction_zero_mem_supportAlg_isActivityLeg _ _ X) 𝒳 bE p₀ wW wl 𝒴 Λp
    (dom := splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
      ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
      ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ {0})
    (fun ζ hζ ↦ by
      obtain ⟨A, C⟩ := ζ
      obtain ⟨hA, hC⟩ := hζ
      have hC0 : C = 0 := hC
      subst hC0
      have h := (contourDomain_mem (t := 1) he he1 hε hcharge hA
        (zero_mem_differenceDomain_chamber he) (isLocallyRegular_zero (by positivity)
          (by positivity) (by positivity)) (by rw [norm_one]; exact hr₁)).1.1
      simp only [smul_zero, add_zero] at h
      have h' := Extraction.sub_seam_mem_splitGaugeDomain h hnw αχ
      change A - Sχ + 0 ∈ gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      rwa [add_zero])
    (fun ζ hζ z σ hσ ↦ by
      obtain ⟨A, C⟩ := ζ
      obtain ⟨hA, hC⟩ := hζ
      have hC0 : C = 0 := hC
      subst hC0
      have h := (contourDomain_mem (t := 1) he he1 hε hcharge hA
        (zero_mem_differenceDomain_chamber he) (hZbox z σ hσ)
        (by rw [norm_one]; exact hr₁)).1.1
      simp only [one_smul] at h
      have h' := Extraction.sub_seam_mem_splitGaugeDomain h hnw αχ
      change A + weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE (fun c ↦ (z c : ℝ)) σ -
        Sχ + 0 ∈ gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      rwa [add_zero])
  have hP : IsGaugeCovariant (Pi.single · 1) ((L : ℝ) ^ (1 / 2 : ℝ) * e)
      (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1)
      (nearLinks (L * L ^ k) (cubeIndex (L * L ^ k * M) K'))
      (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3) ×ˢ {0})
      (chamberScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ
        (restrictFamily Set.univ fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily _ E X (ζ.1 + ζ.2))) :=
    isGaugeCovariant_reblockFamily_chamberLegScaling_funLeft (n := L ^ k) (Nu := M * K')
      (Nc := K') rfl (Nat.le_mul_of_pos_left _ (NeZero.pos L)) e α 𝒳'
      (fun ζ hζ ↦ by
        obtain ⟨A, C⟩ := ζ
        obtain ⟨hA, hC⟩ := hζ
        have hC0 : C = 0 := hC
        subst hC0
        have h := connectionScale_mem_splitGaugeDomain (ι := Fin 3) (n := L ^ k) (N' := M * K')
          (M := M) hL1 he hε1 hθ (NeZero.pos M) (by positivity) hsc.1 hsc.2 hc
          (ζ := (A, 0)) ⟨hA, zero_mem_differenceDomain_chamber he'⟩
        exact ⟨Extraction.add_seam_mem_splitGaugeDomain h.1 hnw αχ,
          congrArg Prod.snd (connectionScale_fst_zero L (L ^ k) (M * K') (A, 0))⟩)
      (fun g ↦ firstLegSite k (ofLex g).1) (fun _ ↦ rfl) (hEk.comp_add_fst Sχ)
  have hcz : ∀ X B, chamberSingleScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
      (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
      (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ E X B =
      chamberScaledCorrection w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K'))) 𝒴 Λp 𝒳' mₖ
        (restrictFamily Set.univ fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily _ E X (ζ.1 + ζ.2)) X (B, 0) := fun X B ↦
    chamberScaledCorrection_congr_zero w ρ L α bE M k K' m e αχ ν' 𝒳 p₀ wW wl _ _ 𝒴 Λp 𝒳' mₖ _ _
      (fun Y a ↦ by
        rw [extendFamily_apply_of_mem _ (Set.mem_univ _),
          extendFamily_apply_of_mem _ (Set.mem_univ _)]
        simp only [restrictFamily, add_zero]) X B
  intro X lam A hA A₁ hA₁ h₁
  have key := hP X lam 0 (A, 0) ⟨hA, Set.mem_singleton _⟩ (A₁, 0) ⟨hA₁, Set.mem_singleton _⟩ h₁
    fun l _ ↦ by simp
  rw [add_zero] at key
  rw [hcz, hcz]
  exact key

/-! ### RN1's counterterm bounds on the one-connection space -/

/-- **The zero connection lies in `R̃_k`** for a positive charge (the first component of
`zero_mem_connectionDomain`). -/
theorem zero_mem_gaugeDomain_chamber {n N M : ℕ} {e ε R₀ θ : ℝ} (he : 0 < e) :
    (0 : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ∈
      gaugeDomain (ι := Fin 3) n N M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) :=
  (zero_mem_connectionDomain (ι := Fin 3) (n := n) (N := N) (M := M) (R := R₀) (θ := θ)
    (connectionThreshold_pos he 1) (connectionThreshold_pos he 2) (connectionThreshold_pos he 3)
    (Real.rpow_pos_of_pos he (-1 + 2 * ε)) (Real.rpow_pos_of_pos he (-1 + 3 * ε))).1

/-- **[RN1, prop:rg-scalar-counterterms, eq:rg-counterterm-bounds] on `K_k^ℂ`, the mass**
(QED3.tex 31a47c5 l.8851–8855 with l.8673–8674, the one-connection space): for `E ∈ K_k^ℂ` at a
positive charge, cube side `L^k M` odd, `2 (L + 2) ≤ L K'`, the chamber volume
`ν' 48 (L^k M)³ = M³` and `κ ≥ κ₀`, `|m(E)| ≤ K_pol M^{-3} e^{1/2} ‖E‖_k`
(`K_pol = count₀ = e^{κ₀}/36`; the norm is the Banach norm of `K_k`,
`norm_holomorphicActivitySpace`): `norm_le_of_massCounterterm_eq_smul_one` at the
first-localization image of `E` (`M(E) = m(E) 1`,
`massCounterterm_eq_chamberMassExtraction_smul_one_of_mem_chamberSingleActivitySpace`). -/
theorem norm_chamberMassExtraction_le_of_mem_chamberSingleActivitySpace {L k M K' : ℕ}
    [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] {e ε θ κ R₀ ν' : ℝ} (he : 0 < e) (hnM : Odd (L ^ k * M))
    (hK : 2 * (L + 2) ≤ L * K') (hν' : 0 ≤ ν') (hvol : ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3)
    (hκ : Polymer.decay₀ ≤ κ)
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀) :
    ‖chamberMassExtraction L k M K' ν' E‖ ≤ Polymer.count₀ / M ^ 3 * e ^ (1 / 2 : ℝ) *
      (activityNorm (fun g ↦ ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
        (ofLex g).1).toNNReal : ℝ)) κ (size (L * K')) Set.univ E).toReal := by
  have hw : ∀ g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_nonneg he.le _)
      (Real.rpow_nonneg he.le _) _)
  have hfin := (mem_chamberSingleActivitySpace_iff.1 hE).1.2.2.2.1
  simp only [hw] at hfin ⊢
  have hle := (activityNorm_legWeight_map_extendFamily_le (B₁ := Fin 3 → ZMod (L * (M * K')))
    (w₃ := 0 * e ^ (-1 / 4 : ℝ)) (by positivity) (Real.rpow_nonneg he.le _)
    (Real.rpow_nonneg he.le _) κ (size (L * K')) _ E).trans
    (ENNReal.ofReal_toReal hfin.ne).symm.le
  have key := norm_le_of_massCounterterm_eq_smul_one (s := Fin 2 ⊕ Fin 2)
    (by ring : L ^ k * M * (L * K') = L ^ k * (L * (M * K'))) he le_rfl hν' hvol
    (Nat.cast_pos.2 (NeZero.pos M)) hκ ENNReal.toReal_nonneg (𝒮 := smallPolymers (L * K') L)
    (fun X hX ↦ (mem_smallPolymers.1 hX).1) (polymerLiftSign (L ^ k * M) (L * K'))
    (norm_polymerLiftSign _ _) (zero_mem_gaugeDomain_chamber (n := L ^ k) (N := L * (M * K'))
      (M := M) (R₀ := R₀) (θ := θ) (ε := ε) he) hle 0
    (massCounterterm_eq_chamberMassExtraction_smul_one_of_mem_chamberSingleActivitySpace he hnM
      hK ν' hE 0)
  refine key.trans (le_of_eq ?_)
  have hsq : (e ^ (-1 / 4 : ℝ)) ^ 2 = (e ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_neg he.le]
    norm_num
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have := Real.rpow_pos_of_pos he (1 / 2 : ℝ)
  rw [hsq]
  field_simp

/-- **[RN1, prop:rg-scalar-counterterms, eq:rg-counterterm-bounds] on `K_k^ℂ`, the vacuum**
(QED3.tex 31a47c5 l.8851–8855): under the hypotheses of
`norm_chamberMassExtraction_le_of_mem_chamberSingleActivitySpace`,
`|ε_v(E)| ≤ K_pol M^{-3} ‖E‖_k` (`norm_vacuumCounterterm_le_count₀`, `Vol(X) ≥ M³`; the
counterterm is `ε_v(E)` at every cube,
`vacuumCounterterm_eq_chamberVacuumExtraction_of_mem_chamberSingleActivitySpace`). -/
theorem norm_chamberVacuumExtraction_le_of_mem_chamberSingleActivitySpace {L k M K' : ℕ}
    [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    {e ε θ κ R₀ ν' : ℝ} (he : 0 < e) (hnM : Odd (L ^ k * M)) (hν' : 0 ≤ ν')
    (hvol : ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3) (hκ : Polymer.decay₀ ≤ κ)
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀) :
    ‖chamberVacuumExtraction L k M K' ν' E‖ ≤ Polymer.count₀ / M ^ 3 *
      (activityNorm (fun g ↦ ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
        (ofLex g).1).toNNReal : ℝ)) κ (size (L * K')) Set.univ E).toReal := by
  have hw : ∀ g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_nonneg he.le _)
      (Real.rpow_nonneg he.le _) _)
  have hfin := (mem_chamberSingleActivitySpace_iff.1 hE).1.2.2.2.1
  simp only [hw] at hfin ⊢
  have hB : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
      (ofLex g).1) κ (size (L * K'))
      (gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) (extendFamily _ E) ≤
      ENNReal.ofReal (activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ))
        (e ^ (-1 / 4 + ε)) (ofLex g).1) κ (size (L * K')) Set.univ E).toReal := by
    rw [← activityNorm_restrictFamily (extendFamily _ E), restrictFamily_extendFamily,
      ENNReal.ofReal_toReal hfin.ne]
  have hM3 : (0 : ℝ) < (M : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos M)) 3
  rw [← vacuumCounterterm_eq_chamberVacuumExtraction_of_mem_chamberSingleActivitySpace he hnM ν'
    hE 0]
  refine (norm_vacuumCounterterm_le_count₀
    (cube := fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (fun g ↦ activityLegWeight_nonneg (Real.rpow_nonneg he.le _) (Real.rpow_nonneg he.le _) _)
    (𝒮 := smallPolymers (L * K') L) (fun X hX ↦ (mem_smallPolymers.1 hX).1)
    (fun X ↦ extendFamily _ E X 0) hM3
    (fun X hX ↦ le_polymerVolume_cubeIndex (by ring) hν' hvol
      (let ⟨x⟩ := (mem_smallPolymers.1 hX).1.nonempty; ⟨x.1, x.2⟩))
    (fun X _ ↦ (activityNorm_le_iff ENNReal.toReal_nonneg).1 hB X 0
      (zero_mem_gaugeDomain_chamber he)) ENNReal.toReal_nonneg hκ 0).trans (le_of_eq ?_)
  ring

/-- **The window identity `e^{1/2} = e^ε w^m / w^E`** (eq:rg-windows, `w^m = e^{3/4-8ε}`,
`w^E = e^{1/4-7ε}`; QED3.tex 31a47c5 l.13575–13577) as an inequality: for `a ≤ c` and `N ≥ 0`,
`a e^{1/2} N ≤ c e^ε w^m (N / w^E)`. -/
theorem mul_rpow_half_mul_le_window {e ε a c N : ℝ} (he : 0 < e) (hN : 0 ≤ N) (hc : a ≤ c) :
    a * e ^ (1 / 2 : ℝ) * N ≤ c * e ^ ε * e ^ (3 / 4 - 8 * ε) * (N / e ^ (1 / 4 - 7 * ε)) := by
  have hsplit : e ^ (1 / 2 : ℝ) = e ^ ε * e ^ (3 / 4 - 8 * ε) / e ^ (1 / 4 - 7 * ε) := by
    rw [← Real.rpow_add he, ← Real.rpow_sub he]
    congr 1
    ring
  have h1 := Real.rpow_pos_of_pos he ε
  have h2 := Real.rpow_pos_of_pos he (3 / 4 - 8 * ε)
  have h3 := Real.rpow_pos_of_pos he (1 / 4 - 7 * ε)
  have hx : 0 ≤ e ^ ε * e ^ (3 / 4 - 8 * ε) * (N / e ^ (1 / 4 - 7 * ε)) := by positivity
  calc a * e ^ (1 / 2 : ℝ) * N = a * (e ^ ε * e ^ (3 / 4 - 8 * ε) * (N / e ^ (1 / 4 - 7 * ε))) := by
        rw [hsplit]
        ring
    _ ≤ c * (e ^ ε * e ^ (3 / 4 - 8 * ε) * (N / e ^ (1 / 4 - 7 * ε))) :=
        mul_le_mul_of_nonneg_right hc hx
    _ = c * e ^ ε * e ^ (3 / 4 - 8 * ε) * (N / e ^ (1 / 4 - 7 * ε)) := by ring

/-- **The mass window of eq:rgfl-window-estimates on `K_k^ℂ`** (QED3.tex 31a47c5 l.13560–13577:
"`|m(E) - m(Ẽ)|/w_j^m ≤ c_fl e_j^ε d_E` … eq:rg-counterterm-bounds and `K_pol M^{-3} ≤ c_fl` give
the extraction bound because `e_j^{1/2} w_j^E / w_j^m = e_j^ε`"): for `E, Ẽ ∈ K_k^ℂ` and any `c`
with `K_pol M^{-3} ≤ c`, `|m(E) - m(Ẽ)| ≤ c e^ε w^m (‖E - Ẽ‖_k / w^E)`, `w^m = e^{3/4-8ε}`,
`w^E = e^{1/4-7ε}` (eq:rg-windows): `chamberMassExtraction_sub` and
`norm_chamberMassExtraction_le_of_mem_chamberSingleActivitySpace` at `E - Ẽ`. -/
theorem norm_chamberMassExtraction_sub_le_window {L k M K' : ℕ} [NeZero L] [NeZero M]
    [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] {e ε θ κ R₀ ν' c : ℝ} (he : 0 < e)
    (hnM : Odd (L ^ k * M)) (hK : 2 * (L + 2) ≤ L * K') (hν' : 0 ≤ ν')
    (hvol : ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3) (hκ : Polymer.decay₀ ≤ κ)
    (hc : Polymer.count₀ / M ^ 3 ≤ c)
    {E E' : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀)
    (hE' : E' ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀) :
    ‖chamberMassExtraction L k M K' ν' E - chamberMassExtraction L k M K' ν' E'‖ ≤
      c * e ^ ε * e ^ (3 / 4 - 8 * ε) *
        ((activityNorm (fun g ↦ ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
          (ofLex g).1).toNNReal : ℝ)) κ (size (L * K')) Set.univ (E - E')).toReal /
          e ^ (1 / 4 - 7 * ε)) := by
  rw [← chamberMassExtraction_sub]
  exact (norm_chamberMassExtraction_le_of_mem_chamberSingleActivitySpace he hnM hK hν' hvol hκ
    (sub_mem hE hE')).trans (mul_rpow_half_mul_le_window he ENNReal.toReal_nonneg hc)

/-! ### The chain on one connection: the `K_k` bounds of the one-connection correction -/

/-- **A family read at `𝒞 = 0` has at most the norm of the pair family** (the restriction to
`𝒞 = 0` has norm at most one, [RN1, §2.2], QED3.tex 31a47c5 l.8676–8678, "take the smaller
supremum in the norm"): if `(𝒜, 0) ∈ dom` for every `𝒜 ∈ dom₁`. -/
theorem activityNorm_apply_zero_le {C G D₁ D₂ : Type*} [Fintype G] [LinearOrder G] [Zero D₂]
    {w : G → ℝ} {κ : ℝ} {d : Finset C → ℝ} {dom₁ : Set D₁} {dom : Set (D₁ × D₂)}
    (hdom : ∀ A ∈ dom₁, (A, (0 : D₂)) ∈ dom)
    (F : Finset C → D₁ × D₂ → ExteriorAlgebra ℂ (G → ℂ)) :
    activityNorm w κ d dom₁ (fun Y A ↦ F Y (A, 0)) ≤ activityNorm w κ d dom F :=
  iSup_le fun X ↦ iSup_le fun A ↦ iSup_le fun hA ↦ le_activityNorm F X (hdom A hA)

/-- `activityNorm_apply_zero_le` for a difference of two families read at `𝒞 = 0`. -/
theorem activityNorm_sub_apply_zero_le {C G D₁ D₂ : Type*} [Fintype G] [LinearOrder G]
    [Zero D₂] {w : G → ℝ} {κ : ℝ} {d : Finset C → ℝ} {dom₁ : Set D₁} {dom : Set (D₁ × D₂)}
    (hdom : ∀ A ∈ dom₁, (A, (0 : D₂)) ∈ dom)
    (F F' : Finset C → D₁ × D₂ → ExteriorAlgebra ℂ (G → ℂ)) :
    activityNorm w κ d dom₁ ((fun Y A ↦ F Y (A, 0)) - fun Y A ↦ F' Y (A, 0)) ≤
      activityNorm w κ d dom (F - F') :=
  activityNorm_apply_zero_le hdom (F - F')

/-- **The first-connection lift has at most the norm of the one-connection family**: the pair
family `(𝒜, 𝒞) ↦ E(𝒜)` (extended by zero off `dom₁`, restricted to `dom`). -/
theorem activityNorm_restrictFamily_extendFamily_fst_le {C G D₁ D₂ : Type*} [Fintype G]
    [LinearOrder G] {w : G → ℝ} {κ : ℝ} {d : Finset C → ℝ} {dom : Set (D₁ × D₂)}
    {dom₁ : Set D₁} (E : Finset C → dom₁ → ExteriorAlgebra ℂ (G → ℂ)) :
    activityNorm w κ d Set.univ (restrictFamily dom fun X ζ ↦ extendFamily dom₁ E X ζ.1) ≤
      activityNorm w κ d Set.univ E := by
  refine iSup_le fun X ↦ iSup_le fun ζ ↦ iSup_le fun _ ↦ ?_
  change ENNReal.ofReal (Real.exp (κ * d X) * weightedCoeffNorm (Pi.basisFun ℂ G) w
    (extendFamily dom₁ E X ζ.1.1)) ≤ _
  by_cases hA : ζ.1.1 ∈ dom₁
  · rw [extendFamily_apply_of_mem _ hA]
    exact le_activityNorm E X (Set.mem_univ (⟨ζ.1.1, hA⟩ : dom₁))
  · rw [extendFamily_apply_of_notMem _ hA, ExteriorAlgebra.weightedCoeffNorm_zero, mul_zero,
      ENNReal.ofReal_zero]
    exact bot_le

/-- **The first-connection lift of `E ∈ K_k^ℂ` has the chain's per-activity premises** on the
level-`k` connection domain `R̃_k × 𝔛_k` (`0 ≤ α`, `e > 0`): it is analytic (the coefficients of
`E` are holomorphic on the open `R̃_k`, composed with `ζ ↦ ζ.1`), even (`E` is balanced), and
lattice covariant at the zero connection
(`isChamberZeroCovariant_of_mem_chamberSingleActivitySpace`; the lift reads `E(0)` at `ζ = 0`).
These are the premises of
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic`; the
pair gauge clause, which the lift lacks, is not among them. -/
theorem restrictFamily_extendFamily_fst_premises_of_mem_chamberSingleActivitySpace
    {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero M] [NeZero K]
    [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
    {e ε α κ R₀ : ℝ} (he : 0 < e) (hα : 0 ≤ α)
    {E : Finset (Fin 3 → ZMod K) →
      gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace n N M K e ε α κ R₀) :
    Extraction.IsAnalyticOn (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
      (extendFamily _ (restrictFamily (connectionDomain (ι := Fin 3) n N M R₀ α
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X ζ ↦ extendFamily _ E X ζ.1)) ∧
    (∀ X ζ, extendFamily _ (restrictFamily (connectionDomain (ι := Fin 3) n N M R₀ α
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X ζ ↦ extendFamily _ E X ζ.1) X ζ ∈
      CliffordAlgebra.even
        (0 : QuadraticForm ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))) ∧
    IsChamberZeroCovariant n N M K (fun X ↦ extendFamily _ (restrictFamily
      (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) fun X ζ ↦ extendFamily _ E X ζ.1) X 0) := by
  obtain ⟨⟨hA, -, -, -, -⟩, -, -, -, hB⟩ := mem_chamberSingleActivitySpace_iff.1 hE
  have hO := isOpen_connectionDomain (ι := Fin 3) (n := n) (N := N) (M := M) (R := R₀)
    (θ₁ := connectionThreshold e ε 1) (θ₂ := connectionThreshold e ε 2)
    (θ₃ := connectionThreshold e ε 3) (t₁ := e ^ (-1 + 2 * ε)) (t₂ := e ^ (-1 + 3 * ε)) hα
  have h0 : (0 : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)) ∈
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) :=
    zero_mem_connectionDomain n N (connectionThreshold_pos he 1) (connectionThreshold_pos he 2)
      (connectionThreshold_pos he 3) (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _)
  have h01 : ∀ a : Fin 2, ¬a = 0 ↔ a = 1 := by decide
  refine ⟨fun X S ↦ ?_, fun X ζ ↦ ?_, ?_⟩
  · refine ((hA X S).comp differentiableOn_fst fun ζ hζ ↦ ?_).congr fun ζ hζ ↦ ?_
    · have h : ζ ∈ interior (connectionDomain (ι := Fin 3) n N M R₀ α
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) := by
        rw [hO.interior_eq]
        exact hζ
      rw [connectionDomain, interior_prod_eq] at h
      exact h.1
    · simp only [Function.comp_apply]
      rw [extendFamily_apply_of_mem _ hζ]
      rfl
  · refine mem_even_of_repr_eq_zero fun T hT ↦ ?_
    by_cases hζ : ζ ∈ connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))
    · rw [extendFamily_apply_of_mem _ hζ]
      change (Pi.basisFun ℂ _).ExteriorAlgebra.repr (extendFamily _ E X ζ.1) T = 0
      by_cases hA' : ζ.1 ∈ gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      · rw [extendFamily_apply_of_mem _ hA']
        refine hB X ⟨ζ.1, hA'⟩ T fun h ↦ ?_
        have hc := Finset.card_filter_add_card_filter_not (s := T)
          (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (ofLex g).2 = 0)
        have hf : T.filter (fun g ↦ ¬(ofLex g).2 = 0) = T.filter (fun g ↦ (ofLex g).2 = 1) :=
          Finset.filter_congr fun g _ ↦ h01 _
        rw [hf, ← h] at hc
        exact Nat.not_even_iff_odd.2 hT ⟨_, hc.symm⟩
      · rw [extendFamily_apply_of_notMem _ hA', map_zero, Finsupp.zero_apply]
    · rw [extendFamily_apply_of_notMem _ hζ, map_zero, Finsupp.zero_apply]
  · have hz : (fun X ↦ extendFamily _ (restrictFamily
        (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε))) fun X ζ ↦ extendFamily _ E X ζ.1) X 0) =
        fun X ↦ extendFamily _ E X 0 :=
      funext fun _ ↦ extendFamily_apply_of_mem _ h0
    rw [hz]
    exact isChamberZeroCovariant_of_mem_chamberSingleActivitySpace he hE

/-- **[NL1, prop:rgnl-scaled-correction] on `K_k`: the norm and Lipschitz clauses of the
one-connection correction** (reduction, NOT the source statement, for the reasons of
`exists_chargeCeiling_activityNorm_chamberScaledCorrection_le`; Divergences NLM1-8.1-M′), at every
fermion boundary character `α_χ`, the source's antiperiodic `α_χ = π / e` included: for
`(m, E) ∈ Ball_k(4)`, `E ∈ K_k^ℂ` (`chamberSingleActivitySpace`, the space of the fixed point of
thm:rgfl-terminal-zero-pair, QED3.tex 31a47c5 l.13669–13698), `‖E_k^*(m, E)‖_{k+1} ≤ e^{1/4-6ε}` on
`R̃_{k+1}`, and eq:rgnl-coupling-Lipschitz on `Ball_k(1)` in the `K_k` norms. This is the source's
argument (l.12619–12625: "setting `𝒞 = 0` gives exactly the finite expressions, connected series
and scaled correction for the activity `𝓔|₀`, analytic in `A` alone"): the chain
(`…_le_analytic`) run on the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)`, which has the chain's
per-activity premises (`restrictFamily_extendFamily_fst_premises_of_mem_chamberSingleActivitySpace`)
and at most the norm of `E` (`activityNorm_restrictFamily_extendFamily_fst_le`), read at `𝒞 = 0`
(`chamberScaledCorrection_congr_zero`, `activityNorm_apply_zero_le`). No extension
`K_k → K_k^x` is used (the lift is not in `K_k^x`: its pair gauge clause fails). -/
theorem exists_chargeCeiling_activityNorm_chamberSingleScaledCorrection_le
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k K' : ℕ} [NeZero K']
          (m : ℝ)
          (q : ℝ)
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
            (L * (M * K'))))]
          [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M
            * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      13 ≤ K' →
      1 ≤ k →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (Λc : ℝ),
      (∀ A v, nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift A v =
        τf A v + τc A (torusBlockIndex (L ^ k) (L * (M * K')) v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      2 * Λc ≤ 3 * (L * (L ^ k : ℕ)) →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      0 ≤ m →
      m ≤ 1 / (L ^ k : ℕ) →
      ∀ {θ₀ θ₁ : ℝ},
      ∀ {CT : ℝ},
      |q| = e →
      θ₀ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) →
      θ₁ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce (X : Set (Fin 3 → ZMod (L *
        K')))).Connected) →
      wW ≤ 7 →
      wl = legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 →
      reconstructionRowConstant L (1 - (L : ℝ)⁻¹) = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      p₀ ≤ e ^ (-ε / 4) →
      (∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (mₖ : ℂ)
        (E : Finset (Fin 3 → ZMod (L * K')) → gaugeDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ E ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
          activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
            ×ₗ Fin 2 ↦
            activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
            (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
            (chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
              E) ≤
            ENNReal.ofReal (e ^ (1 / 4 - 6 * ε))) ∧
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m₁ m₂ : ℂ)
        (E₁ E₂ : Finset (Fin 3 → ZMod (L * K')) → gaugeDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      E₁ ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      E₂ ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * K')) Set.univ E₁ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * K')) Set.univ E₂ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) →
      activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
            ×ₗ Fin 2 ↦
            activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
          (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
          (chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' m₁ E₁
          -
            chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' m₂
              E₂) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) +
            (activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
              (ofLex g).1) κd (size (L * K')) Set.univ (E₁ - E₂)).toReal /
              e ^ (1 / 4 - 7 * ε))) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ, hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic w ρ
      hw hρ hw0 hw3 hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ,
    hev.mono fun M hM ↦ ?_⟩
  intro _ ε hε hε'
  refine (hM ε hε hε').elim fun ē hē ↦ ⟨ē, hē.1, fun e he heē ↦ ?_⟩
  intro k K' _ m q _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hk τf τc Λc hfr hτcr hτcb hΛcL 𝒴 h𝒴
    hm0 hm1 θ₀ θ₁ CT hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀
  have H := hē.2 e he heē m q ν' 𝒳 p₀ wW wl hwW hK' hk τf τc Λc hfr hτcr hτcb hΛcL h𝒴 hm0 hm1
    hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT hΛp h𝒳' hp₀
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) he
  have hdom : ∀ A ∈ gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3),
      (A, (0 : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)) ∈
        connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) :=
    fun A hA ↦ ⟨hA, zero_mem_differenceDomain_chamber he'⟩
  have hsingle : ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (mₖ : ℂ) (E : Finset (Fin 3 → ZMod (L *
  K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)),
      chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ E =
        fun Y A ↦ chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
          (restrictFamily (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
            ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
            (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X
            (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
            extendFamily _ E X ζ.1) Y (A, 0) := fun αχ mₖ E ↦ funext fun Y ↦ funext fun A ↦
    chamberScaledCorrection_congr_zero w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ
      _ _ (fun X A ↦ by
        rw [extendFamily_apply_of_mem _ (Set.mem_univ _)]
        by_cases hA : A ∈ gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
            (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        · rw [extendFamily_apply_of_mem _ (show (A, 0) ∈ connectionDomain (ι := Fin 3) (L ^ k)
            (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1)
            (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
            (e ^ (-1 + 3 * ε)) from ⟨hA, zero_mem_differenceDomain_chamber he⟩)]
          rfl
        · rw [extendFamily_apply_of_notMem _ (show (A, 0) ∉ connectionDomain (ι := Fin 3) (L ^ k)
            (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1)
            (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
            (e ^ (-1 + 3 * ε)) from fun h ↦ hA h.1)]
          exact extendFamily_apply_of_notMem _ hA) Y A
  refine ⟨fun αχ mₖ E hE hn hm ↦ ?_, fun αχ m₁ m₂ E₁ E₂ h₁ h₂ hn₁ hn₂ hm₁ hm₂ ↦ ?_⟩
  · obtain ⟨hAn, hEv, hZc⟩ :=
      restrictFamily_extendFamily_fst_premises_of_mem_chamberSingleActivitySpace he hθ0 hE
    refine (H.2.2.1 αχ mₖ _ hAn hEv hZc ((activityNorm_restrictFamily_extendFamily_fst_le E).trans
    hn)
      hm).elim fun m₀ hm₀ ↦ ?_
    have h0 := chamberMassExtraction_eq_of_massCounterterm_eq ν' _ hm₀.1
    subst h0
    rw [hsingle]
    exact (activityNorm_apply_zero_le hdom _).trans hm₀.2.2
  · obtain ⟨hAn₁, hEv₁, hZc₁⟩ :=
      restrictFamily_extendFamily_fst_premises_of_mem_chamberSingleActivitySpace he hθ0 h₁
    obtain ⟨hAn₂, hEv₂, hZc₂⟩ :=
      restrictFamily_extendFamily_fst_premises_of_mem_chamberSingleActivitySpace he hθ0 h₂
    refine (H.2.2.2 αχ m₁ m₂ _ _ hAn₁ hEv₁ hZc₁ hAn₂ hEv₂ hZc₂
      ((activityNorm_restrictFamily_extendFamily_fst_le E₁).trans hn₁)
      ((activityNorm_restrictFamily_extendFamily_fst_le E₂).trans hn₂) hm₁ hm₂).elim
      fun m₀₁ h ↦ h.elim fun m₀₂ h' ↦ ?_
    have h01 := chamberMassExtraction_eq_of_massCounterterm_eq ν' _ h'.1
    have h02 := chamberMassExtraction_eq_of_massCounterterm_eq ν' _ h'.2.1
    subst h01 h02
    have hfin : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
        (ofLex g).1) κd (size (L * K')) Set.univ (E₁ - E₂) < ⊤ := by
      rw [sub_eq_add_neg]
      refine (activityNorm_add_le (fun g ↦ activityLegWeight_nonneg (Real.rpow_nonneg he.le _)
        (Real.rpow_nonneg he.le _) _) _ _).trans_lt ?_
      rw [activityNorm_neg]
      exact ENNReal.add_lt_top.2 ⟨hn₁.trans_lt ENNReal.ofReal_lt_top,
        hn₂.trans_lt ENNReal.ofReal_lt_top⟩
    have hle := activityNorm_restrictFamily_extendFamily_fst_le
      (w := fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
      (κ := κd) (d := size (L * K')) (dom := connectionDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (E₁ - E₂)
    have hsub : (restrictFamily (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
          extendFamily _ E₁ X ζ.1) -
        (restrictFamily (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
          extendFamily _ E₂ X ζ.1) =
        restrictFamily (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
          extendFamily _ (E₁ - E₂) X ζ.1 :=
      funext fun _ ↦ funext fun _ ↦ by simp only [restrictFamily, Pi.sub_apply, map_sub]
    rw [hsingle, hsingle]
    refine (activityNorm_sub_apply_zero_le hdom _ _).trans (h'.2.2.trans ?_)
    rw [hsub]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin.ne hle) (Real.rpow_nonneg he.le _)))
      (Real.rpow_nonneg he.le _))

/-! ### Reality of RN1's extractions on `K_k` -/

/-- **RN1's reality matrix in block form**: `ϰ = γ₅ (i γ₁) = [[0, -i σ₂], [i σ₂, 0]]` (the matrix of
the reality map of `K_k^x` and `K_k`, `chamberRealActivitySpace`, `chamberRealSingleActivitySpace`;
RN1's `ϰ = σ₂ ⊗ σ₂`). -/
theorem chamberGammaFive_mul_smul_chamberGamma_one_eq_fromBlocks :
    chamberGammaFive * (Complex.I • chamberGamma 1) =
      Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1) 0 := by
  simp only [chamberGammaFive, chamberGamma, Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply]
  congr 1 <;> simp [neg_smul, smul_neg]

/-- **Two monomial matrices of one permutation with entries of square one are inverse**:
`A_{γβ} = [π β = γ] c_β`, `B_{β'γ'} = [π β' = γ'] c_{β'}` and `c_β² = 1` give `A B = 1` (the
premise `hAB` of `im_eq_zero_of_massCounterterm_eq_smul_one`). -/
theorem of_ite_mul_of_ite_eq_one {s : Type*} [Fintype s] [DecidableEq s] (π : s ≃ s)
    (c : s → ℂ) (hc : ∀ β, c β * c β = 1) :
    Matrix.of (fun γ β ↦ if π β = γ then c β else 0) *
      Matrix.of (fun β' γ' ↦ if π β' = γ' then c β' else 0) = 1 := by
  ext γ γ'
  rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm γ) (fun β _ hβ ↦ by
    simp [Matrix.of_apply, show π β ≠ γ from fun h ↦ hβ (by rw [← h, π.symm_apply_apply])])
    (by simp)]
  by_cases h : γ = γ'
  · subst h
    simp [Matrix.of_apply, hc]
  · simp [Matrix.of_apply, Matrix.one_apply_ne h, h]

/-- The spin entries of RN1's reality matrix have square one (`ϰ` has entries `±1` on the graph
of its permutation, `fromBlocks_zero_smul_pauli_one_eq_zero`). -/
theorem star_fromBlocks_pauli_mul_self (β : Fin 2 ⊕ Fin 2) :
    star (Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1) 0 β
        (((Equiv.sumComm (Fin 2) (Fin 2)).trans
          (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1))) β)) *
      star (Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1) 0 β
        (((Equiv.sumComm (Fin 2) (Fin 2)).trans
          (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1))) β)) = 1 := by
  rcases β with i | i <;> fin_cases i <;> simp [Matrix.pauli]

/-- **RN1's vacuum extraction is real on `K_k`** ([RN1, prop:rg-scalar-counterterms]: "Both `m`
and `ε_v` are real on `K_k^x`", QED3.tex 31a47c5 l.8849–8850, on the one-connection space
l.8673–8678): if `E` satisfies the reality requirement of `K_k`
(`chamberRealSingleActivitySpace`: `𝐊 E(X; -𝒜̄) = E(X; 𝒜)` for `𝐊 = conj ∘ map (chamberReality ϰ)`)
and `e > 0`, then `ε_v(E)` is real (`im_vacuumCounterterm_eq_zero` at the zero connection). -/
theorem im_chamberVacuumExtraction_eq_zero_of_isRealFamily {L k M K' : ℕ} [NeZero L]
    [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    {e ε θ R₀ : ℝ} (he : 0 < e) (ν' : ℝ)
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hr : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
      (gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) (extendFamily _ E)) :
    (chamberVacuumExtraction L k M K' ν' E).im = 0 := by
  rw [chamberGammaFive_mul_smul_chamberGamma_one_eq_fromBlocks,
    chamberReality_eq_monomialSubst _ (fromBlocks_zero_smul_pauli_one_eq_zero _ _)] at hr
  unfold chamberVacuumExtraction
  exact im_vacuumCounterterm_eq_zero _ _ ν' _
    (fun X _ ↦ hr.zero (zero_mem_gaugeDomain_chamber he) X) 0

/-- **RN1's mass extraction is real on `K_k`** ([RN1, prop:rg-scalar-counterterms], QED3.tex
31a47c5 l.8849–8850, on the one-connection space): for `E ∈ K_k^ℂ` satisfying the reality
requirement of `K_k`, `e > 0`, cube side `L^k M` odd and `2 (L + 2) ≤ L K'`, `m(E)` is real: the
counterterm of the activity generators is `m 1`
(`exists_massCounterterm_eq_smul_one_of_isChamberZeroCovariant`), `m = m(E)`
(`massCounterterm_map_eq_of_single`), and the monomial reality map with `ϰ² = 1`
(`of_ite_mul_of_ite_eq_one`) and the real lift signs make `m` real
(`im_eq_zero_of_massCounterterm_eq_smul_one`). -/
theorem im_chamberMassExtraction_eq_zero_of_isRealFamily {L k M K' : ℕ} [NeZero L] [NeZero M]
    [NeZero K'] [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] {e ε θ κ R₀ : ℝ} (he : 0 < e) (hnM : Odd (L ^ k * M))
    (hK : 2 * (L + 2) ≤ L * K') (ν' : ℝ)
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀)
    (hr : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
      (gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) (extendFamily _ E)) :
    (chamberMassExtraction L k M K' ν' E).im = 0 := by
  obtain ⟨m, hm⟩ := exists_massCounterterm_eq_smul_one_of_isChamberZeroCovariant hnM
    (by ring : M * (L * K') = L * (M * K')) hK
    (isChamberZeroCovariant_of_mem_chamberSingleActivitySpace he hE) ν'
  have hg : Function.Injective (lexMap (Sum.inr :
      ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
        FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))))) :=
    lexMap_injective Sum.inr_injective
  rw [chamberMassExtraction_eq_of_massCounterterm_eq ν' E fun q ↦
    (massCounterterm_map_eq_of_single hg (fun i ↦ extendByZero_single hg i 1)
      (ψ := fun a ↦ (toLex (Sum.inl a, 0) :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (ψb := fun a ↦ toLex (Sum.inl a, 1)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun a b h ↦ by simpa using congrArg (fun j ↦ (ofLex j).2) h) _ ν' _
      (fun X ↦ extendFamily _ E X 0) q).trans (hm q)]
  rw [chamberGammaFive_mul_smul_chamberGamma_one_eq_fromBlocks,
    chamberReality_eq_monomialSubst _ (fromBlocks_zero_smul_pauli_one_eq_zero _ _)] at hr
  refine im_eq_zero_of_massCounterterm_eq_smul_one
    (cube := fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (ψ := fun a ↦ (toLex (Sum.inl a, 0) :
      ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
    (ψb := fun a ↦ toLex (Sum.inl a, 1))
    (fun a b h ↦ by simpa using congrArg (fun j ↦ (ofLex j).2) h) _ _
    ((Equiv.sumComm (Fin 2) (Fin 2)).trans (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1)))
    ((Equiv.sumComm (Fin 2) (Fin 2)).trans (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1)))
    _ _ ?_ ?_ ?_ ?_ (of_ite_mul_of_ite_eq_one _ _ star_fromBlocks_pauli_mul_self) ν'
    (polymerLiftSign (L ^ k * M) (L * K')) _
    (fun X _ ↦ hr.zero (zero_mem_gaugeDomain_chamber he) X)
    (fun X x ↦ by
      rcases mul_self_eq_one_iff.1 (polymerLiftSign_mul_self (L ^ k * M) (L * K') X x) with
        h | h <;> simp [h])
    (hm 0)
  all_goals intro _ _; rfl

end ScaledCorrectionMap

end AbelianGauge
