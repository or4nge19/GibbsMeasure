/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepGauge

/-!
# The connection domain at the step data and the change of variables on the box

The domain clause of the change of variables of the step (QED3.tex 31a47c5 l.10593–10612): "All
connection arguments in the step belong to their required domains. … `prop:photon-domain-
preservation` gives `A_k(ζ) ∈ Dom_k` for every `ζ ∈ Box_k`. The real-gauge identity yields
`H_k^ph A_k(ζ) = 𝒜 + 𝒵(ζ) - dω_k`. Since `¼R̃_k` is invariant under real gauges, `𝒜 + 𝒵(ζ)` also
lies in this domain. Thus both connection pairs … lie in `R̃_k × 𝔛_k`." The activity `𝓔` is a
family on `R̃_k × 𝔛_k` (`connectionDomain`) read through its zero extension, so its gauge
covariance relates the two photon connections `𝒜 + 𝒵(ζ) - dω_k` and `𝒜 + 𝒵(ζ)` only when both
pairs lie in the domain.

* `LatticeGauge.Abelian.IsSplitGaugeRegular.add_gradient`,
  `AbelianGauge.Extraction.sub_gradient_mem_splitGaugeDomain`: `R̃_k` (and `¼R̃_k`, and `R̃_k^-`)
  is invariant under real gauges.
* `AbelianGauge.mem_connectionDomain_chamberBlockField`: if `A_k(ζ) ∈ Dom_k` and `𝒞 ∈ 𝔛_k`, both
  `(H_k^ph A_k(ζ), 𝒞)` and `(𝒜 + 𝒵(ζ), 𝒞)` lie in `R̃_k × 𝔛_k`.
* `AbelianGauge.connectionScale_snd_mem_differenceDomain`: `𝒞 = 𝒞'_L ∈ 𝔛_k` for `𝒞' ∈ 𝔛_{k+1}`
  at the charge `L^{1/2} e_k` (eq:rg-scaled-domain-inclusion, `connectionScale_mem`).
* `AbelianGauge.stepTransform_chamberInputDensity_eq_blockTransform_of_box`: the change of
  variables of the step (`stepTransform_chamberInputDensity_eq_blockTransform`) with the gauge
  identity `hV` asked only on the box.
* `AbelianGauge.stepTransform_chamberInputDensity_eq_blockTransform_of_mem_chamberPhotonDomain`:
  the change of variables of the step (step A2 of the route) for the zero extension of a family on
  `R̃_k × 𝔛_k` that is gauge covariant there (the gauge clause of `chamberActivitySpace`).
  REDUCTION on the one-step domain preservation `hP`: `A_k(ζ) ∈ Dom_k` for every `ζ ∈ Box_k`
  (prop:photon-domain-preservation, eq:photon-domain-preserved-one-step l.6264–6270, not yet a
  theorem of the carrier; its other inputs are proved here).

## References

* QED3.tex 31a47c5: l.10560–10612 (the step data and their domains), prop:photon-domain-
  preservation l.6254–6270, prop:rg-step-density-identity l.10707–10770, proof l.10780–10798.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N M : ℕ} {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ}

/-- **The split gauge domain is invariant under real gauge transformations** (closed bounds;
`IsLocallyGaugeRegular.add_gradient` with separate global and local bounds): `B₀ ↦ B₀ + ∇ω`,
`ν ↦ ν + ω`. -/
theorem IsSplitGaugeRegular.add_gradient {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (h : IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ B) (ω : (ι → ZMod (n * N)) → ℝ) :
    IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃
      (B + fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) := by
  obtain ⟨B₀, B₁, hB, hre, h₁, h₀⟩ := h
  refine ⟨B₀ + fun l ↦ (gradient (Pi.single · 1) ω l : ℂ), B₁, ?_, fun l ↦ ?_, h₁,
    fun z₀ ↦ ?_⟩
  · rw [hB]; abel
  · simp [hre l]
  · obtain ⟨ν, hν⟩ := h₀ z₀
    refine ⟨ν + ω, ?_⟩
    have e : (fun l ↦ (B₀ + fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) l -
        (gradient (Pi.single · 1) (ν + ω) l : ℂ)) =
        fun l ↦ B₀ l - (gradient (Pi.single · 1) ν l : ℂ) := by
      funext l
      simp only [Pi.add_apply, map_add]
      push_cast
      ring
    rw [e]
    exact hν

end LatticeGauge.Abelian

namespace AbelianGauge.Extraction

open LatticeGauge LatticeGauge.Abelian

/-- **`R̃_k` is invariant under real gauges** (QED3.tex 31a47c5 l.10603–10605: "`¼R̃_k` is
invariant under real gauges"; the split domain with strict bounds, so also `R̃_k`, `¼R̃_k` and
`R̃_k^-`): `B ∈ R̃_k ⇒ B - ∇ω ∈ R̃_k` for every real `ω`. -/
theorem sub_gradient_mem_splitGaugeDomain {ι : Type*} [Fintype ι] [LinearOrder ι] {n N M : ℕ}
    {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ} {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (h : B ∈ splitGaugeDomain n N M R θ t₁ t₂ t₃ u₁ u₂ u₃) (ω : (ι → ZMod (n * N)) → ℝ) :
    (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) ∈
      splitGaugeDomain n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ := by
  obtain ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hB⟩ := h
  have e : (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) =
      B + fun l ↦ (gradient (Pi.single · 1) (-ω) l : ℂ) := by
    funext l
    simp only [Pi.sub_apply, Pi.add_apply, map_neg, Pi.neg_apply]
    push_cast
    ring
  rw [e]
  exact ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hB.add_gradient (-ω)⟩

end AbelianGauge.Extraction

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

section StepDomain

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]

/-- **Both connection pairs of the step lie in `R̃_k × 𝔛_k`** (QED3.tex 31a47c5 l.10593–10606),
given `A_k(ζ) ∈ Dom_k` and `𝒞 ∈ 𝔛_k`: `(H_k^ph A_k(ζ), 𝒞)` (`¼R̃_k ⊆ R̃_k`) and
`(𝒜 + 𝒵(ζ), 𝒞)`, `𝒜 = L^{1/2} H_{k+1}^ph A'`, `𝒵(ζ) = H_k^ph Sq_k ζ` (the real-gauge identity
`H_k^ph A_k(ζ) = 𝒜 + 𝒵(ζ) - ∇ω_k` and the gauge invariance of `R̃_k`), at every cube side `M`,
Hölder exponent `α` and charge `q > 0`. -/
theorem mem_connectionDomain_chamberBlockField (M : ℕ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (h : L ^ k * (L * N) = L ^ (k + 1) * N) {q : ℝ} (hq : 0 < q) (ε α : ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (ζ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ)
    (C : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (hA : chamberBlockField L N k bE A' ζ ∈ chamberPhotonDomain L k (L * N) (L ^ k) rfl M q ε α)
    (hC : C ∈ differenceDomain (ι := Fin 3) (L ^ k) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε))) :
    (chamberPhotonField L k (L * N) rfl (chamberBlockField L N k bE A' ζ), C) ∈
        connectionDomain (ι := Fin 3) (L ^ k) (L * N) M ((L : ℝ) * M) α
          (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
          (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) ∧
      ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
          chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ), C) ∈
        connectionDomain (ι := Fin 3) (L ^ k) (L * N) M ((L : ℝ) * M) α
          (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
          (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) := by
  have hle : ∀ i : ℕ, connectionThreshold q ε i / 4 ≤ connectionThreshold q ε i := fun i ↦ by
    have := connectionThreshold_pos (ε := ε) hq i
    linarith
  have h1 : chamberPhotonField L k (L * N) rfl (chamberBlockField L N k bE A' ζ) ∈
      gaugeDomain (ι := Fin 3) (L ^ k) (L * N) M ((L : ℝ) * M) α (connectionThreshold q ε 1)
        (connectionThreshold q ε 2) (connectionThreshold q ε 3) :=
    splitGaugeDomain_mono (hle 1) (hle 2) (hle 3) (hle 1) (hle 2) (hle 3) hA
  refine ⟨⟨h1, hC⟩, ⟨?_, hC⟩⟩
  have h2 := sub_gradient_mem_splitGaugeDomain h1
    (-(siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A')))
  convert h2 using 1
  rw [chamberPhotonField_chamberBlockField_eq_sub_gradient L N k bE rfl h A' ζ]
  funext l
  simp only [Pi.sub_apply, Pi.add_apply, map_neg, Pi.neg_apply]
  push_cast
  ring

/-- **`𝒞 = 𝒞'_L ∈ 𝔛_k`** (QED3.tex 31a47c5 l.10598–10599, "scaling gives … `𝒞 ∈ 𝔛_k`";
eq:rg-scaled-domain-inclusion, `connectionScale_mem`): for `𝒞' ∈ 𝔛_{k+1}` at the charge
`L^{1/2} q` and any photon connection `P` of `R̃_{k+1}`, the scaled second connection lies in
`𝔛_k` at the charge `q`, under the side conditions of `connectionScale_mem`. -/
theorem connectionScale_snd_mem_differenceDomain {M : ℕ} (hM : 0 < M) {q ε α : ℝ} (hq : 0 < q)
    (hε : ε ≤ 1) (hα : 0 ≤ α)
    (hR : ((M / 2 : ℕ) + (L : ℝ) * M) / L + 1 ≤ (L : ℝ) * M)
    (hN : 2 * (((M / 2 : ℕ) + (L : ℝ) * M) / L + 1) ≤ N)
    (P C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (hP : P ∈ gaugeDomain (ι := Fin 3) (L * L ^ k) N M ((L : ℝ) * M) α
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
    (hC' : C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
      (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε))) :
    (connectionScale L (L ^ k) N (C', 0)).1 ∈
      differenceDomain (ι := Fin 3) (L ^ k) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) := by
  have hPC : (P, C') ∈ connectionDomain (ι := Fin 3) (L * L ^ k) N M ((L : ℝ) * M) α
      (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-3 / 4 + ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-3 / 4 + 2 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-3 / 4 + 3 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) := by
    rw [← connectionThreshold_one, ← connectionThreshold_two, ← connectionThreshold_three]
    exact ⟨hP, hC'⟩
  exact (connectionScale_mem hq hε hα hM (by positivity) hR hN hPC).2.2

/-- **The change of variables of the step with the gauge identity on the box**
(`stepTransform_chamberInputDensity_eq_blockTransform`, whose premise `hV` is asked at every
photon coordinate): the block transformation integrates over `Box_k` only, so `hV` is needed only
for `ζ ∈ Box_k` (QED3.tex 31a47c5 l.10593–10612: the domains are proved on the box). REDUCTION on
`hV` on the box (discharged by
`stepTransform_chamberInputDensity_eq_blockTransform_of_mem_chamberPhotonDomain`). -/
theorem stepTransform_chamberInputDensity_eq_blockTransform_of_box (ρ μk : ℝ) (sc : ℕ)
    [LinearOrder ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (cube : ChamberSite (L ^ k * (L * N)) → Cb) (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)) (p₀ : ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (hV : ∀ ζ ∈ Set.univ.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
        Set.Icc (-p₀) p₀,
      ExteriorAlgebra.map (ExteriorAlgebra.pairMap
          (diagonal fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
            (chamberUnitGaugePhase L k N q
              (siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A')) a.1 : ℂ))
          (diagonal fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
            (((chamberUnitGaugePhase L k N q
              (siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A')) a.1)⁻¹ : ℂˣ) :
                ℂ)))
        (chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol 𝓔
          ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
            chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ) -
              fun l ↦ (gradient (Pi.single · 1)
                (siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A')) l : ℂ))
          (connectionScale L (L ^ k) N (C', 0)).1) =
      chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol 𝓔
        ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
          chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ))
        (connectionScale L (L ^ k) N (C', 0)).1) :
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀ (torusBlockIndex L N)
        (chamberStepBlockPhase L k N q αχ A' C') (1 / L) L (chamberStepOutgoingPhase L k N q A')
        (fun ζ ↦ chamberInputDensity ρ μk L k (L * N) sc rfl cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
          (chamberBlockField L N k bE A' ζ) (connectionScale L (L ^ k) N (C', 0)).1) =
      ExteriorAlgebra.WeightedEven.blockTransform 1 1 1
        (Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
          ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
          (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ)))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
          (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ) e)⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 1)) 1)
        (fun ζ ↦ inputDensityAt (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk εv (L * N)
          (∑ X ∈ Pol, 𝔓 X (connectionScale L (L ^ k) N (C', 0)).1)
          (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
            chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ) +
              (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' +
              chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ) +
                (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))
          ⟨chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol 𝓔
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
              chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ))
            (connectionScale L (L ^ k) N (C', 0)).1,
            chamberStepInteraction_mem_even ρ μk L k (L * N) sc rfl cube q α αχ m Pol h𝓔 _ _⟩) := by
  have hS : MeasurableSet (Set.univ.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
      Set.Icc (-p₀) p₀) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hQ := diagonal_mul_blockAverageUnits_chamberStepBlockPhase L k N (s := Fin 2 ⊕ Fin 2) h q
    αχ A' C'
  have hQb := diagonal_mul_blockAverageUnits_inv_chamberStepBlockPhase L k N
    (s := Fin 2 ⊕ Fin 2) h q αχ A' C'
  rw [stepTransform, ExteriorAlgebra.WeightedEven.blockTransform,
    ExteriorAlgebra.WeightedEven.blockTransform]
  refine congrArg (HSMul.hSMul (1 : ℂ)) (setIntegral_congr_fun hS fun ζ hζ ↦ ?_)
  exact blockIntegral_chamberInputDensity_of_eq_sub_gradient ρ μk L k N sc cube q α αχ εv m Pol 𝔓
    𝓔 h𝓔 _ _ _ _ (chamberPhotonField_chamberBlockField_eq_sub_gradient L N k bE rfl h A' ζ) _ _ _ _
    _ _ _ hQ hQb (hV ζ hζ)

/-- **The change of variables of the step for a gauge covariant family on `R̃_k × 𝔛_k`**
(QED3.tex 31a47c5 prop:rg-step-density-identity, proof l.10780–10798, with the domains of
l.10593–10612; step A2 of the route lanes/c9det/r8/d5-route.md): for the zero extension `G` of a
family `𝓔` on `R̃_k × 𝔛_k` that is gauge covariant there (the gauge clause of
`chamberActivitySpace`, any `near`), `𝒞 = 𝒞'_L ∈ 𝔛_k`, `T_k^x` of the input densities at
`A_k(ζ)` is the block transformation with the gauge-free averages of `𝒯 + A_χ` and the unphased
outgoing fields of the densities at the photon connection `𝒜 + 𝒵(ζ)`. REDUCTION on `hP`, the
one-step domain preservation `A_k(ζ) ∈ Dom_k` for `ζ ∈ Box_k` (prop:photon-domain-preservation,
eq:photon-domain-preserved-one-step l.6264–6270; owed). The gauge identity `hV` of the evaluated
interaction is proved (`map_pairMap_chamberStepInteraction_sub_gradient`): both pairs of the
covariance lie in the domain (`mem_connectionDomain_chamberBlockField`). -/
theorem stepTransform_chamberInputDensity_eq_blockTransform_of_mem_chamberPhotonDomain
    (ρ μk : ℝ) (M sc : ℕ) [LinearOrder ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (cube : ChamberSite (L ^ k * (L * N)) → Cb) {q : ℝ} (hq : 0 < q) (ε α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) → ℂ)
    (near : Finset Cb → Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3)))
    (𝓔 : Finset Cb → connectionDomain (ι := Fin 3) (L ^ k) (L * N) M ((L : ℝ) * M) α
        (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
        (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (hG : extendFamily _ 𝓔 ∈ gaugeCovariant (Pi.single · 1) q
      (fun g : ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) near
      (connectionDomain (ι := Fin 3) (L ^ k) (L * N) M ((L : ℝ) * M) α
        (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
        (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε))))
    (h𝓔 : ∀ X ζ, extendFamily _ 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)) (p₀ : ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (hC : (connectionScale L (L ^ k) N (C', 0)).1 ∈
      differenceDomain (ι := Fin 3) (L ^ k) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)))
    (hP : ∀ ζ ∈ Set.univ.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
        Set.Icc (-p₀) p₀,
      chamberBlockField L N k bE A' ζ ∈ chamberPhotonDomain L k (L * N) (L ^ k) rfl M q ε α) :
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀ (torusBlockIndex L N)
        (chamberStepBlockPhase L k N q αχ A' C') (1 / L) L (chamberStepOutgoingPhase L k N q A')
        (fun ζ ↦ chamberInputDensity ρ μk L k (L * N) sc rfl cube q α αχ εv m Pol 𝔓
          (extendFamily _ 𝓔) h𝓔
          (chamberBlockField L N k bE A' ζ) (connectionScale L (L ^ k) N (C', 0)).1) =
      ExteriorAlgebra.WeightedEven.blockTransform 1 1 1
        (Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
          ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
          (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ)))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
          (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ) e)⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 1)) 1)
        (fun ζ ↦ inputDensityAt (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk εv (L * N)
          (∑ X ∈ Pol, 𝔓 X (connectionScale L (L ^ k) N (C', 0)).1)
          (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
            chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ) +
              (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' +
              chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ) +
                (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))
          ⟨chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol (extendFamily _ 𝓔)
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
              chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ))
            (connectionScale L (L ^ k) N (C', 0)).1,
            chamberStepInteraction_mem_even ρ μk L k (L * N) sc rfl cube q α αχ m Pol h𝓔 _ _⟩) := by
  have hG' := (mem_gaugeCovariant.1 hG)
  refine stepTransform_chamberInputDensity_eq_blockTransform_of_box L k N ρ μk sc bE h cube q α αχ
    εv m Pol 𝔓 (extendFamily _ 𝓔) h𝓔 p₀ A' C' fun ζ hζ ↦ ?_
  obtain ⟨hD1, hD2⟩ :=
    mem_connectionDomain_chamberBlockField L k N M bE h hq ε α A' ζ _ (hP ζ hζ) hC
  rw [chamberPhotonField_chamberBlockField_eq_sub_gradient L N k bE rfl h A' ζ] at hD1
  refine map_pairMap_chamberStepInteraction_sub_gradient ρ μk L k N sc cube q α αχ m Pol _ _ _ _
    fun Y _ ↦ ?_
  have hcov := hG' Y (siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A')) 0 _ hD2 _
    hD1 (fun l _ ↦ rfl) (fun l _ ↦ by simp)
  rw [add_zero] at hcov
  exact hcov

/-- **Step A2 at the data of `thm:rgnl-current-step`** (QED3.tex 31a47c5 l.12695–12747 with
prop:rg-step-density-identity, proof l.10780–10798, and the domains of l.10593–10612): for
`𝓔 ∈ K_k^{x,ℂ}` (`chamberActivitySpace`, whose gauge clause is used), `A' ∈ Dom_{k+1}` and
`𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q`, under the side conditions of the connection scaling
(radius `L M` at both levels, `chamberScale_conditions`), the change of variables of the step
holds. REDUCTION on `hP` ALONE: the one-step domain preservation `A_k(ζ) ∈ Dom_k`, `ζ ∈ Box_k`
(prop:photon-domain-preservation, eq:photon-domain-preserved-one-step l.6264–6270; its
hypotheses are binders of the step or absorbed by the charge ceiling, lanes/c9det/r9/domain.md);
`𝒞 ∈ 𝔛_k` is proved here (`connectionScale_snd_mem_differenceDomain`). -/
theorem stepTransform_chamberInputDensity_eq_blockTransform_of_mem_chamberActivitySpace
    (ρ μk : ℝ) (M K : ℕ) [NeZero M] [NeZero K]
    [LinearOrder ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * N)) (L ^ k * M) (Fin 2 ⊕ Fin 2))] {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (h : L ^ k * (L * N) = L ^ (k + 1) * N) (hn : L * L ^ k * N = L ^ (k + 1) * N)
    (cube : ChamberSite (L ^ k * (L * N)) → Fin 3 → ZMod K) {q ε α : ℝ} (hq : 0 < q)
    (hε : ε ≤ 1) (hα : 0 ≤ α) (κ : ℝ)
    (hR : ((M / 2 : ℕ) + (L : ℝ) * M) / L + 1 ≤ (L : ℝ) * M)
    (hN : 2 * (((M / 2 : ℕ) + (L : ℝ) * M) / L + 1) ≤ N)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset (Fin 3 → ZMod K)))
    (𝔓 : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset (Fin 3 → ZMod K) → connectionDomain (ι := Fin 3) (L ^ k) (L * N) M ((L : ℝ) * M)
        α (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
        (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * N)) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔K : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * N) M K q ε α κ ((L : ℝ) * M)) (p₀ : ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hA' : A' ∈ chamberPhotonDomain L (k + 1) N (L * L ^ k) hn M ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (hC' : C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
      (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)))
    (hP : ∀ ζ ∈ Set.univ.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
        Set.Icc (-p₀) p₀,
      chamberBlockField L N k bE A' ζ ∈ chamberPhotonDomain L k (L * N) (L ^ k) rfl M q ε α) :
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀ (torusBlockIndex L N)
        (chamberStepBlockPhase L k N q αχ A' C') (1 / L) L (chamberStepOutgoingPhase L k N q A')
        (fun ζ ↦ chamberInputDensity ρ μk L k (L * N) (L ^ k * M) rfl cube q α αχ εv m Pol 𝔓
          (extendFamily _ 𝓔) (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K)
          (chamberBlockField L N k bE A' ζ) (connectionScale L (L ^ k) N (C', 0)).1) =
      ExteriorAlgebra.WeightedEven.blockTransform 1 1 1
        (Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
          ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
          (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ)))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
          (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ) e)⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 1)) 1)
        (fun ζ ↦ inputDensityAt (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk εv (L * N)
          (∑ X ∈ Pol, 𝔓 X (connectionScale L (L ^ k) N (C', 0)).1)
          (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
            chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ) +
              (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' +
              chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ) +
                (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))
          ⟨chamberStepInteraction ρ μk L k (L * N) (L ^ k * M) rfl cube q α αχ m Pol
            (extendFamily _ 𝓔)
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
              chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ))
            (connectionScale L (L ^ k) N (C', 0)).1,
            chamberStepInteraction_mem_even ρ μk L k (L * N) (L ^ k * M) rfl cube q α αχ m Pol
              (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K) _ _⟩) := by
  have hLq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  have hle : ∀ i : ℕ, connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε i / 4 ≤
      connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε i := fun i ↦ by
    have := connectionThreshold_pos (ε := ε) hLq i
    linarith
  have hC := connectionScale_snd_mem_differenceDomain L k N (NeZero.pos M) hq hε hα hR hN _ C'
    (splitGaugeDomain_mono (hle 1) (hle 2) (hle 3) (hle 1) (hle 2) (hle 3) hA') hC'
  exact stepTransform_chamberInputDensity_eq_blockTransform_of_mem_chamberPhotonDomain L k N ρ μk
    M (L ^ k * M) bE h cube hq ε α αχ εv m Pol 𝔓 _ 𝓔 h𝓔K.2.1 _ p₀ A' C' hC hP

/-- **Witness of the reduction premise `hP` on a box of positive radius** (the domain clause is
not vacuous): at `A' = 0` there is a box radius `p₀ > 0` with `A_k(ζ) = Sq_k ζ ∈ Dom_k` for every
`ζ ∈ Box_k` (the photon field is continuous and linear in `ζ`, `Dom_k` is open and contains `0`),
at every positive charge and nonnegative Hölder exponent. -/
theorem exists_pos_forall_mem_chamberPhotonDomain_chamberBlockField_zero (M : ℕ) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {q : ℝ} (hq : 0 < q)
    (ε : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ∃ p₀ : ℝ, 0 < p₀ ∧
      ∀ ζ ∈ Set.univ.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
        Set.Icc (-p₀) p₀,
      chamberBlockField L N k bE 0 ζ ∈ chamberPhotonDomain L k (L * N) (L ^ k) rfl M q ε α := by
  set f : ((Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ :=
    fun ζ ↦ chamberPhotonField L k (L * N) rfl (chamberBlockField L N k bE 0 ζ) with hf_def
  have hΦ : Continuous ((linkTransport (ι := Fin 3) ((towerSize_eq k).trans
      (rfl : L ^ k * (L * N) = L ^ k * (L * N)).symm)).toLinearMap ∘ₗ
        lineLandauMinimizer (ι := Fin 3) L (L * N) k) :=
    LinearMap.continuous_of_finiteDimensional _
  have hB : Continuous fun ζ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ ↦
      chamberBlockField L N k bE 0 ζ := by
    unfold chamberBlockField chamberBlockFluctuation
    fun_prop
  have hf : Continuous f :=
    continuous_pi fun l ↦ Complex.continuous_ofReal.comp ((continuous_apply l).comp (hΦ.comp hB))
  have hU := (isOpen_splitGaugeDomain (ι := Fin 3) (n := L ^ k) (N := L * N) (M := M)
    (R := (L : ℝ) * M) (t₁ := connectionThreshold q ε 1 / 4) (t₂ := connectionThreshold q ε 2 / 4)
    (t₃ := connectionThreshold q ε 3 / 4) (u₁ := connectionThreshold q ε 1 / 4)
    (u₂ := connectionThreshold q ε 2 / 4) (u₃ := connectionThreshold q ε 3 / 4) hα).preimage hf
  have h0 : (0 : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ) ∈
      f ⁻¹' gaugeDomain (ι := Fin 3) (L ^ k) (L * N) M ((L : ℝ) * M) α
        (connectionThreshold q ε 1 / 4) (connectionThreshold q ε 2 / 4)
        (connectionThreshold q ε 3 / 4) := by
    have hz : chamberBlockField L N k bE 0 0 = 0 := by
      simp [chamberBlockField, chamberBlockMinimizer, chamberBlockFluctuation]
    have h00 := zero_mem_chamberPhotonDomain L k (L * N) (L ^ k) rfl M hq ε α
    simp only [Set.mem_preimage, hf_def, hz]
    exact h00
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU 0 h0
  refine ⟨r / 2, half_pos hr, fun ζ hζ ↦ hball ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (half_pos hr).le).2 fun c ↦ ?_) (half_lt_self hr)
  rw [Real.norm_eq_abs, abs_le]
  exact Set.mem_Icc.1 (hζ c (Set.mem_univ _))

end StepDomain

end AbelianGauge
