/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The step's input density is integrable on the photon box

The premise of the block marginal `berezin_val_stepTransform_one` (QED3.tex 31a47c5
eq:rg-step-block-marginal l.10688–10691) at the data of `thm:rgnl-current-step`: the integrand
`ζ ↦ 𝓕_k^x(A_k(ζ), 𝒞'_L)` (`chamberInputDensity` at the photon block field
`A_k(ζ) = A_k^min(A') + Sq_k ζ`) is integrable on `Box_k = [-p_{0,k}, p_{0,k}]^Λ` for the standard
Gaussian of the coordinates, as a map into the Banach algebra `WeightedEven`. The print: "The stated
operator and activity domains make all coefficients in eq:rg-step-input-density, including those
of its even Grassmann exponentials, continuous in `ζ ∈ Box_k` and hence integrable" (l.10703–10705);
l.12845–12847: prop:photon-domain-preservation covers the whole affine photon box, and "the
analytic density coefficients are continuous there and thus integrable".

* `exists_chargeCeiling_mem_connectionDomain_and_det_ne_zero`: below one charge ceiling, at every
  point of the box the pair `(H_k^ph A_k(ζ), 𝒞'_L)` lies in `R̃_k × 𝔛_k` and `F_∞` is invertible at
  `H_k^ph A_k(ζ) + 𝒞'_L + A_χ` (prop:photon-domain-preservation, the real-gauge identity
  `H_k^ph A_k(ζ) = 𝒜 + 𝒵(ζ) - dω_k` and INV-k).
* `continuousOn_chamberInputDensity_chamberBlockField`: the integrand is continuous on every set of
  photon coordinates where these two facts hold, for activities with continuous coefficients on the
  domain.
* `exists_chargeCeiling_integrableOn_chamberInputDensity`: THE BOX THEOREM, at the integrand of
  `(IN)` (`𝓔 ∈ K_k^{x,ℂ}`).
* `exists_chamberStepIntegrableOn_data`: its hypotheses hold at data of the printed regime.
* `pi_gaussianReal_box_toReal_eq_exp_step`: route step A5, the box normalization
  `μ_I(Box_k) = e^{-n_k δε⁰_k}` in outgoing units, `n_k = L³ n_{k+1}` (l.10867–10870).

## References

* QED3.tex 31a47c5: l.10703–10705, l.12845–12847, prop:photon-domain-preservation l.6254–6270,
  l.10593–10619.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra LatticeGauge LatticeGauge.Abelian EuclideanSpace
  ZMod

namespace AbelianGauge

open AffineSignedPerm Extraction

section Box

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]

/-- **The integrand of the block marginal is continuous on the photon coordinates where the
domains hold** (QED3.tex 31a47c5 l.10703–10705): for activities `𝓔` on a connection domain with
continuous coefficients there, on every set `t` of photon coordinates `ζ` at which
`(H_k^ph A_k(ζ), 𝒞)` lies in the domain and `F_∞(H_k^ph A_k(ζ) + 𝒞 + A_χ)` is invertible,
`ζ ↦ 𝓕_k^x(A_k(ζ), 𝒞)` is continuous as a map into `WeightedEven`. -/
theorem continuousOn_chamberInputDensity_chamberBlockField (ρ μk : ℝ) (sc : ℕ)
    [LinearOrder ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (cube : ChamberSite (L ^ k * (L * N)) → Cb) (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) → ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ))}
    (𝓔 : Finset Cb → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (hc : ∀ X S, Continuous fun y : dom ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (𝓔 X y) S)
    (h𝓔 : ∀ X y, extendFamily dom 𝓔 X y ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    {t : Set ((Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ)}
    (ht : ∀ ζ ∈ t,
      (chamberPhotonField L k (L * N) rfl (chamberBlockField L N k bE A' ζ), C) ∈ dom ∧
      (blockedOperatorC (n := 2) (torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberPhotonField L k (L * N) rfl (chamberBlockField L N k bE A' ζ) + C +
          chamberSeamField (L ^ k * (L * N)) αχ))
        (chamberSitePhase L k q (chamberPhotonField L k (L * N) rfl
          (chamberBlockField L N k bE A' ζ) + C + chamberSeamField (L ^ k * (L * N)) αχ))).det ≠
        0) :
    ContinuousOn (fun ζ ↦ chamberInputDensity ρ μk L k (L * N) sc rfl cube q α αχ εv m Pol 𝔓
      (extendFamily dom 𝓔) h𝓔 (chamberBlockField L N k bE A' ζ) C) t := by
  set U := {y : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) | y ∈ dom ∧
    (blockedOperatorC (n := 2) (torusCast (L ^ k * (L * N))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (y.1 + y.2 + chamberSeamField (L ^ k * (L * N)) αχ))
      (chamberSitePhase L k q (y.1 + y.2 + chamberSeamField (L ^ k * (L * N)) αχ))).det ≠ 0}
    with hU
  set V := {𝒜 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ | (𝒜, C) ∈ dom ∧
    (blockedOperatorC (n := 2) (torusCast (L ^ k * (L * N))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (𝒜 + C + chamberSeamField (L ^ k * (L * N)) αχ))
      (chamberSitePhase L k q (𝒜 + C + chamberSeamField (L ^ k * (L * N)) αχ))).det ≠ 0}
    with hV
  have hpair : Continuous fun 𝒜 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ ↦
      (𝒜, C) := continuous_id.prodMk continuous_const
  have hVU : Set.MapsTo (fun 𝒜 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ ↦
      (𝒜, C)) V U := fun _ h𝒜 ↦ h𝒜
  have hph : Continuous fun ζ ↦
      chamberPhotonField L k (L * N) rfl (chamberBlockField L N k bE A' ζ) :=
    (continuous_chamberPhotonField L k (L * N) rfl).comp' (continuous_chamberBlockField L k N bE A')
  have hmaps : Set.MapsTo (fun ζ ↦
      chamberPhotonField L k (L * N) rfl (chamberBlockField L N k bE A' ζ)) t V :=
    fun ζ hζ ↦ ht ζ hζ
  have hE : ∀ X S, ContinuousOn (fun y ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (extendFamily dom 𝓔 X (y.1, y.2)) S) U :=
    fun X S ↦ (continuousOn_repr_extendFamily hc X S).mono fun _ hy ↦ hy.1
  obtain ⟨-, -, hD⟩ := continuousOn_fieldMaps_apply (torusCast (L ^ k * (L * N))) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk sum_smul_bondDirection_standard
    (analyticOnNhd_linkPhaseC_pair q (chamberSeamField (L ^ k * (L * N)) αχ) U)
    (fun _ _ _ ↦ Complex.exp_ne_zero _)
    (analyticOnNhd_chamberSitePhase_pair L k q (chamberSeamField (L ^ k * (L * N)) αχ) U)
    fun _ hy ↦ hy.2
  have hI := continuousOn_repr_chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol
    (𝓔 := extendFamily dom 𝓔) hE fun _ hy ↦ hy.2
  have hD1 : ∀ a c, ContinuousOn
      (fun 𝒜 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ ↦
        coarseOperatorC (n := 2) (torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (𝒜 + C + chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q (𝒜 + C + chamberSeamField (L ^ k * (L * N)) αχ)) a c) V :=
    fun a c ↦ by simpa only [Function.comp_def] using (hD a c).comp hpair.continuousOn hVU
  have hI1 : ∀ S, ContinuousOn
      (fun 𝒜 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ ↦
        (Pi.basisFun ℂ _).ExteriorAlgebra.repr (chamberStepInteraction ρ μk L k (L * N) sc rfl
          cube q α αχ m Pol (extendFamily dom 𝓔) 𝒜 C) S) V :=
    fun S ↦ by simpa only [Function.comp_def] using (hI S).comp hpair.continuousOn hVU
  have hD2 : ∀ a c, ContinuousOn (fun ζ ↦ coarseOperatorC (n := 2) (torusCast (L ^ k * (L * N)))
      chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μk
      (linkPhaseC q (chamberPhotonField L k (L * N) rfl (chamberBlockField L N k bE A' ζ) + C +
        chamberSeamField (L ^ k * (L * N)) αχ))
      (chamberSitePhase L k q (chamberPhotonField L k (L * N) rfl
        (chamberBlockField L N k bE A' ζ) + C + chamberSeamField (L ^ k * (L * N)) αχ)) a c) t :=
    fun a c ↦ by simpa only [Function.comp_def] using (hD1 a c).comp hph.continuousOn hmaps
  have hI2 : ∀ S, ContinuousOn (fun ζ ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol (extendFamily dom 𝓔)
        (chamberPhotonField L k (L * N) rfl (chamberBlockField L N k bE A' ζ)) C) S) t :=
    fun S ↦ by simpa only [Function.comp_def] using (hI1 S).comp hph.continuousOn hmaps
  refine continuousOn_inputDensityAt (n := 2) (torusCast (L ^ k * (L * N))) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk εv (L * N) (∑ X ∈ Pol, 𝔓 X C)
    (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
    (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))
    hD2 (WeightedEven.continuousOn_of_repr _ _ fun S ↦ ?_)
  exact hI2 S

/-- **The domains of the step's density hold on the whole photon box** (QED3.tex 31a47c5
prop:photon-domain-preservation l.6254–6270, l.10593–10619): for `ρ > 0`, odd `L` with
`L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis `b` there are a charge ceiling
`ē₀ > 0` and a cube threshold `M₀` such that for every charge `0 < q ≤ ē₀`, level `k ≥ 1`, cube
side `M ≥ 9` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`, box radius `p_{0,k} ≤ q^{-ε/4}`,
`A' ∈ Dom_{k+1}` and `𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q`, character `α_χ`, mass `μ ∈ [0, 1]`
and `ζ ∈ Box_k`: `(H_k^ph A_k(ζ), 𝒞'_L) ∈ R̃_k × 𝔛_k`, and `F_∞` is invertible at
`H_k^ph A_k(ζ) + 𝒞'_L + A_χ` (the step connection `𝒜 + 𝒵(ζ) + 𝒞'_L + A_χ ∈ G̃_k` shifted by the
real gradient `-dω_k`, which keeps `G̃_k`; INV-k). -/
theorem exists_chargeCeiling_mem_connectionDomain_and_det_ne_zero {ρ : ℝ} (hρ : 0 < ρ)
    (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M → ∀ p₀ : ℝ, p₀ ≤ q ^ (-ε / 4) →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ), 0 ≤ μ → μ ≤ 1 →
      ∀ ζ ∈ Set.univ.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
          NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀,
        (chamberPhotonField L k (L * (M * K')) rfl (chamberBlockField L (M * K') k bE A' ζ),
            (connectionScale L (L ^ k) (M * K') (C', 0)).1) ∈
          connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
            (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
            (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) ∧
        (blockedOperatorC (n := 2) (torusCast (L ^ k * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberPhotonField L k (L * (M * K')) rfl
              (chamberBlockField L (M * K') k bE A' ζ) +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberPhotonField L k (L * (M * K')) rfl
              (chamberBlockField L (M * K') k bE A' ζ) +
            (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
              chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det ≠ 0 := by
  have hL3 := three_le_of_odd_of_le_rpow hL hL38
  obtain ⟨ē₁, hē₁, hP⟩ :=
    exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField L hL hL38 hε hε' hα0 hα1 bE
  obtain ⟨ē₂, hē₂, hG⟩ :=
    exists_chargeCeiling_isLocallyGaugeBounded_chamberStepConnection L hL hL38 hε hε' hα0 hα1 bE
  obtain ⟨ē₃, hē₃, M₀, hI⟩ :=
    exists_chargeCeiling_isUnit_det_chamberTwoLevel_chamberGamma hρ L hL (by omega) hε
  refine ⟨min ē₁ (min ē₂ ē₃), lt_min hē₁ (lt_min hē₂ hē₃), M₀, fun q hq hqē M k K' _ _ hk hM hK'
    hLM hodd h4 hM₀ p₀ hp₀ A' hA' C' hC' αχ μ hμ0 hμ1 ζ hζ ↦ ⟨?_, ?_⟩⟩
  · have hLq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
      mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
    have hle : ∀ i : ℕ, connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε i / 4 ≤
        connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε i := fun i ↦ by
      have := connectionThreshold_pos (ε := ε) hLq i
      linarith
    obtain ⟨hR, hN⟩ := chamberScale_conditions hL3 (by omega : 1 ≤ M) hK'
    have hC := connectionScale_snd_mem_differenceDomain L k (M * K') (NeZero.pos M) hq
      (by linarith) hα0 hR hN _ C'
      (splitGaugeDomain_mono (hle 1) (hle 2) (hle 3) (hle 1) (hle 2) (hle 3) hA') hC'
    exact (mem_connectionDomain_chamberBlockField L k (M * K') M bE (by ring) hq ε α A' ζ _
      (hP q hq (hqē.trans (min_le_left _ _)) M k K' hM hK' p₀ hp₀ A' hA' ζ hζ) hC).1
  · have hB := (hG q hq ((hqē.trans (min_le_right _ _)).trans (min_le_left _ _)) M k K' hM hK'
      p₀ hp₀ A' hA' C' hC' αχ ζ hζ).add_of_forall_exists_gradient
      (S := fun l ↦ ((gradient (Pi.single · 1) (-(siteTransport (towerSize_eq k)
        (chamberBackgroundGauge L (M * K') k A'))) l : ℝ) : ℂ))
      (fun _ ↦ Complex.ofReal_im _) fun _ ↦ ⟨_, fun _ _ _ _ ↦ rfl⟩
    have e : chamberPhotonField L k (L * (M * K')) rfl (chamberBlockField L (M * K') k bE A' ζ) +
        (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
          chamberSeamField (L ^ k * (L * (M * K'))) αχ =
        (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
            (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
          chamberPhotonField L k (L * (M * K')) rfl (chamberBlockFluctuation L (M * K') k bE ζ) +
          (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
          chamberSeamField (L ^ k * (L * (M * K'))) αχ +
        fun l ↦ ((gradient (Pi.single · 1) (-(siteTransport (towerSize_eq k)
          (chamberBackgroundGauge L (M * K') k A'))) l : ℝ) : ℂ) := by
      rw [chamberPhotonField_chamberBlockField_eq_sub_gradient L (M * K') k bE rfl (by ring) A' ζ]
      funext l
      simp only [Pi.sub_apply, Pi.add_apply, map_neg, Pi.neg_apply]
      push_cast
      ring
    rw [e]
    exact ((hI q hq ((hqē.trans (min_le_right _ _)).trans (min_le_right _ _)) k M K' hk hLM hodd
      h4 hM₀ hK' μ hμ0 hμ1 _ hB).1).ne_zero

/-- **THE BOX THEOREM: the integrand of `(IN)` is integrable on the photon box** (QED3.tex
31a47c5 l.10703–10705, l.12845–12847; the premise `hF` of `berezin_val_stepTransform_one`): for
`ρ > 0`, odd `L` with `L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis `b` there
are a charge ceiling `ē₀ > 0` and a cube threshold `M₀` such that for every charge `0 < q ≤ ē₀`,
level `k ≥ 1`, cube side `M ≥ 9` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`, box radius
`p_{0,k} ≤ q^{-ε/4}`, `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}`, character `α_χ`, mass `μ ∈ [0, 1]`,
generator orders, scalars `ε^v`, `m`, polymers, external scalars `𝔓` and activities
`𝓔 ∈ K_k^{x,ℂ}` at any rate `κ`, the map `ζ ↦ 𝓕_k^x[ε^v, m, 𝓔](A_k(ζ), 𝒞'_L)` into `WeightedEven`
is integrable on `Box_k` for the standard Gaussian `μ_I` of the coordinates (continuous on the
compact box, `continuousOn_chamberInputDensity_chamberBlockField`). -/
theorem exists_chargeCeiling_integrableOn_chamberInputDensity {ρ : ℝ} (hρ : 0 < ρ)
    (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M → ∀ p₀ : ℝ, p₀ ≤ q ^ (-ε / 4) →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ), 0 ≤ μ → μ ≤ 1 →
      ∀ [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
        (εv m : ℂ) (Pol : Finset (Finset (Fin 3 → ZMod (L * K'))))
        (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ) (κ : ℝ)
        (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
          connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
            (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
            (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) →
          ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2 → ℂ))
        (h𝓔K : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κ ((L : ℝ) * M)),
      IntegrableOn (fun ζ ↦ chamberInputDensity ρ μ L k (L * (M * K')) (L ^ k * M) rfl
          (fun x ↦ cubeIndex (L ^ k * M) (L * K') x.1) q α αχ εv m Pol 𝔓 (extendFamily _ 𝓔)
          (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔K)
          (chamberBlockField L (M * K') k bE A' ζ) (connectionScale L (L ^ k) (M * K') (C', 0)).1)
        (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
        (Measure.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
          ProbabilityTheory.gaussianReal 0 1) := by
  obtain ⟨ē, hē, M₀, hD⟩ :=
    exists_chargeCeiling_mem_connectionDomain_and_det_ne_zero L hρ hL hL38 hε hε' hα0 hα1 bE
  refine ⟨ē, hē, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4 hM₀ p₀ hp₀ A' hA' C' hC' αχ μ
    hμ0 hμ1 _ _ εv m Pol 𝔓 κ 𝓔 h𝓔K ↦ ?_⟩
  exact ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (continuousOn_chamberInputDensity_chamberBlockField L k (M * K') ρ μ (L ^ k * M) bE _ q α αχ
      εv m Pol 𝔓 𝓔 h𝓔K.1.2.2.1 _ A' _ fun ζ hζ ↦
        hD q hq hqē M k K' hk hM hK' hLM hodd h4 hM₀ p₀ hp₀ A' hA' C' hC' αχ μ hμ0 hμ1 ζ hζ)

/-- **Witness of the hypotheses of the box theorem in the printed regime**: for every charge
ceiling `ē₀ > 0`, cube threshold `M₀` and rate `κ` there are a charge `0 < q ≤ ē₀` and a cube side
`M = L^j` (QED3.tex 31a47c5 l.7208–7210) with `M ≥ 9`, `L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`, and
at every level `k`, with `K' = 13`, a NONZERO background `A' ∈ Dom_{k+1}`, the vacuum family
`𝓔 = 1 ∈ K_k^{x,ℂ}` and `𝒞' = 0 ∈ 𝔛_{k+1}` (`exists_chargeCeiling_stepTransform_hypotheses`). -/
theorem exists_chamberStepIntegrableOn_data (hL : Odd L)
    (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200)
    (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (ē₀ M₀ κ : ℝ) (hē₀ : 0 < ē₀) :
    ∃ q : ℝ, 0 < q ∧ q ≤ ē₀ ∧ ∃ (M : ℕ) (_ : NeZero M), 9 ≤ M ∧ L ∣ M ∧ Odd (M / L) ∧
      4 * L < M ∧ M₀ ≤ M ∧ ∀ (k : ℕ)
        [LinearOrder (ActivityLeg (L ^ k * (L * (M * 13))) (L ^ k * M) (Fin 2 ⊕ Fin 2))],
      ∃ A' : LatticeLink (Fin 3 → ZMod (M * 13)) (Fin 3) → ℝ, A' ≠ 0 ∧
        A' ∈ chamberPhotonDomain L (k + 1) (M * 13) (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α ∧
        (fun _ _ ↦ 1) ∈ chamberActivitySpace (L ^ k) (L * (M * 13)) M (L * 13) q ε α κ
          ((L : ℝ) * M) ∧
        (0 : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * 13))) (Fin 3) → ℂ) ∈
          differenceDomain (ι := Fin 3) (L * L ^ k)
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) := by
  have hL5 := five_le_of_odd_of_le_rpow hL hL38
  obtain ⟨ē, hē, hW⟩ :=
    exists_chargeCeiling_stepTransform_hypotheses L hL hL38 hε hε' hα0 hα1 bE
  obtain ⟨M, ⟨hM9, hLM, hodd, h4, hM₀⟩, hMo⟩ :=
    ((eventually_chamberInverse_conditions hL hL5 M₀).and
      (Filter.eventually_map.2 (Filter.Eventually.of_forall fun j ↦ hL.pow))).exists
  have : NeZero M := ⟨by omega⟩
  refine ⟨min ē₀ ē, lt_min hē₀ hē, min_le_left _ _, M, inferInstance, hM9, hLM, hodd, h4, hM₀,
    fun k _ ↦ ?_⟩
  exact hW (min ē₀ ē) (lt_min hē₀ hē) (min_le_right _ _) M k 13 hM9 hMo le_rfl κ

omit [NeZero N] in
/-- **Route step A5: the box normalization in outgoing units** (QED3.tex 31a47c5 l.10867–10870,
"Normalizing the photon-box restriction in eq:rg-step-box-normalization adds `-δε_k^0 n_k` to the
vacuum term. Since `n_k = L³ n_{k+1}`, this term has exactly the stated outgoing vacuum
coefficient", with eq:rg-step-box-normalization l.10585–10589): for every box radius `p₀ > 0`,
`μ_I(Box_k) = exp(-n_{k+1} (L³ δε⁰_k))` with `n_{k+1} = |(ℤ/N)³|`, and `n_k = |(ℤ/L N)³| =
L³ n_{k+1}`. -/
theorem pi_gaussianReal_box_toReal_eq_exp_step {κb : Type*} [Fintype κb] (N : ℕ) [NeZero N]
    {p₀ : ℝ} (hp₀ : 0 < p₀) :
    (Measure.pi (fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
        ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)).toReal =
      Real.exp (-((Fintype.card (Fin 3 → ZMod N) : ℝ) *
        ((L : ℝ) ^ 3 * sliceBoxEnergy (Fin 3) L κb N p₀))) ∧
    (Fintype.card (Fin 3 → ZMod (L * N)) : ℝ) = (L : ℝ) ^ 3 * Fintype.card (Fin 3 → ZMod N) := by
  have hc : (Fintype.card (Fin 3 → ZMod (L * N)) : ℝ) =
      (L : ℝ) ^ 3 * Fintype.card (Fin 3 → ZMod N) := by
    simp only [Fintype.card_pi, ZMod.card, prod_const, card_univ, Fintype.card_fin]
    push_cast
    ring
  refine ⟨?_, hc⟩
  rw [(pi_gaussianReal_sliceBox_toReal_of_pos (ι := Fin 3) (L := L) (κ := κb) N hp₀).1, hc]
  congr 1
  ring

end Box

end AbelianGauge
