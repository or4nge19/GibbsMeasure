/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonWeakenedBounds
public import GibbsMeasure.Mathlib.Analysis.Matrix.PiEuclideanOpNorm

/-!
# The fluctuation clause of MBM1 prop:photon-domain-preservation

MBM1 (`QED3/OLD/Submanuscripts/Maxwell block analysis (MB1)/MBM1.tex`:1356–1426, current
`QED3.tex`:6228–6289 at 31a47c5) bounds the weakened photon fluctuation `𝒵 = H(s) C C^{1/2}(s') ζ`
on the box under its own constants: `C_w ≥ C^P = 116 C_P R^{402}`, `0 < γ_w ≤ γ^P = γ_P / 2`, `c_γ`
bounding the two row sums, `c_C = 3 L^{9/2}`, and (photon-domain-small-charge) `p₀ ≤ e^{-ε/4}`,
`2 C_w² c_γ² c_C e^{ε/4} ≤ 1`. This file owns that clause at the photon constants `(C_P, γ_P)` of
thm:maxwell-block (`exists_photonConstants`):

* `exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation`: all three norms of
  `𝒵(s, s') ζ` are at most `½ e^{-ε/2}`, at every odd side including level zero.
* `weightedCoeffNorm_chamberFiniteActivity_le`: its consumer in NLM1 eq:rgnl-F-bound, the
  reference inputs `A₀`, `hA₀`, `hBA` of `weightedCoeffNorm_reconstructedSecondActivity_le` chosen
  from `𝒜 ∈ R̃_k^-`, `𝒞 ∈ 𝔛_k` and the photon-field bound (`exists_firstFamilies_reference`).
* `weightedCoeffNorm_chamberFiniteActivity_weakenedBasisFluctuation_le`: the `hFb` premise of
  `activityNorm_reblockFamily_chamberFluctuationLogarithm_le` at the weakened photon fluctuation of
  the box coordinates, from the domains and the box bound.
* `activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_domains`: the norm clause of NLM1
  prop:rgnl-scaled-correction with that premise discharged at every scaled pair in the domains.
* The tools of the instance at the `∃` constants: section `Uniform` (each scale-dependent premise
  from a condition at constants chosen before `k`), section `Witness`
  (`exists_pow_chargeCeiling_activityNorm_conditions`, `exists_summabilityConstant`) and the block
  maps `torusBlockIndex` of the torus (`isTorusBlocks_torusBlockIndex_comp`,
  `card_filter_torusBlockIndex_fst_eq`, `mul_torusDist_torusBlockIndex_le_add_card_mul`). The
  instance itself, for the norm and the Lipschitz clauses at once, is
  `exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le` and its ordered and
  torus-block forms in `CouplingLipschitz`.

The other assertions of prop:photon-domain-preservation (the domain of real fields with
`‖dA‖_∞ ≤ p_k`, the one-step preservation eq:photon-domain-preserved-one-step) are not stated
here; they are owed (Divergences row MB1-DOMAIN-PRESERVATION).

## References

* [MB1] *Maxwell block analysis* (`MBM1.tex`), thm:maxwell-block, prop:photon-weakened-bounds,
  prop:photon-domain-preservation.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian ZMod

/-- **MBM1 prop:photon-domain-preservation, the fluctuation clause** (OLD MBM1.tex:1356–1426 =
QED3.tex:6228–6289 at 31a47c5): for `0 ≤ θ < 1` there are the photon constants `C_P ≥ 4 e²`,
`0 < γ_P ≤ 1` of thm:maxwell-block (the three kernels of `H` at `C_P n⁻¹ e^{-γ_P d}`, the
coordinate root primitive with `(C_P, γ_P)`, as in `exists_photonConstants`) such that, at every
odd side `n` (level zero `n = 1` included), under (photon-weakening-scale) `2 n_P log R ≤ γ_P M`,
`2 n_P log R ≤ γ_P M'` (`n_P = 402`, `M, M' ≥ 9`), for `C_w ≥ C^P = 116 C_P R^{n_P}`,
`0 < γ_w ≤ γ^P = γ_P / 2`, `c_γ` bounding the unit-bond row sum and the basis row sum
(QED3.tex:6228–6236; `sum_exp_neg_mul_norm_valMinAbs_site_le`,
`sum_exp_neg_mul_setTorusSupDist_sliceBasisSites_le`), and (photon-domain-small-charge)
`p₀ ≤ e^{-ε/4}`, `2 C_w² c_γ² c_C e^{ε/4} ≤ 1` with `c_C = 3 L^{9/2}`, for every box coordinate
`|ζ| ≤ p₀` and every pair of parameters in the closed polydiscs `‖σ'_a‖ ≤ R`, `R ≥ 1`, the field
`𝒵(s, s') ζ = H(s) C C^{1/2}(s') ζ` has all three norms at most `½ e^{-ε/2}`. -/
theorem exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ C γ : ℝ, 4 * Real.exp 2 ≤ C ∧ 0 < γ ∧ γ ≤ 1 ∧
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            C * (n : ℝ)⁻¹ *
              Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ α : Fin 3),
          |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
                ⟨(y + Pi.single α 1 : Fin 3 → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩)| ≤
            C * (n : ℝ)⁻¹ *
              Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (s : Fin 3 → ℤ),
          ‖s‖ ≤ n → ∀ μ α : Fin 3,
          |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
                ⟨(y + (fun σ ↦ (s σ : ZMod (n * N))) + Pi.single α 1 :
                  Fin 3 → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
                ⟨(y + fun σ ↦ (s σ : ZMod (n * N)) : Fin 3 → ZMod (n * N)), μ⟩) -
            (n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
                ⟨(y + Pi.single α 1 : Fin 3 → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩)| ≤
            C * (n : ℝ)⁻¹ * (‖s‖ / n) ^ θ *
              Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
      (∀ (k N : ℕ) [NeZero N], IsPrimitiveKernelOn (sliceBasisSites L N) (sliceBasisSites L N)
        ((sliceBasis N b)ᵀ * sliceCovarianceRoot (Fin 3) L N k * sliceBasis N b) C γ) ∧
      ∀ (n N M K M' K' k : ℕ) [NeZero n] [NeZero N] [NeZero K] [NeZero K'], Odd n →
        M * K = L * N → 9 ≤ M → 2 ≤ K → M' * K' = N → 9 ≤ M' → ∀ R : ℝ, 1 ≤ R →
        2 * 402 * Real.log R ≤ γ * M → 2 * 402 * Real.log R ≤ γ * M' →
        ∀ {Cw γw cγ e ε p₀ : ℝ}, 116 * C * R ^ 402 ≤ Cw → 0 < γw → γw ≤ γ / 2 →
        (∀ x : Fin 3 → ZMod (L * N), ∑ j : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3),
          Real.exp (-(γw * ‖fun σ ↦ (x σ - j.site σ).valMinAbs‖)) ≤ cγ) →
        (∀ Υ : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N,
          ∑ Υ' : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N,
            Real.exp (-γw * setTorusSupDist (sliceBasisSites L N Υ) (sliceBasisSites L N Υ')) ≤
              cγ) →
        0 < e → 0 ≤ p₀ → p₀ ≤ e ^ (-ε / 4) →
        2 * Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * e ^ (ε / 4) ≤ 1 →
        ∀ z : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N → ℝ, (∀ c, |z c| ≤ p₀) →
        ∀ σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ, (∀ i, ‖σ' i‖ ≤ R) →
          IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
            (weakenedBasisFluctuation n L M K M' K' k b z σ') := by
  obtain ⟨C, γ, hC4, hγ, hγ1, h0, h1, h2, h3, hW, hRt, hD⟩ :=
    exists_photonConstants_weakened_bounds hθ0 hθ1 L hL b
  have hC : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2).trans hC4
  refine ⟨C, γ, hC4, hγ, hγ1, h0, h1, h2, h3, fun n N M K M' K' k _ _ _ _ hn hN hM hK hN' hM'
    R hR hRγ hRγ' Cw γw cγ e ε p₀ hCw _ hγw hω hρ he hp₀ hp hch z hz σ' hσ' ↦ ?_⟩
  have hR0 : 0 ≤ 116 * C * R ^ 402 := by positivity
  have hCw0 : 0 ≤ Cw := hR0.trans hCw
  have hcγ : 0 ≤ cγ := (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans (hω 0)
  -- the exponential weights at `γ^P = γ_P / 2` dominate those at `γ_w ≤ γ^P`
  have mono : ∀ {a a' d : ℝ}, 0 ≤ a → a ≤ a' → 0 ≤ d →
      a * Real.exp (-(γ / 2 * d)) ≤ a' * Real.exp (-(γw * d)) := fun ha haa hd ↦
    mul_le_mul haa (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hγw hd)))
      (Real.exp_pos _).le (ha.trans haa)
  have hroot : IsPrimitiveKernelOn (sliceBasisSites L N) (sliceBasisSites L N)
      (weakenedSliceCovarianceRoot L M' K' k b fun c ↦ σ' (.inr c)) Cw γw := fun Υ Υ' ↦ by
    have h := hRt N M' K' k hN' hM' R hR hRγ' (fun c ↦ σ' (.inr c)) (fun a ↦ hσ' _) Υ Υ'
    rw [neg_mul] at h ⊢
    exact h.trans (mono hR0 hCw (Nat.cast_nonneg _))
  have hz' : ∀ Υ, ‖((z Υ : ℝ) : ℂ)‖ ≤ p₀ := fun Υ ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hz Υ
  -- the three bounds `C_w² c_γ² c_C p₀ ≤ ½ e^{-ε/2}`
  have hX : 0 ≤ Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) := by positivity
  have hb : Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * p₀ ≤ e ^ (-ε / 2) / 2 := by
    have h4 : e ^ (ε / 4) * e ^ (-ε / 4) = 1 := by
      rw [← Real.rpow_add he, show ε / 4 + -ε / 4 = 0 by ring, Real.rpow_zero]
    have h2' : e ^ (-ε / 4) * e ^ (-ε / 4) = e ^ (-ε / 2) := by
      rw [← Real.rpow_add he]
      congr 1
      ring
    have hpos : 0 < e ^ (-ε / 4) := Real.rpow_pos_of_pos he _
    calc Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * p₀
        ≤ Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * e ^ (-ε / 4) :=
          mul_le_mul_of_nonneg_left hp hX
      _ = (2 * Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * e ^ (ε / 4)) *
            (e ^ (-ε / 4) * e ^ (-ε / 4)) / 2 := by
          linear_combination (-(Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * e ^ (-ε / 4))) * h4
      _ ≤ 1 * (e ^ (-ε / 4) * e ^ (-ε / 4)) / 2 := by gcongr
      _ = e ^ (-ε / 2) / 2 := by rw [one_mul, h2']
  refine IsLocallyRegular.mono ?_ subset_rfl hb hb hb
  unfold weakenedBasisFluctuation
  by_cases hn1 : n = 1
  · subst hn1
    have hM1 : 1 * M * K = 1 * (L * N) := by rw [one_mul, one_mul, hN]
    obtain ⟨hD0, hD1, hD2⟩ := hD (1 * (L * N)) (1 * M) K hM1 (by omega) R hR
      (fun c ↦ σ' (.inl c)) (fun a ↦ hσ' _)
    exact isLocallyRegular_weakenedFluctuation_one_mulVec_of_row hL k b hCw0 hcγ hp₀
      (fun c ↦ σ' (.inl c)) (fun c ↦ σ' (.inr c))
      (fun y μ b' ↦ (hD0 y μ b').trans (mono hR0 hCw (norm_nonneg _)))
      (fun y μ α b' ↦ (hD1 y μ α b').trans (mono hR0 hCw (norm_nonneg _)))
      (fun y r hr μ α b' ↦ (hD2 y r hr μ α b').trans (mono (by positivity)
        (mul_le_mul_of_nonneg_right hCw (by positivity)) (norm_nonneg _)))
      hroot (fun y ↦ hω _) hρ (fun Υ ↦ (z Υ : ℂ)) hz'
  · obtain ⟨hW0, hW1, hW2⟩ := hW n (L * N) M K hn hN hM hK R hR hRγ (fun c ↦ σ' (.inl c))
      (fun a ↦ hσ' _)
    exact isLocallyRegular_weakenedFluctuation_mulVec_of_row hL hn1 k b hCw0 hcγ hp₀
      (fun c ↦ σ' (.inl c)) (fun c ↦ σ' (.inr c))
      (fun y μ j ↦ (hW0 y μ j.site j.dir).trans (mono (by positivity)
        (mul_le_mul_of_nonneg_right hCw (by positivity)) (norm_nonneg _)))
      (fun y α μ j ↦ (hW1 y μ α j.site j.dir).trans (mono (by positivity)
        (mul_le_mul_of_nonneg_right hCw (by positivity)) (norm_nonneg _)))
      (fun y r hr α μ j ↦ (hW2 y r hr μ α j.site j.dir).trans (mono (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCw (by positivity))
          (by positivity)) (norm_nonneg _)))
      hroot (fun y ↦ hω _) hρ (fun Υ ↦ (z Υ : ℂ)) hz'

section Reference

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction

variable {M : ℕ} {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B Bc : Type*}
  [DecidableEq B] [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N'))) (β : (Fin 3 → ZMod (L ^ k * N')) → B)
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc) (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **NLM1 eq:rgnl-F-bound with the reference chosen from the domains** (reduction of
[NL1, eq:rgnl-F-bound] to the FBM1 bounds `hbd`, `hcov` and the photon-field bound `hZ`, at
`ℓ₁ = L^k`): `weightedCoeffNorm_reconstructedSecondActivity_le` with its reference inputs `A₀`,
`ν_k`, `hA₀`, `hBA` discharged. For `𝒜 ∈ R̃_k^-` whose `M`-cubes are enlarged by
`R ≥ (3 s_c / 2 + 3 L ℓ₁ + ℓ₁ + 1) / ℓ₁` blocks, `𝒞 ∈ 𝔛_k` and a photon field with
`ℓ₁ |Z(σ')| ≤ ½ e^{-ε/2}` on the closed polydisc (`hZ`, which at the weakened fluctuation of the
box coordinates is `exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation`), the
reference of `exists_firstFamilies_reference` (one real cell connection and local gauges for all
`𝒞`, `Z`, `t`) gives `hA₀` and `‖𝒜 + 𝒞 + t Z - A₀‖ ≤ θ₁` on the contour disc at the distances
`θ₀ ℓ₁ = e^{-3/4+ε}`, `θ₁ ℓ₁ = e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4`. Hence
`‖F(Y)‖_{(C_T h_{k,1}/4; h/4; w_W)} ≤ 36 c_X² K₀² e^{1/4-5ε} e^{-(κ - 2κ₀ - 2) d_M(Y)}`.
The families are at the fine and coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}`
(`τ = τ_f + τ_c ∘ β₁`, `τ_c` real of length `Λ_c`); `ρ_c = e^{|q| Λ_c θ₁}` enters the constants
of the smallness conditions only (Divergences DEF-CHAMBER-HK-PHASE; at the source data
`ρ_c ≤ e^{1/4}`, `exp_abs_mul_coarseTransportLength_le`). At `τ_c = 0`, `Λ_c = 0` the families
are at coarse phases `1`. -/
theorem weightedCoeffNorm_chamberFiniteActivity_le
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))]
    [LinearOrder ((Fin 3 → ZMod N') × s)]
    [NeZero K'] {b κ ϑ C CV CC : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B (Fin 3 → ZMod N') Bc L b κ α ϑ C CV CC)
    (hcov : WeakenedCovarianceGaugeBounds γ w ρ B (Fin 3 → ZMod N') Bc L b κ ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁) (hNK : sc * K = L ^ k * N')
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ L ^ k * N') (hsc : 4 * (L * ℓ₁) < sc) {κd κ₀ r : ℝ}
      (hκd : 0 ≤ κd) (hκ₀ : 0 ≤ κ₀)
    (hrκ : Real.exp (κd + κ₀ + 3) ≤ r) (hℓ₁ : ℓ₁ = L ^ k)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * N')) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod (L ^ k * N')} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (L ^ k * N')) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ] ((Fin 3 → ZMod N') → ℂ))
    (Λc : ℝ)
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (hτcr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℝ) j,
      (τc (fun l ↦ (A l : ℂ)) j).im = 0)
    (hτcb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) j (ε' : ℝ),
      (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε')
    {θ₀ θ₁ : ℝ}
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : (Fin 3 → ZMod N') → (Fin 3 → ZMod N') → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {cγ : ℝ} (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ)
    {cube : (Fin 3 → ZMod N') → Fin 3 → ZMod K}
    (hcubeβ : ∀ x, cube (β₁ x) = cubeIndex sc K x) {e ε CT R θ : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200) (hM : (1 : ℝ) ≤ M)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (hq : |q| = e) (hscM : (sc : ℝ) ≤ M * ℓ₁) (hΛL : Λ ≤ 3 * (L * ℓ₁))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) (hθ₀ℓ : θ₀ * ℓ₁ = e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hcard : ∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) (hs4 : Fintype.card s ≤ 4)
    (hG₁ : 16 * (Polymer.sizeConst * cγ * (Real.exp (|q| * (Λc * θ₁)) ^ 2 * (|a| * b' ^ 2 *
        (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) * (2 ^ 6 * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D)) * (Real.exp (κd + κ₀ + 3))⁻¹)) * CT ^ 2 * M ^ 3 *
      e ^ (ε / 2) ≤ 1)
    (hsJ : 32 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) * CT *
      e ^ (3 * ε / 2) ≤ 1) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    {A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ}
    (hA : A ∈ splitGaugeDomain (L ^ k) N' M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hCc : Cc ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    {Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ}
    (hZ : ∀ σ', (∀ i, ‖σ' i‖ ≤ r) →
      IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
        (Zf σ'))
    {V V' : Matrix s s ℂ} (hV : ∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) (hV' : ∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) (L ^ k) N' M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ U)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hE : IsAnalyticOn U E)
    (hnorm : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κd (Polymer.size K) (connectionDomain (ι := Fin 3) (L ^ k) N' M R θ
        (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)))
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hy : ∀ X, weightedCoeffNorm
      (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
        32 * M ^ 3 * e ^ (1 / 4 - 8 * ε))
    (hy1 : ∀ X, y X ≠ 0 → ∃ c, X = {c})
    (hZf : ∀ l, Differentiable ℂ fun σ' ↦ Zf σ' l)
    (hEe : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))
    (hye : ∀ X, y X ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))
    (hLK : L * K' = K) (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected)
    {R' : ℝ} (hR'r : R' ≤ r)
    (hR' : Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ R' - 1)
    (hκ : Polymer.decay₀ ≤ κd - Polymer.decay₀ - 1)
    {wW : ℝ} (hwW : 0 < wW) (hwW7 : wW ≤ 7)
    (hCW : 112 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) *
      max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
        Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1) * e ^ (2 * ε) ≤ 3)
    {ν' : ℝ} (hν' : 0 ≤ ν') (hvol : ν' * (48 * sc ^ 3) = M ^ 3) {m' : ℂ}
    (hm' : ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε))
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (hL : Odd L) (hL1 : 1 < L) (hN' : 1 < N')
    (hR : (3 * sc / 2 + 3 * (L * ℓ₁) + ℓ₁ + 1) / ℓ₁ ≤ R) {bT μT hT b₀ : ℝ} (hb₀ : 0 < b₀)
    (hbT : b₀ ≤ bT) (hμ0 : 0 ≤ μT)
    (hμ1 : μT ≤ 1)
    (hhT : |hT| ≤ 1) (hCTdef : reconstructionRowConstant L b₀ = CT)
    (Y : Finset (Fin 3 → ZMod K))
    (hY : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (Y : Set (Fin 3 → ZMod K))).Connected) :
    weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod N') × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2))).reindex toLex)
      (fun g ↦ Sum.elim (fun _ ↦ wW) (legWeight (CT * e ^ (-1 / 4 : ℝ) / 4)
        (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4)) (ofLex g))
      (chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν' m'
        E y 𝒳 Zf (A, Cc) Y) ≤
      36 * Polymer.sizeConst ^ 2 * Polymer.count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
        Real.exp (-(κd - 2 * Polymer.decay₀ - 2) *
          (EuclideanSpace.torusFreeTreeLength K Y).toReal) := by
  subst hℓ₁
  have hn : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (L ^ k)
  have hM0 : 0 < M := by exact_mod_cast zero_lt_one.trans_le hM
  obtain ⟨A₀, ν, θ₀', θ₁', -, hA₀, hθ₀n, hθ₁n, href⟩ :=
    exists_firstFamilies_reference (K := K) (L := L) he
      (isSplitGaugeRegular_of_mem_splitGaugeDomain hA) hM0 hNK hR p hp
  have hθ₀le : θ₀' ≤ θ₀ := le_of_mul_le_mul_right (hθ₀n.trans hθ₀ℓ.ge) hn
  have hθ₁le : θ₁' ≤ θ₁ := le_of_mul_le_mul_right (hθ₁n.trans hθ₁ℓ.ge) hn
  have hθ₀ : 0 ≤ θ₀ :=
    le_of_mul_le_mul_right (by rw [zero_mul, hθ₀ℓ]; exact (Real.rpow_pos_of_pos he _).le) hn
  have hR1 : 1 ≤ R := by
    refine le_trans ?_ hR
    rw [le_div_iff₀ hn, one_mul]
    have h3 : (0 : ℝ) ≤ 3 * (sc : ℝ) / 2 + 3 * ((L : ℝ) * ((L ^ k : ℕ) : ℝ)) := by positivity
    linarith only [h3]
  exact weightedCoeffNorm_reconstructedSecondActivity_le
      (γ := γ) (w := w) (ρ := ρ) (p := p) (β := β) (β₁ := β₁) (m := m) (Γ := Γ) (τ := τ) (π := π)
      (q := q) (a := a) (b' := b') (α := α) (ℓ₁ := L ^ k) (A₀ := A₀) (ν := ν) (hθ₀ := hθ₀)
      (hA₀ := fun k x μ hx ↦ (hA₀ k x μ hx).trans hθ₀le)
      (hBA := fun σ' hσ' t ht c ↦
        (href (isDifferenceBounded_of_mem_differenceDomain hCc) (hZ σ' hσ') t ht c).trans hθ₁le)
      (hα0 := hα0) (hα1 := hα1) (hC := hC) (hbd := hbd) (hcov := hcov) (hp := hp) (hβt := hβt)
      (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ := hΓ) (hΓΓ := hΓΓ) (hb' := hb') (hc' := hc') (hdy := hdy)
      (hfy := hfy) (hcy := hcy) (hdi := hdi) (hfi := hfi) (hci := hci) (hm0 := hm0) (hm1 := hm1)
      (hNK := hNK) (hdvd := hdvd) (hodd := hodd) (hN3 := hN3) (hsc := hsc) (hκd := hκd) (hκ₀ := hκ₀)
      (hrκ := hrκ) (hQPQ := hQPQ) (hΛ := hΛ) (hctr := hctr) (hτd := hτd) (hτr := hτr) (hτb := hτb)
      (τf := τf) (τc := τc) (Λc := Λc) (hfr := hfr) (hτcr := hτcr) (hτcb := hτcb)
      (hey := hey) (hei := hei) (h1 := h1) (hvG := hvG) (hrq := hrq) (hd := hd) (htri := htri)
      (hπ := hπ) (hcγ := hcγ) (hcubeβ := hcubeβ) (he := he) (he1 := he1) (hε := hε) (hε' := hε')
      (hM := hM) (hsmall := hsmall) (hq := hq) (hscM := hscM) (hΛL := hΛL) (h160 := h160)
      (hθ₀ℓ := hθ₀ℓ.le) (hθ₁ℓ := hθ₁ℓ.le) (hcard := hcard) (hs4 := hs4)
      (hG₁ := hG₁) (hsJ := hsJ)
      (hcharge := hcharge) (hA := hA) (hCc := hCc) (hZ := hZ) (hV := hV) (hV' := hV')
      (hdomU := hdomU) (hE := hE) (hnorm := hnorm) (hy := hy) (hy1 := hy1) (hZf := hZf) (hEe := hEe)
      (hye := hye) (hLK := hLK) (𝒳 := 𝒳) (h𝒳 := h𝒳) (hR'r := hR'r) (hR' := hR') (hκ := hκ)
      (hwW := hwW) (hwW7 := hwW7)
      (hCW := hCW) (hν' := hν')
      (hvol := hvol) (hm' := hm') (hw := hw)
      (hγ := hγ) (hγγ := hγγ) (hw3 := hw3) (hρ1 := hρ1) (hL := hL) (hL1 := hL1) (hN' := hN')
      (hR := hR1) (hb₀ := hb₀) (hbT := hbT) (hμ0 := hμ0) (hμ1 := hμ1) (hhT := hhT)
      (hCTdef := hCTdef) (Y := Y) (hY := hY)

end Reference

/-- **The weighted coefficient norm is monotone in the weights** (home:
`Mathlib/LinearAlgebra/ExteriorAlgebra/WeightedNorm`): `0 ≤ w ≤ w'` gives
`‖x‖_w ≤ ‖x‖_{w'}`. -/
theorem _root_.ExteriorAlgebra.weightedCoeffNorm_mono {R E I : Type*} [SeminormedCommRing R]
    [AddCommGroup E] [Module R E] [Fintype I] [LinearOrder I] {b : Module.Basis I R E}
    {w w' : I → ℝ} (hw : 0 ≤ w) (hww : w ≤ w') (x : ExteriorAlgebra R E) :
    ExteriorAlgebra.weightedCoeffNorm b w x ≤ ExteriorAlgebra.weightedCoeffNorm b w' x :=
  Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun i _ ↦ hw i) fun i _ ↦ hww i) (norm_nonneg _)

section Scaled

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction

variable {M : ℕ} {L k Kc K' sc : ℕ} [NeZero L] [NeZero M] [NeZero Kc] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {B Bc : Type*}
  [DecidableEq B] [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
  (β : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → B)
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
  (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * (M * K'))) → Bc) (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The `hFb` premise of `activityNorm_reblockFamily_chamberFluctuationLogarithm_le` from the
domains** (reduction of [NL1, eq:rgnl-F-bound] at the weakened photon fluctuation of the box
coordinates to the FBM1 bounds `hbd`, `hcov` and the box bound `hZbox`, which is the conclusion of
`exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation` at `n = L^k`, `N = M K'`,
`M' = M`): for `𝒜 ∈ R̃_k^-`, `𝒞 ∈ 𝔛_k`, a connected `Y`, a box coordinate `z ∈ [-p₀, p₀]` and a
weight `w_l ≤ (C_T h_{k,1}/4; h/4)`, the localized fluctuation activity at
`Z = H(s) C C^{1/2}(s') z` has
`‖F(Y)‖_{(w_l; w_W)} ≤ 36 c_X² K₀² e^{1/4-5ε} e^{-(κ - 2κ₀ - 2) d_M(Y)}`
(`weightedCoeffNorm_chamberFiniteActivity_le`; `hZf` from
`differentiable_weakenedBasisFluctuation_apply`, `M ≥ 1` and `N > 1` from `NeZero M`, `L > 1`).
The families are at the fine and coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}`
(`τ = τ_f + τ_c ∘ β₁`, `τ_c` real of length `Λ_c`); `ρ_c = e^{|q| Λ_c θ₁}` enters the constants
of the smallness conditions only (Divergences DEF-CHAMBER-HK-PHASE; at the source data
`ρ_c ≤ e^{1/4}`, `exp_abs_mul_coarseTransportLength_le`). At `τ_c = 0`, `Λ_c = 0` the families
are at coarse phases `1`. -/
theorem weightedCoeffNorm_chamberFiniteActivity_weakenedBasisFluctuation_le
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)]
    {b κ ϑ C CV CC : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B (Fin 3 → ZMod (L * (M * K'))) Bc L b κ α ϑ C CV CC)
    (hcov : WeakenedCovarianceGaugeBounds γ w ρ B (Fin 3 → ZMod (L * (M * K'))) Bc L b κ ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
      SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {c' : ℝ} (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁) (hNK : sc * (L * Kc) = L ^ k * (L *
      (M * K')))
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K'))) (hsc : 4 * (L * ℓ₁) < sc) {κd κ₀ r : ℝ}
      (hκd : 0 ≤ κd) (hκ₀ : 0 ≤ κ₀)
    (hrκ : Real.exp (κd + κ₀ + 3) ≤ r) (hℓ₁ : ℓ₁ = L ^ k)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) →
      Fin 3 → ZMod (L ^ k * (L * (M * K')))} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
      ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (Λc : ℝ)
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (hτcr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
      (τc (fun l ↦ (A l : ℂ)) j).im = 0)
    (hτcb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
      (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε')
    {θ₀ θ₁ : ℝ}
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : (Fin 3 → ZMod (L * (M * K'))) → (Fin 3 → ZMod (L * (M * K'))) → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {cγ : ℝ} (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ)
    {cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod (L * Kc)}
    (hcubeβ : ∀ x, cube (β₁ x) = cubeIndex sc (L * Kc) x) {e ε CT R θ : ℝ} (he : 0 < e) (he1 : e ≤
      1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (hq : |q| = e) (hscM : (sc : ℝ) ≤ M * ℓ₁) (hΛL : Λ ≤ 3 * (L * ℓ₁))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) (hθ₀ℓ : θ₀ * ℓ₁ = e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hcard : ∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) (hs4 : Fintype.card s ≤ 4)
    (hG₁ : 16 * (Polymer.sizeConst * cγ * (Real.exp (|q| * (Λc * θ₁)) ^ 2 * (|a| * b' ^ 2 *
        (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) * (2 ^ 6 * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D)) * (Real.exp (κd + κ₀ + 3))⁻¹)) * CT ^ 2 * M ^ 3 *
      e ^ (ε / 2) ≤ 1)
    (hsJ : 32 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) * CT *
      e ^ (3 * ε / 2) ≤ 1) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    {A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}
    (hA : A ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M R θ ((1 - e ^ ε) *
      connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hCc : Cc ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {p₀ : ℝ}
    (hZbox : ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
      (∀ c, |z c| ≤ p₀) → ∀ σ' : (Fin 3 → ZMod (L * Kc)) ⊕ (Fin 3 → ZMod K') → ℂ,
        (∀ i, ‖σ' i‖ ≤ r) → IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2)
          (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (weakenedBasisFluctuation (L ^ k) L M (L *
            Kc) M K' k bE z σ'))
    {V V' : Matrix s s ℂ} (hV : ∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) (hV' : ∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)) ⊆ U)
    {E : Finset (Fin 3 → ZMod (L * Kc)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M *
      K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ)}
    (hE : IsAnalyticOn U E)
    (hnorm : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κd (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R θ
        (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)))
    {y : Finset (Fin 3 → ZMod (L * Kc)) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)}
    (hy : ∀ X, weightedCoeffNorm
      (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
        32 * M ^ 3 * e ^ (1 / 4 - 8 * ε))
    (hy1 : ∀ X, y X ≠ 0 → ∃ c, X = {c})
    (hEe : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)))
    (hye : ∀ X, y X ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)))
    (hLK : L * K' = (L * Kc)) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc))))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected)
    {R' : ℝ} (hR'r : R' ≤ r)
    (hR' : Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ R' - 1)
    (hκ : Polymer.decay₀ ≤ κd - Polymer.decay₀ - 1)
    {wW : ℝ} (hwW : 0 < wW) (hwW7 : wW ≤ 7)
    {wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 →
      ℝ} (hwl0 : 0 ≤ wl)
    (hwl : wl ≤ legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4))
    (hCW : 112 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) *
      max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
        Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1) * e ^ (2 * ε) ≤ 3)
    {ν' : ℝ} (hν' : 0 ≤ ν') (hvol : ν' * (48 * sc ^ 3) = M ^ 3) {m' : ℂ}
    (hm' : ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε))
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (hL : Odd L) (hL1 : 1 < L)
    (hR : (3 * sc / 2 + 3 * (L * ℓ₁) + ℓ₁ + 1) / ℓ₁ ≤ R) {bT μT hT b₀ : ℝ} (hb₀ : 0 < b₀)
    (hbT : b₀ ≤ bT) (hμ0 : 0 ≤ μT)
    (hμ1 : μT ≤ 1)
    (hhT : |hT| ≤ 1) (hCTdef : reconstructionRowConstant L b₀ = CT)
    (Y : Finset (Fin 3 → ZMod (L * Kc)))
    (hY : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    (z : ∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
      Set.Icc (-p₀) p₀) :
    weightedCoeffNorm (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2))).reindex toLex)
      (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
      (chamberFiniteActivity γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a b' α ℓ₁ c' V V' bT μT hT ν' m'
        E y 𝒳 (weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ)) (A, Cc)
        Y) ≤
      36 * Polymer.sizeConst ^ 2 * Polymer.count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
        Real.exp (-(κd - 2 * Polymer.decay₀ - 2) *
          Polymer.size (L * Kc) Y) := by
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
  have hN' : 1 < L * (M * K') :=
    lt_of_lt_of_le hL1 (Nat.le_mul_of_pos_right _ (NeZero.pos (M * K')))
  refine (weightedCoeffNorm_mono ?_ ?_ _).trans
    (weightedCoeffNorm_chamberFiniteActivity_le
      (γ := γ) (w := w) (ρ := ρ) (p := p) (β := β) (β₁ := β₁) (m := m) (Γ := Γ) (τ := τ) (π := π)
      (q := q) (a := a) (b' := b') (α := α) (ℓ₁ := ℓ₁)
      (Zf := weakenedBasisFluctuation (L ^ k) L M (L * Kc) M K' k bE fun c ↦ (z c : ℝ))
      (hα0 := hα0) (hα1 := hα1) (hC := hC) (hbd := hbd) (hcov := hcov) (hp := hp) (hβt := hβt)
      (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ := hΓ) (hΓΓ := hΓΓ) (hb' := hb') (hc' := hc') (hdy := hdy)
      (hfy := hfy) (hcy := hcy) (hdi := hdi) (hfi := hfi) (hci := hci) (hm0 := hm0) (hm1 := hm1)
      (hNK := hNK) (hdvd := hdvd) (hodd := hodd) (hN3 := hN3) (hsc := hsc) (hκd := hκd)
      (hκ₀ := hκ₀) (hrκ := hrκ) (hℓ₁ := hℓ₁) (hQPQ := hQPQ) (hΛ := hΛ) (hctr := hctr) (hτd := hτd)
      (τf := τf) (τc := τc) (Λc := Λc) (hfr := hfr) (hτcr := hτcr) (hτcb := hτcb)
      (hτr := hτr) (hτb := hτb) (hey := hey) (hei := hei) (h1 := h1) (hvG := hvG) (hrq := hrq)
      (hd := hd) (htri := htri) (hπ := hπ) (hcγ := hcγ) (hcubeβ := hcubeβ) (he := he) (he1 := he1)
      (hε := hε) (hε' := hε') (hM := hM) (hsmall := hsmall) (hq := hq) (hscM := hscM) (hΛL := hΛL)
      (h160 := h160) (hθ₀ℓ := hθ₀ℓ) (hθ₁ℓ := hθ₁ℓ) (hcard := hcard) (hs4 := hs4) (hG₁ := hG₁)
      (hsJ := hsJ) (hcharge := hcharge) (hA := hA) (hCc := hCc)
      (hZ := fun σ' hσ' ↦ hZbox _ (fun c ↦ abs_le.2 (z c).2) σ' hσ') (hV := hV) (hV' := hV')
      (hdomU := hdomU) (hE := hE) (hnorm := hnorm) (hy := hy) (hy1 := hy1)
      (hZf := fun l ↦ differentiable_weakenedBasisFluctuation_apply k bE _ l)
      (hEe := hEe) (hye := hye) (hLK := hLK) (𝒳 := 𝒳) (h𝒳 := h𝒳) (hR'r := hR'r) (hR' := hR')
      (hκ := hκ) (hwW := hwW) (hwW7 := hwW7) (hCW := hCW) (hν' := hν') (hvol := hvol) (hm' := hm')
      (hw := hw) (hγ := hγ) (hγγ := hγγ) (hw3 := hw3) (hρ1 := hρ1) (hL := hL) (hL1 := hL1)
      (hN' := hN') (hR := hR) (hb₀ := hb₀) (hbT := hbT) (hμ0 := hμ0) (hμ1 := hμ1) (hhT := hhT)
      (hCTdef := hCTdef) (Y := Y) (hY := hY))
  · intro g
    rcases h : ofLex g with i | j
    · simpa only [Pi.zero_apply, h, Sum.elim_inl] using hwW.le
    · simpa only [Pi.zero_apply, h, Sum.elim_inr] using hwl0 j
  · intro g
    rcases h : ofLex g with i | j
    · simp only [h, Sum.elim_inl, le_refl]
    · simpa only [h, Sum.elim_inr] using hwl j

open Polymer SimpleGraph MeasureTheory EuclideanSpace ExteriorAlgebra.WeightedEven

/-- **The parametrix halo fits the source's enlargement `R = L M`** (QED3.tex:5861–5863 at
31a47c5: `□†` is the `M`-cube enlarged by `LM`): for cubes of side `s_c ≤ M ℓ₁`, `ℓ₁ ≥ 1`,
`L ≥ 3` and `M ≥ L²` (QED3.tex:10243), the halo of `exists_firstFamilies_reference` satisfies
`(3 s_c / 2 + 3 L ℓ₁ + ℓ₁ + 1) / ℓ₁ ≤ 3M/2 + 3L + 2 ≤ L M`. -/
theorem halo_div_le_mul {L M ℓ₁ sc : ℝ} (hℓ₁ : 1 ≤ ℓ₁) (hL : 3 ≤ L) (hLM : L ^ 2 ≤ M)
    (hscM : sc ≤ M * ℓ₁) : (3 * sc / 2 + 3 * (L * ℓ₁) + ℓ₁ + 1) / ℓ₁ ≤ L * M := by
  have hℓ₀ : 0 < ℓ₁ := zero_lt_one.trans_le hℓ₁
  have h1 : (L - 3 / 2) * L ^ 2 ≤ (L - 3 / 2) * M :=
    mul_le_mul_of_nonneg_left hLM (by linarith only [hL])
  have h2 : 3 * L + 2 ≤ (L - 3 / 2) * L ^ 2 := by nlinarith only [hL]
  have h3 : 3 * M / 2 + 3 * L + 2 ≤ L * M := by linarith only [h1, h2]
  rw [div_le_iff₀ hℓ₀]
  nlinarith only [h3, hscM, hℓ₁, hℓ₀]

/-- **The norm clause of [NL1, Proposition 8.1] from the domains** (reduction of the norm bound of
prop:rgnl-scaled-correction, `‖E_k^*(m, 𝓔)‖_{k+1} ≤ e^{1/4-6ε}`, to the FBM1 bounds `hbd`, `hcov`,
the photon box bound `hZbox` and NLM1's input bounds at given constants):
`activityNorm_reblockFamily_chamberFluctuationLogarithm_le` with its premise `hFb` discharged by
`weightedCoeffNorm_chamberFiniteActivity_weakenedBasisFluctuation_le` at every scaled pair
`(𝒜_L, 𝒞_L) = scale ζ ∈ R̃_k^- × 𝔛_k` (`hdom`: the domain inclusions
eq:rg-scaled-domain-inclusion). The domains are at the source's enlargement `R = L M`
(`connectionDomain`, QED3.tex:5861–5863) with `M ≥ L²` (QED3.tex:10243); the parametrix halo is
derived (`halo_div_le_mul`). The instance at the `∃` constants
(`exists_weakenedFamiliesC_covariance_spec_of_gauge`,
`exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation`) under scale-uniform
small-charge conditions, in the incoming `(m, 𝓔)` and with the Lipschitz clause, is
`exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le` (CouplingLipschitz).
The FBM1 smallness `h1` is the scale-uniform `C_V |q| (ℓ₁ + Λ) θ₀ C ≤ 1/2` (links within `|q| θ₀`,
block phases within `ℓ₁ δ`; FBM1's `4 C_V a' ē₀^ε ≤ 1`).
The families are at the fine and coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}`
(`τ = τ_f + τ_c ∘ β₁`, `τ_c` real of length `Λ_c`); `ρ_c = e^{|q| Λ_c θ₁}` enters the constants
of the smallness conditions only (Divergences DEF-CHAMBER-HK-PHASE; at the source data
`ρ_c ≤ e^{1/4}`, `exp_abs_mul_coarseTransportLength_le`). At `τ_c = 0`, `Λ_c = 0` the families
are at coarse phases `1`. -/
theorem activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_domains
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (c' : ℝ)
    (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod (L * Kc)) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod (L * Kc)) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Kc)))) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))] (hwW : 1 ≤ wW)
    (blk : (Fin 3 → ZMod (L * (M * K'))) × s → Fin 3 → ZMod (L * Kc))
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * Kc))
    {𝒴 : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {D' : Type*} [NormedAddCommGroup D'] [NormedSpace ℂ D']
    (scale : D' → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))
    {dom' : Set D'}
    (hsK : sc * (L * Kc) = L ^ k * (L * (M * K')))
    (hblk : ∀ v d, π (β₁ d) = π v.1 → ∃ d', cubeIndex sc (L * Kc) d' = blk v ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    (hL : Odd L) (hMK : M * (L * Kc) = L * (M * K'))
    (hlblk : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * Kc) x = lblk Υ)
    {b κ ϑ C CV CC : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B (Fin 3 → ZMod (L * (M * K'))) Bc L b κ α ϑ C CV CC)
    (hcov : WeakenedCovarianceGaugeBounds γ w ρ B (Fin 3 → ZMod (L * (M * K'))) Bc L b κ ϑ C CV CC)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hβt : IsTorusBlocks (L * ℓ₁) β) (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s) (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
      SignedPerm (Fin 3) ↦ β v.1) 1 *
      blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) (hb' : 0 < b') (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤
      b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b')
    (hci : κ / ℓ₁ ≤ a * b') (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hN3 : 3 * sc + L * ℓ₁ ≤ L ^ k * (L * (M * K'))) (hsc : 4 * (L * ℓ₁) < sc) {κd κ₀ r : ℝ}
      (hκ₀ : 0 ≤ κ₀)
    (hrκ : Real.exp (κd + κ₀ + 3) ≤ r) (hℓ₁ : ℓ₁ = L ^ k)
    (hQPQ : ∀ ψ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂˣ,
      blockLiftUnits (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦ β₁ v.1) ψ *
        blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) ×
          SignedPerm (Fin 3) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {ctr : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L ^ k * (L * (M *
      K')))} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v, τ (fun l ↦
      ((f ((linkEquiv.symm l).1 +
        p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
      ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (Λc : ℝ)
    (hfr : ∀ A v, τ A v = τf A v + τc A (β₁ v.1))
    (hτcr : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
      (τc (fun l ↦ (A l : ℂ)) j).im = 0)
    (hτcb : ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
      (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε')
    {θ₀ θ₁ : ℝ}
    {e₀ : ℝ} (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e₀) (hei : |a * b'| ≤ e₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 *
        (|ρ| + 1)))) + 4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ 5 * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) *
        (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last 3)| / 2 * (|ρ| + 1)))) +
        4 * e₀ * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : (Fin 3 → ZMod (L * (M * K'))) → (Fin 3 → ZMod (L * (M * K'))) → ℝ} {D : ℝ}
    (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {Rπ : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ Rπ)
    {cγ : ℝ} (hcγ : ∀ y, ∑ y', Real.exp (-(ϑ * dY y y')) ≤ cγ)
    {cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod (L * Kc)}
    (hcubeβ : ∀ x, cube (β₁ x) = cubeIndex sc (L * Kc) x) {e ε CT θ : ℝ} (he : 0 < e) (he1 : e ≤
      1)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hsmall : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1)
    (hq : |q| = e) (hscM : (sc : ℝ) ≤ M * ℓ₁) (hΛL : Λ ≤ 3 * (L * ℓ₁))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) (hθ₀ℓ : θ₀ * ℓ₁ = e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hcard : ∀ c, (#(univ.filter fun y ↦ cube y = c) : ℝ) ≤ M ^ 3) (hs4 : Fintype.card s ≤ 4)
    (hG₁ : 16 * (Polymer.sizeConst * cγ * (Real.exp (|q| * (Λc * θ₁)) ^ 2 * (|a| * b' ^ 2 *
        (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) * (2 ^ 6 * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D)) * (Real.exp (κd + κ₀ + 3))⁻¹)) * CT ^ 2 * M ^ 3 *
      e ^ (ε / 2) ≤ 1)
    (hsJ : 32 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) * CT *
      e ^ (3 * ε / 2) ≤ 1) (hcharge : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    (hZbox : ∀ z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
      (∀ c, |z c| ≤ p₀) → ∀ σ' : (Fin 3 → ZMod (L * Kc)) ⊕ (Fin 3 → ZMod K') → ℂ,
        (∀ i, ‖σ' i‖ ≤ r) → IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2)
          (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (weakenedBasisFluctuation (L ^ k) L M (L *
            Kc) M K' k bE z σ'))
    (hV : ∀ σ, ∑ τ, ‖V σ τ‖ ≤ 1) (hV' : ∀ σ, ∑ τ, ‖V' σ τ‖ ≤ 1)
    {U : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (hdomU : connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M (L * M) θ
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U)
    (hE : IsAnalyticOn U E)
    (hnorm : activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)))
      κd (Polymer.size (L * Kc)) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        (L * M) θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) E ≤ ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)))
    (hy : ∀ X, weightedCoeffNorm
      (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2))
      (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
        32 * M ^ 3 * e ^ (1 / 4 - 8 * ε))
    (hy1 : ∀ X, y X ≠ 0 → ∃ c, X = {c})
    (hEe : ∀ X ζ, E X ζ ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)))
    (hye : ∀ X, y X ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)))
    (h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce (X : Set (Fin 3 → ZMod (L *
        Kc)))).Connected)
    {R' : ℝ} (hR'r : R' ≤ r)
    (hR' : Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ R' - 1)
    (hwW7 : wW ≤ 7)
    (hwl : wl ≤ legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4))
    (hCW : 112 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * r ^ 27 *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) *
      max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
        Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1) * e ^ (2 * ε) ≤ 3)
    (hν' : 0 ≤ ν') (hvol : ν' * (48 * sc ^ 3) = M ^ 3)
    (hm' : ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε))
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (hL1 : 1 < L)
    (hLM : L ^ 2 ≤ M) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hbT : b₀ ≤ bT) (hμ0 : 0 ≤ μT)
    (hμ1 : μT ≤ 1)
    (hhT : |hT| ≤ 1) (hCTdef : reconstructionRowConstant L b₀ = CT)
    (hκ : 7 * decay₀ + 7 ≤ κd)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    {Λp : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (hΛp : ∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (Y : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {𝒳' : Finset (Finset (Fin 3 → ZMod (L * Kc)))}
    (h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * Kc))).induce
      (X : Set (Fin 3 → ZMod (L * Kc)))).Connected)
    {J : Type*} [Fintype J] [LinearOrder J]
    (f : (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (J → ℂ))
    {w' : J → ℝ} (hw' : 0 ≤ w')
    (hf : ∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
      (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ
        (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2) g))) ≤ wl g)
    (hLκ : κd ≤ L * (κd - 6 * decay₀ - 4) - 1)
    (hcSL : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * L ^ 3 * e ^ ε ≤ 1)
    (hdom : ∀ ζ ∈ dom', (scale ζ).1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M (L * M) θ
      ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
      ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
      (scale ζ).2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) :
    activityNorm w' κd (size Kc) dom' (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L Kc)) f
      scale (fun X ζ ↦ chamberFluctuationLogarithm γ w ρ p β₁ m Γ τf π (expPhaseC q τc) q a
        b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ≤
      ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
  have hwW0 : 0 < wW := zero_lt_one.trans_le hwW
  have hd0 : (0 : ℝ) ≤ decay₀ := decay₀_nonneg
  have hκd : 0 ≤ κd := by linarith only [hκ, hd0]
  have hκ' : decay₀ ≤ κd - decay₀ - 1 := by linarith only [hκ, hd0]
  have hsc0 : 0 < sc := lt_of_le_of_lt (Nat.zero_le _) hsc
  have hLK : L * K' = L * Kc := by
    have h := hMK
    rw [Nat.mul_left_comm L M K'] at h
    exact (Nat.eq_of_mul_eq_mul_left (NeZero.pos M) h).symm
  have hwl0 : 0 ≤ wl := fun j ↦ ((Fact.out : ∀ j, 0 < wl j) j).le
  have hL3 : 3 ≤ L := by rcases hL with ⟨j, hj⟩; omega
  have hR : (3 * sc / 2 + 3 * (L * ℓ₁) + ℓ₁ + 1) / ℓ₁ ≤ (L : ℝ) * M :=
    halo_div_le_mul (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ₁))
      (by exact_mod_cast hL3) (by exact_mod_cast hLM) hscM
  exact activityNorm_reblockFamily_chamberFluctuationLogarithm_le
      (γ := γ) (w := w) (ρ := ρ) (p := p) (β₁ := β₁) (m := m) (Γ := Γ) (τ := τf) (π := π)
      (ψc := expPhaseC q τc) (q := q)
      (a := a) (b' := b') (α := α) (ℓ₁ := ℓ₁) (c' := c') (V := V) (V' := V') (bT := bT) (μT := μT)
      (hT := hT) (ν' := ν') (m' := m') (E := E) (y := y) (𝒳 := 𝒳) (b := bE) (p₀ := p₀) (wW := wW)
      (wl := wl) (hwW := hwW) (blk := blk) (lblk := lblk) (h𝒴 := h𝒴) (scale := scale) (hsK := hsK)
      (hsc := hsc0) (hblk := hblk) (hL := hL) (hMK := hMK) (hlblk := hlblk) (hκ := hκ) (he := he)
      (hcS := hcS) (hΛ := hΛp) (h𝒳' := h𝒳') (f := f) (hw' := hw') (hf := hf) (hLκ := hLκ)
      (hcSL := hcSL)
      (hFb := fun ζ hζ Y hY z ↦
      weightedCoeffNorm_chamberFiniteActivity_weakenedBasisFluctuation_le
        (γ := γ) (w := w) (ρ := ρ) (p := p) (β := β) (β₁ := β₁) (m := m) (Γ := Γ) (τ := τ) (π := π)
        (q := q) (a := a) (b' := b') (α := α) (ℓ₁ := ℓ₁) (hα0 := hα0) (hα1 := hα1) (hC := hC)
        (hbd := hbd) (hcov := hcov) (hp := hp) (hβt := hβt) (hβ₁t := hβ₁t) (hL₁ := hL₁) (hΓ := hΓ)
        (hΓΓ := hΓΓ) (hb' := hb') (hc' := hc') (hdy := hdy) (hfy := hfy) (hcy := hcy) (hdi := hdi)
        (hfi := hfi) (hci := hci) (hm0 := hm0) (hm1 := hm1) (hNK := hsK) (hdvd := hdvd)
        (hodd := hodd) (hN3 := hN3) (hsc := hsc) (hκd := hκd) (hκ₀ := hκ₀) (hrκ := hrκ)
        (hℓ₁ := hℓ₁) (hQPQ := hQPQ) (hΛ := hΛ) (hctr := hctr) (hτd := hτd) (hτr := hτr)
        (τf := τf) (τc := τc) (Λc := Λc) (hfr := hfr) (hτcr := hτcr) (hτcb := hτcb)
        (hτb := hτb) (hey := hey) (hei := hei) (h1 := h1) (hvG := hvG) (hrq := hrq) (hd := hd)
        (htri := htri) (hπ := hπ) (hcγ := hcγ) (hcubeβ := hcubeβ) (he := he) (he1 := he1)
        (hε := hε) (hε' := hε') (hsmall := hsmall) (hq := hq) (hscM := hscM) (hΛL := hΛL)
        (h160 := h160) (hθ₀ℓ := hθ₀ℓ) (hθ₁ℓ := hθ₁ℓ) (hcard := hcard) (hs4 := hs4) (hG₁ := hG₁)
        (hsJ := hsJ) (hcharge := hcharge) (hA := (hdom ζ hζ).1) (hCc := (hdom ζ hζ).2) (bE := bE)
        (hZbox := hZbox) (hV := hV) (hV' := hV') (hdomU := hdomU) (hE := hE) (hnorm := hnorm)
        (hy := hy) (hy1 := hy1) (hEe := hEe) (hye := hye) (hLK := hLK) (𝒳 := 𝒳) (h𝒳 := h𝒳)
        (hR'r := hR'r) (hR' := hR') (hκ := hκ') (hwW := hwW0) (hwW7 := hwW7) (hwl0 := hwl0)
        (hwl := hwl) (hCW := hCW) (hν' := hν') (hvol := hvol) (hm' := hm') (hw := hw) (hγ := hγ)
        (hγγ := hγγ) (hw3 := hw3) (hρ1 := hρ1) (hL := hL) (hL1 := hL1) (hR := hR) (hb₀ := hb₀)
        (hbT := hbT) (hμ0 := hμ0) (hμ1 := hμ1) (hhT := hhT) (hCTdef := hCTdef) (Y := Y)
        (hY := h𝒴 Y hY) (z := z))

end Scaled

section Uniform

/-! ### The small-charge conditions at constants chosen before the scale

At `ℓ₁ = L^k`, `|q| = e`, `θ₀ ℓ₁ = e^{-3/4+ε}` and `θ₁ ℓ₁ = e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4`
(the reference distances of `exists_firstFamilies_reference`), every FBM1 smallness premise of
`activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_domains` follows from an inequality
whose constants do not depend on `k` (QED3.tex eq:constants-running-inventory at 31a47c5). -/

/-- **The reference distances in charge units**: `|q| θ₀ ℓ₁ ≤ e^ε`, `|q| θ₁ ℓ₁ ≤ 3 e^ε` and
`4 |q| ℓ₁ (θ₀ + θ₁) ≤ 16` for `0 < e ≤ 1`, `ε ≥ 0`. -/
theorem abs_mul_referenceDistance_le {q e ε ℓ₁ θ₀ θ₁ : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hε : 0 ≤ ε) (hℓ : 0 < ℓ₁) (hq : |q| = e) (hθ₀ℓ : θ₀ * ℓ₁ = e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4) :
    0 ≤ θ₀ ∧ 0 ≤ θ₁ ∧ |q| * θ₀ * ℓ₁ ≤ e ^ ε ∧ |q| * θ₁ * ℓ₁ ≤ 3 * e ^ ε ∧
      0 ≤ 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) ∧ 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) ≤ 16 := by
  have hm : ∀ y, ε ≤ 1 + y → e * e ^ y ≤ e ^ ε := fun y hy ↦ by
    calc e * e ^ y = e ^ (1 + y) := by rw [Real.rpow_add he, Real.rpow_one]
      _ ≤ e ^ ε := Real.rpow_le_rpow_of_exponent_ge he he1 hy
  have p1 := Real.rpow_pos_of_pos he (-3 / 4 + ε)
  have p2 := Real.rpow_pos_of_pos he (-1 + 2 * ε)
  have p3 := Real.rpow_pos_of_pos he (-3 / 4 + 4 * ε)
  have hε1 : e ^ ε ≤ 1 := Real.rpow_le_one he.le he1 hε
  have hθ₀ : 0 ≤ θ₀ := le_of_mul_le_mul_right (by rw [zero_mul, hθ₀ℓ]; exact p1.le) hℓ
  have hθ₁ : 0 ≤ θ₁ := le_of_mul_le_mul_right (by rw [zero_mul, hθ₁ℓ]; positivity) hℓ
  have h0 : |q| * θ₀ * ℓ₁ ≤ e ^ ε := by
    rw [hq, mul_assoc, hθ₀ℓ]; exact hm _ (by linarith only)
  have h1 : |q| * θ₁ * ℓ₁ ≤ 3 * e ^ ε := by
    have a1 := hm (-3 / 4 + ε) (by linarith only)
    have a2 := hm (-1 + 2 * ε) (by linarith only [hε])
    have a3 := hm (-3 / 4 + 4 * ε) (by linarith only [hε])
    have hεp := Real.rpow_pos_of_pos he ε
    rw [hq, mul_assoc, hθ₁ℓ]
    calc e * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
        = e * e ^ (-3 / 4 + ε) + e * e ^ (-1 + 2 * ε) + e * e ^ (-3 / 4 + 4 * ε) / 4 := by
          ring
      _ ≤ e ^ ε + e ^ ε + e ^ ε / 4 := by gcongr
      _ ≤ 3 * e ^ ε := by linarith only [hεp]
  have hq0 := abs_nonneg q
  refine ⟨hθ₀, hθ₁, h0, h1, by positivity, ?_⟩
  have : 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) = 4 * (|q| * θ₀ * ℓ₁ + |q| * θ₁ * ℓ₁) := by ring
  rw [this]
  linarith only [h0, h1, hε1]

/-- **The penalty coefficients from the FBM1 coercivity bound**: `‖c‖² ≤ B Re c` with `B ≥ 0`
gives `‖c‖ ≤ B` (FBM1's `e₀ = b / ℓ₁`). -/
theorem norm_le_of_sq_le_mul_re {X : Type*} {c : X → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x, ‖c x‖ ^ 2 ≤ B * (c x).re) (x : X) : ‖c x‖ ≤ B := by
  have h1 := h x
  have h2 := Complex.re_le_norm (c x)
  have h3 := norm_nonneg (c x)
  nlinarith

/-- **The interior penalty coefficient from the FBM1 coercivity bound**: `‖t‖² ≤ B t`, `t ≥ 0`,
`B ≥ 0` give `|t| ≤ B`. -/
theorem abs_le_of_sq_le_mul {t B : ℝ} (hB : 0 ≤ B) (ht : 0 ≤ t) (h : ‖(t : ℂ)‖ ^ 2 ≤ B * t) :
    |t| ≤ B := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at h
  rw [abs_of_nonneg ht]
  nlinarith

/-- **FBM1's small-connection condition at constants chosen before the scale**: with
`Λ ≤ 3 L ℓ₁` and `|q| θ₀ ℓ₁ ≤ e^ε`, `2 C_V C (1 + 3L) e^ε ≤ 1` gives the premise
`C_V |q| (ℓ₁ + Λ) θ₀ C ≤ 1/2` (QED3.tex eq:constants-running-inventory, `T(4 C_V a', 0, ε) ≤ 1`
at the constants of `exists_weakenedFamiliesC_covariance_spec_of_gauge`). -/
theorem smallConnection_of_uniform {CV C q ℓ₁ Λ θ₀ L e ε : ℝ} (hCV : 0 ≤ CV) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hθ₀ : 0 ≤ θ₀) (hΛL : Λ ≤ 3 * (L * ℓ₁)) (hqθ : |q| * θ₀ * ℓ₁ ≤ e ^ ε)
    (hFV : 2 * CV * C * (1 + 3 * L) * e ^ ε ≤ 1) :
    CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2 := by
  have hq0 := abs_nonneg q
  have h1 : |q| * ((ℓ₁ + Λ) * θ₀) ≤ (1 + 3 * L) * e ^ ε :=
    calc |q| * ((ℓ₁ + Λ) * θ₀) ≤ |q| * ((ℓ₁ + 3 * (L * ℓ₁)) * θ₀) := by gcongr
      _ = (1 + 3 * L) * (|q| * θ₀ * ℓ₁) := by ring
      _ ≤ (1 + 3 * L) * e ^ ε := by gcongr
  calc CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ CV * ((1 + 3 * L) * e ^ ε) * C := by gcongr
    _ = 2 * CV * C * (1 + 3 * L) * e ^ ε / 2 := by ring
    _ ≤ 1 / 2 := by linarith only [hFV]

/-- **The connection-row bracket in charge units**: the bracket of FBM1's `H(t)` row condition at
`e₀ = b / ℓ₁` (the `hvG`/`hrq` premises), times `ℓ₁`, is at most
`(144 e^ϑ + 720 b L e^{3ϑL}) e^ε` for `S ≤ 24`, `S' ≤ 5/2`. -/
theorem connectionRow_mul_le {ϑ ℓ₁ q θ₁ Λ L b S S' e ε : ℝ} (hϑ : 0 ≤ ϑ) (hℓ : 1 ≤ ℓ₁)
    (hb : 0 ≤ b) (hS0 : 0 ≤ S) (hS : S ≤ 24) (hS' : S' ≤ 5 / 2)
    (hθ₁ : 0 ≤ θ₁) (hΛ : 0 ≤ Λ) (he : 0 < e) (hqθ : |q| * θ₁ * ℓ₁ ≤ 3 * e ^ ε)
    (hΛθ : |q| * (Λ * θ₁) ≤ 9 * L * e ^ ε) :
    (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * S) + 4 * (b / ℓ₁) *
        (S' * (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * ℓ₁ ≤
      (144 * Real.exp ϑ + 720 * b * L * Real.exp (ϑ * (3 * L))) * e ^ ε := by
  have hℓ0 : 0 < ℓ₁ := lt_of_lt_of_le one_pos hℓ
  have hE : Real.exp (ϑ / ℓ₁) ≤ Real.exp ϑ := Real.exp_le_exp.2 (div_le_self hϑ hℓ)
  have hq0 := abs_nonneg q
  have hεp : 0 ≤ e ^ ε := (Real.rpow_pos_of_pos he ε).le
  have h1 : 0 ≤ |q| * θ₁ * ℓ₁ := by positivity
  have h2 : 0 ≤ |q| * (Λ * θ₁) := by positivity
  have e1 : (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * S) + 4 * (b / ℓ₁) *
      (S' * (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * ℓ₁ =
      Real.exp (ϑ / ℓ₁) * (2 * S * (|q| * θ₁ * ℓ₁)) +
        32 * S' * Real.exp (ϑ * (3 * L)) * (|q| * (Λ * θ₁)) * (b / ℓ₁ * ℓ₁) := by ring
  rw [e1, div_mul_cancel₀ b hℓ0.ne']
  have t1 : Real.exp (ϑ / ℓ₁) * (2 * S * (|q| * θ₁ * ℓ₁)) ≤
      Real.exp ϑ * (2 * 24 * (3 * e ^ ε)) :=
    mul_le_mul hE (by gcongr) (by positivity) (Real.exp_pos _).le
  have t2 : 32 * S' * Real.exp (ϑ * (3 * L)) * (|q| * (Λ * θ₁)) * b ≤
      32 * (5 / 2) * Real.exp (ϑ * (3 * L)) * (9 * L * e ^ ε) * b := by gcongr
  linarith only [t1, t2]

/-- **FBM1's connection-row and walk-ratio conditions at constants chosen before the scale**:
with `X ℓ₁ ≤ K e^ε` (`connectionRow_mul_le`), `s_c = M ℓ₁`, `P ≥ 1`, `P² = M`
(`P = r²⁷ = M^{27 α₀}`), the conditions `(128 C_C C)² ≤ M` (`M ≥ M_F`, QED3.tex eq:constants-M)
and `128 P C K e^ε ≤ 1` give the premises `hvG` and `hrq`. -/
theorem connectionRow_of_uniform {X ℓ₁ C CC sc P M K e ε : ℝ} (hℓ : 0 < ℓ₁) (hC : 0 ≤ C)
    (hP : 1 ≤ P) (hPM : P ^ 2 = M) (hsc : sc = M * ℓ₁) (hK : 0 ≤ K) (he : 0 < e)
    (hX : X * ℓ₁ ≤ K * e ^ ε) (hMF : (128 * CC * C) ^ 2 ≤ M)
    (hFH : 128 * P * C * K * e ^ ε ≤ 1) :
    2 * X * (2 * (C * ℓ₁)) ≤ 1 / 2 ∧ (2 : ℝ) ^ 5 * P * (CC / sc + X) * (C * ℓ₁) ≤ 1 / 2 := by
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP
  have hεp : 0 ≤ e ^ ε := (Real.rpow_pos_of_pos he ε).le
  have hCK : 0 ≤ C * K * e ^ ε := mul_nonneg (mul_nonneg hC hK) hεp
  have hXC : C * (X * ℓ₁) ≤ C * K * e ^ ε := by
    rw [mul_assoc C K]; exact mul_le_mul_of_nonneg_left hX hC
  have hPCK : 1 * (C * K * e ^ ε) ≤ P * (C * K * e ^ ε) := mul_le_mul_of_nonneg_right hP hCK
  refine ⟨?_, ?_⟩
  · have : 2 * X * (2 * (C * ℓ₁)) = 4 * (C * (X * ℓ₁)) := by ring
    rw [this]
    linarith only [hXC, hPCK, hFH]
  · have hℓ' := hℓ.ne'
    have hP' := hP0.ne'
    have hA : (2 : ℝ) ^ 5 * P * (CC / sc + X) * (C * ℓ₁) =
        32 * (CC * C) / P + 32 * P * (C * (X * ℓ₁)) := by
      rw [hsc, ← hPM]; field_simp; ring
    have hB : 128 * CC * C ≤ P :=
      le_of_pow_le_pow_left₀ two_ne_zero hP0.le (hPM ▸ hMF)
    have hC1 : 32 * (CC * C) / P ≤ 1 / 4 := by
      rw [div_le_iff₀ hP0]; linarith only [hB]
    have hC2 : 32 * P * (C * (X * ℓ₁)) ≤ 32 * P * (C * K * e ^ ε) :=
      mul_le_mul_of_nonneg_left hXC (by positivity)
    rw [hA]
    linarith only [hC1, hC2, hFH]

/-- **FBM1's walk-ratio condition at the second radius** (the premise `hrq` of the polymer clause
of `WeakenedHolderGaugeBounds` at `r²⁷ = P'`): with `X ℓ₁ ≤ K e^ε` (`connectionRow_mul_le`),
`s_c = M ℓ₁`, `1 ≤ P' ≤ P`, the carrier's form `128 C_C C P' ≤ M` of `q(p) ≤ 1/2` at `p = P'`
(eq:weakened-walk-contraction, QED3.tex:7516–7520 at 31a47c5) and `128 P C K e^ε ≤ 1` give
`2⁵ P' (C_C / s_c + X) C ℓ₁ ≤ 1/2`. -/
theorem polymerRow_of_uniform {X ℓ₁ C CC sc P P' M K e ε : ℝ} (hℓ : 0 < ℓ₁) (hC : 0 ≤ C)
    (hP' : 1 ≤ P') (hP'P : P' ≤ P) (hM : 0 < M) (hsc : sc = M * ℓ₁) (hK : 0 ≤ K) (he : 0 < e)
    (hX : X * ℓ₁ ≤ K * e ^ ε) (hMF : 128 * CC * C * P' ≤ M)
    (hFH : 128 * P * C * K * e ^ ε ≤ 1) :
    (2 : ℝ) ^ 5 * P' * (CC / sc + X) * (C * ℓ₁) ≤ 1 / 2 := by
  have hεp : 0 ≤ e ^ ε := (Real.rpow_pos_of_pos he ε).le
  have hCK : 0 ≤ C * K * e ^ ε := mul_nonneg (mul_nonneg hC hK) hεp
  have hXC : C * (X * ℓ₁) ≤ C * K * e ^ ε := by
    rw [mul_assoc C K]; exact mul_le_mul_of_nonneg_left hX hC
  have hℓ' := hℓ.ne'
  have hM' := hM.ne'
  have hA : (2 : ℝ) ^ 5 * P' * (CC / sc + X) * (C * ℓ₁) =
      32 * (CC * C * P') / M + 32 * P' * (C * (X * ℓ₁)) := by
    rw [hsc]; field_simp; ring
  have hC1 : 32 * (CC * C * P') / M ≤ 1 / 4 := by
    rw [div_le_iff₀ hM]; linarith only [hMF]
  have hC2 : 32 * P' * (C * (X * ℓ₁)) ≤ 32 * P * (C * K * e ^ ε) :=
    (mul_le_mul_of_nonneg_left hXC (by linarith only [hP'])).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hP'P]) hCK)
  rw [hA]
  linarith only [hC1, hC2, hFH]

/-- **The `H^♯` row constant at constants chosen before the scale**: with `|a b'| ℓ₁ ≤ b`,
`|q| Λ θ₁ ≤ 1/2` (one phase of the frame, `smallCharge_of_uniform`) and
`0 ≤ 4 |q| ℓ₁ (θ₀ + θ₁) ≤ 16`, the row constant
`|a b'| e^{|q| Λ θ₁} P (2⁶ + 32 (2 + 4 |q| ℓ₁ (θ₀ + θ₁) + π)) C ℓ₁` is at most
`b e^{1/2} P (640 + 32 π) C`. -/
theorem sharpRowConstant_le {ab q Λ θ₀ θ₁ ℓ₁ P C b : ℝ} (hℓ : 0 ≤ ℓ₁)
    (hab : |ab| * ℓ₁ ≤ b) (hΛθ : |q| * (Λ * θ₁) ≤ 1 / 2)
    (h40 : 0 ≤ 4 * |q| * (ℓ₁ * (θ₀ + θ₁))) (h4 : 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) ≤ 16) (hP : 0 ≤ P)
    (hC : 0 ≤ C) :
    |ab| * Real.exp (|q| * (Λ * θ₁)) * P *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)) ≤
      b * Real.exp (1 / 2) * P * (640 + 32 * Real.pi) * C := by
  have hb : 0 ≤ b := (mul_nonneg (abs_nonneg ab) hℓ).trans hab
  have hY : 2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi) ≤ 640 + 32 * Real.pi := by
    linarith only [h4]
  have hY0 : 0 ≤ 2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi) := by
    linarith only [h40, Real.pi_pos]
  have hE : Real.exp (|q| * (Λ * θ₁)) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hΛθ
  calc |ab| * Real.exp (|q| * (Λ * θ₁)) * P *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))
      = |ab| * ℓ₁ * Real.exp (|q| * (Λ * θ₁)) * P *
          (2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * C := by ring
    _ ≤ b * Real.exp (1 / 2) * P * (640 + 32 * Real.pi) * C := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul hab hE (Real.exp_pos _).le hb) hP) hY hY0 ?_) hC
      exact mul_nonneg (mul_nonneg hb (Real.exp_pos _).le) hP

/-- **The frame phase at the source's bound `3 𝔦(A)/2 ≤ 1/(4L)`** (`𝔦(A) ≤ 1/(6L)`,
QED3.tex:7774–7776 at 31a47c5): at the reference distance `|q| θ₁ ℓ₁ ≤ 3 e^ε`
(`abs_mul_referenceDistance_le`), lengths `Λ ≤ 3 L ℓ₁` and `2 Λ_c ≤ 3 L ℓ₁`, the printed charge
condition `160 L^{1+3ε/2} M e^ε ≤ 1` (eq:nlm-normalization-hypotheses) and `L ≤ M`
(eq:constants-M has `M ≥ L²`), one phase of the frame `τ = τ_f + τ_c ∘ β₁` has
`|q| (Λ + Λ_c) θ₁ ≤ 1/(4L)` (`27/2 L e^ε ≤ 1/(4L)`, i.e. `54 L² e^ε ≤ 1`). -/
theorem abs_mul_frameLength_le {q e ε ℓ₁ θ₁ Λ Λc L M : ℝ} (hθ₁ : 0 ≤ θ₁)
    (hq1 : |q| * θ₁ * ℓ₁ ≤ 3 * e ^ ε) (hΛL : Λ ≤ 3 * (L * ℓ₁))
    (hΛcL : 2 * Λc ≤ 3 * (L * ℓ₁)) (h160 : 160 * L ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (hL : 1 ≤ L) (hLM : L ≤ M) (he : 0 < e) (hε : 0 ≤ ε) :
    |q| * ((Λ + Λc) * θ₁) ≤ 1 / (4 * L) := by
  have hea : 0 < e ^ ε := Real.rpow_pos_of_pos he _
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hL1 : L ≤ L ^ (1 + 3 * ε / 2) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hL
      (by linarith only [hε] : (1 : ℝ) ≤ 1 + 3 * ε / 2)
  have hLL : L * L ≤ L ^ (1 + 3 * ε / 2) * M := mul_le_mul hL1 hLM hL0.le (hL0.le.trans hL1)
  have h160' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hLL (by norm_num : (0 : ℝ) ≤ 160)) hea.le
  have hX : 0 ≤ L * L * e ^ ε := mul_nonneg (mul_self_nonneg L) hea.le
  have hqθ : 0 ≤ |q| * θ₁ := mul_nonneg (abs_nonneg q) hθ₁
  have hsum : Λ + Λc ≤ 9 / 2 * (L * ℓ₁) := by linarith only [hΛL, hΛcL]
  have h1 := mul_le_mul_of_nonneg_left hsum hqθ
  have h2 := mul_le_mul_of_nonneg_left hq1 (by linarith only [hL] : (0 : ℝ) ≤ 9 / 2 * L)
  have h3 : |q| * ((Λ + Λc) * θ₁) ≤ 27 / 2 * L * e ^ ε := by linarith only [h1, h2]
  rw [le_div_iff₀ (by linarith only [hL] : (0 : ℝ) < 4 * L)]
  calc |q| * ((Λ + Λc) * θ₁) * (4 * L) ≤ 27 / 2 * L * e ^ ε * (4 * L) :=
        mul_le_mul_of_nonneg_right h3 (by linarith only [hL])
    _ = 54 * (L * L * e ^ ε) := by ring
    _ ≤ 1 := by linarith only [hX, h160', h160]

/-- **prop:coarse-local-family-bounds from the carrier's family constants at `a' = 2 C`, in the
source's Euclidean spinor norm** (reduction, NOT the source statement: the rows are the
right-hand sides of `WeakenedHolderGaugeBounds` (the rows of `H(t)`, the short-pair Hölder rows
of `H(t)`, the majorants of `M(Z)`) and `WeakenedCovarianceGaugeBounds` (the majorant of `Γ(t)`)
at the carrier's `∃` constants `(ϑ, C)`, and `a' = 2 C` is not yet the printed
`a' = max(C_5, C_00) Σ_n e^{-γ|n|_∞}`, QED3.tex:7151–7154; Divergences DEF-CHAMBER-HK-PHASE).
The carrier's rows and majorants are in the component norm; the source's sup norms and `|·|_2`
are Euclidean on the four spin components (QED3.tex:7784), which costs `√4 = 2`
(`Matrix.piEuclidean_opNorm_le_sqrt_card_mul_linfty_opNorm`,
`Matrix.blockNorm_piEuclidean_le_sqrt_card_mul_blockMajorant`): the left-hand sides are twice the
carrier's constants. At the source instance `a = ℓ₁⁻¹`, `b' = b_k`
(`blockPenaltyCoeffs_mesh_conditions`, `b_- ≤ b_k`), the phase bound `|q| Λ θ₁ ≤ 1/12`
(the source's `3 𝔦(A)/2 ≤ 1/(4L)` at `L ≥ 3`, `abs_mul_frameLength_le`), the Hölder phase
`θ ≤ 5` (at the source's short pairs `θ = 6 |q| ℓ₁ (θ₀ + θ₁) ≤ 1`,
`six_mul_abs_mul_referenceDistance_le`), the block data
`ϑ D/ℓ₁ + 2 ϑ R ≤ 1` (`fermionRate_conditions_of_mul_le`, `D = D_c ℓ₁`, `R = R_π`),
`ϑ D/ℓ₁ ≤ κ'` and `d_M(X) + 1 ≤ #Z` (`torusTreeLength_add_one_le_card`; QED3.tex:7471):
* `H`: `2 |a b'| e^{|q|Λθ₁} 2⁶ r²⁷ C ℓ₁ ≤ 32 e b_k a' r²⁷` (eq:weakened-H-bound,
  QED3.tex:7797–7798);
* `δH`: `2 |a b'| e^{|q|Λθ₁} 32 r²⁷ (2 + 2θ + 3π) C ℓ₁ ≤ 304 e b_k a' r²⁷` (QED3.tex:7799–7800;
  `2 + 2θ + 3π ≤ 22`);
* `Γ`: twice the majorant of `WeakenedCovarianceGaugeBounds` at `(y, y')` is at most
  `C_Γ r²⁷ e^{-ϑ d_Y(y, y')}` with the printed `C_Γ` (eq:weakened-Gamma-bound, 7801–7803, 7810);
* `M`: twice the majorant of `M(Z)` at the radius `r = e^{κ'}` (the source's `p_X = e^{27κ'}`,
  QED3.tex:7566) is at most `32 e b_k² a' e^{27κ'} e^{-ϑ d_Y(y, y') - κ' d_M}` (QED3.tex:7804–7806).
Here `r²⁷ = M^{27α₀}` for `H`, `δH`, `Γ`. The polymer clause is used at `r = e^{κ'}`; its
smallness premise there (the analogue of `q(e^{27κ'}) ≤ 1/2`, eq:weakened-walk-contraction) follows
from the one at `M^{α₀}` (`weakenedFamilies_euclidean_le_printedFamilyBounds`, the object-level
statement for `H`, `δH`, `M`) or from the printed `M_F` condition
(`smallCharge_polymerRadius_of_uniform`). -/
theorem weakenedFamilyRows_le_printedFamilyBounds
    {a b' bm q Λ θ₁ θ ℓ₁ r C ϑ D R κ' dY dM : ℝ} {nZ : ℕ}
    (hℓ : 0 < ℓ₁) (ha : a * ℓ₁ = 1) (hbm : 0 < bm) (hb' : bm ≤ b')
    (hΛθ : |q| * (Λ * θ₁) ≤ 1 / 12) (hθ : θ ≤ 5) (hr : 1 ≤ r) (hC : 0 ≤ C)
    (hD0 : 0 ≤ ϑ / ℓ₁ * D) (hDR : ϑ / ℓ₁ * D + ϑ * (R + R) ≤ 1)
    (hDκ : ϑ / ℓ₁ * D ≤ κ') (hZ : dM + 1 ≤ nZ) (CΓ : ℝ)
    (hCΓ : CΓ = 2 * (1 + 2 * Real.exp 1) / bm +
      128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * (2 * C)) :
    2 * (|a * b'| * (Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ 27 * (C * ℓ₁)))) ≤
        32 * Real.exp 1 * b' * (2 * C) * r ^ 27 ∧
      2 * (|a * b'| * (Real.exp (|q| * (Λ * θ₁)) *
        (32 * r ^ 27 * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁)))) ≤
        304 * Real.exp 1 * b' * (2 * C) * r ^ 27 ∧
      2 * ((2 / b' * Real.exp (ϑ * R) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
        Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) * Real.exp (-(ϑ * dY))) ≤
        CΓ * r ^ 27 * Real.exp (-(ϑ * dY)) ∧
      2 * (|a| * b' ^ 2 * (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) *
        (2 ^ (2 + 4) * Real.exp κ' ^ 27 * (C * ℓ₁) / Real.exp κ' ^ nZ)) *
        Real.exp (ϑ / ℓ₁ * D) * Real.exp (-(ϑ * dY))) ≤
        32 * Real.exp 1 * b' ^ 2 * (2 * C) * Real.exp (27 * κ') *
          Real.exp (-(ϑ * dY) - κ' * dM) := by
  have ha0 : 0 < a := by nlinarith
  have hb'0 : 0 < b' := hbm.trans_le hb'
  have haℓ : |a| * ℓ₁ = 1 := by rw [abs_of_pos ha0, ha]
  have habℓ : |a * b'| * ℓ₁ = b' := by
    rw [abs_mul, abs_of_pos hb'0, mul_right_comm, haℓ, one_mul]
  set E := Real.exp (|q| * (Λ * θ₁)) with hEdef
  have hE0 : 0 < E := Real.exp_pos _
  have hE : E ≤ Real.exp (1 / 12) := Real.exp_le_exp.2 hΛθ
  have he1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hs12 : Real.exp (11 / 12) * Real.exp (1 / 12) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hq11 := Real.quadratic_le_exp_of_nonneg (x := 11 / 12) (by norm_num)
  have hq56 := Real.quadratic_le_exp_of_nonneg (x := 5 / 6) (by norm_num)
  norm_num at hq11 hq56
  have h12 : 0 < Real.exp (1 / 12) := Real.exp_pos _
  have h2E : 2 * E ≤ Real.exp 1 :=
    calc 2 * E ≤ 2 * Real.exp (1 / 12) := by linarith only [hE]
      _ ≤ Real.exp (11 / 12) * Real.exp (1 / 12) :=
          mul_le_mul_of_nonneg_right (by linarith only [hq11]) h12.le
      _ = Real.exp 1 := hs12
  have h22E : 22 * E ≤ 19 / 2 * Real.exp 1 :=
    calc 22 * E ≤ 22 * Real.exp (1 / 12) := by linarith only [hE]
      _ ≤ (19 / 2 * Real.exp (11 / 12)) * Real.exp (1 / 12) :=
          mul_le_mul_of_nonneg_right (by linarith only [hq11]) h12.le
      _ = 19 / 2 * Real.exp 1 := by rw [mul_assoc, hs12]
  have hEE : E * E ≤ Real.exp (1 / 6) :=
    calc E * E ≤ Real.exp (1 / 12) * Real.exp (1 / 12) := mul_le_mul hE hE hE0.le h12.le
      _ = Real.exp (1 / 6) := by rw [← Real.exp_add]; norm_num
  have h2EE : 2 * (E * E) ≤ Real.exp 1 :=
    calc 2 * (E * E) ≤ 2 * Real.exp (1 / 6) := by linarith only [hEE]
      _ ≤ Real.exp (5 / 6) * Real.exp (1 / 6) :=
          mul_le_mul_of_nonneg_right (by linarith only [hq56]) (Real.exp_pos _).le
      _ = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hr27 : 1 ≤ r ^ 27 := one_le_pow₀ hr
  have hCr : 0 ≤ C * r ^ 27 := mul_nonneg hC (zero_le_one.trans hr27)
  have hK : 0 ≤ 64 * C * r ^ 27 := by rw [mul_assoc]; exact mul_nonneg (by norm_num) hCr
  set F := Real.exp (-(ϑ * dY)) with hFdef
  have hF : 0 < F := Real.exp_pos _
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc 2 * (|a * b'| * (E * (2 ^ (2 + 4) * r ^ 27 * (C * ℓ₁))))
        = (|a * b'| * ℓ₁) * (2 * E) * (64 * C * r ^ 27) := by ring
      _ ≤ b' * Real.exp 1 * (64 * C * r ^ 27) := by
          rw [habℓ]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2E hb'0.le) hK
      _ = 32 * Real.exp 1 * b' * (2 * C) * r ^ 27 := by ring
  · have hY : 2 + 2 * θ + 3 * Real.pi ≤ 22 := by linarith only [Real.pi_lt_d2, hθ]
    calc 2 * (|a * b'| * (E * (32 * r ^ 27 * (2 + 2 * θ + 3 * Real.pi) * (C * ℓ₁))))
        = (|a * b'| * ℓ₁) * ((2 + 2 * θ + 3 * Real.pi) * E) * (64 * C * r ^ 27) := by ring
      _ ≤ b' * (19 / 2 * Real.exp 1) * (64 * C * r ^ 27) := by
          rw [habℓ]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right hY hE0.le).trans h22E) hb'0.le) hK
      _ = 304 * Real.exp 1 * b' * (2 * C) * r ^ 27 := by ring
  · have heR : Real.exp (ϑ * R) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith only [hD0, hDR])
    have heDR : Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R)) ≤ Real.exp 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 hDR
    have hb2 : 2 / b' ≤ 2 / bm := div_le_div_of_nonneg_left (by norm_num) hbm hb'
    have h1 : 2 * (2 / b' * Real.exp (ϑ * R)) ≤ 2 * (1 + 2 * Real.exp 1) / bm * r ^ 27 :=
      calc 2 * (2 / b' * Real.exp (ϑ * R)) ≤ 2 * (2 / bm * Real.exp 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hb2 heR (Real.exp_pos _).le
              (div_nonneg (by norm_num) hbm.le)) (by norm_num)
        _ = 4 * Real.exp 1 / bm := by ring
        _ ≤ 2 * (1 + 2 * Real.exp 1) / bm := div_le_div_of_nonneg_right (by linarith only) hbm.le
        _ ≤ 2 * (1 + 2 * Real.exp 1) / bm * r ^ 27 :=
            le_mul_of_one_le_right (div_nonneg (by positivity) hbm.le) hr27
    have hee : 512 * (Real.exp 1 * Real.exp 1) ≤ 256 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 := by
      nlinarith [he1, mul_pos he1 he1, mul_pos (mul_pos he1 he1) he1]
    have h2 : 2 * (|a| * 4 * (E * E * (2 ^ (2 + 4) * r ^ 27 * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) ≤
        128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * (2 * C) * r ^ 27 :=
      calc _ = (|a| * ℓ₁) * (E * E) * (Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) *
            (512 * (C * r ^ 27)) := by ring
        _ ≤ 1 * Real.exp 1 * Real.exp 1 * (512 * (C * r ^ 27)) := by
            rw [haℓ]
            refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
              (hEE.trans (Real.exp_le_exp.2 (by norm_num))) zero_le_one) heDR (by positivity)
              (by positivity)) (mul_nonneg (by norm_num) hCr)
        _ = (512 * (Real.exp 1 * Real.exp 1)) * (C * r ^ 27) := by ring
        _ ≤ (256 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2) * (C * r ^ 27) :=
            mul_le_mul_of_nonneg_right hee hCr
        _ = _ := by ring
    calc 2 * ((2 / b' * Real.exp (ϑ * R) + |a| * 4 * (E * E * (2 ^ (2 + 4) * r ^ 27 *
          (C * ℓ₁))) * Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R))) * F)
        = (2 * (2 / b' * Real.exp (ϑ * R)) + 2 * (|a| * 4 * (E * E * (2 ^ (2 + 4) * r ^ 27 *
          (C * ℓ₁))) * Real.exp (ϑ / ℓ₁ * D) * Real.exp (ϑ * (R + R)))) * F := by ring
      _ ≤ (2 * (1 + 2 * Real.exp 1) / bm * r ^ 27 +
          128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * (2 * C) * r ^ 27) * F :=
          mul_le_mul_of_nonneg_right (add_le_add h1 h2) hF.le
      _ = CΓ * r ^ 27 * F := by rw [hCΓ]; ring
  · have hκ0 : 0 ≤ κ' := hD0.trans hDκ
    have h27 : Real.exp κ' ^ 27 = Real.exp (27 * κ') := by rw [← Real.exp_nat_mul]; norm_num
    have hZe : Real.exp (ϑ / ℓ₁ * D) / Real.exp κ' ^ nZ ≤ Real.exp (-(κ' * dM)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hZ hκ0
      linarith only [this, hDκ]
    have hexp : Real.exp (-(ϑ * dY) - κ' * dM) = F * Real.exp (-(κ' * dM)) := by
      rw [hFdef, ← Real.exp_add]; ring_nf
    have hX : 0 ≤ 64 * b' ^ 2 * C * Real.exp κ' ^ 27 * F :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hC) (by positivity)) hF.le
    rw [← h27, hexp]
    calc 2 * (|a| * b' ^ 2 * (E * E * (2 ^ (2 + 4) * Real.exp κ' ^ 27 * (C * ℓ₁) /
          Real.exp κ' ^ nZ)) * Real.exp (ϑ / ℓ₁ * D) * F)
        = (|a| * ℓ₁) * (2 * (E * E)) * (Real.exp (ϑ / ℓ₁ * D) / Real.exp κ' ^ nZ) *
          (64 * b' ^ 2 * C * Real.exp κ' ^ 27 * F) := by ring
      _ ≤ 1 * Real.exp 1 * Real.exp (-(κ' * dM)) * (64 * b' ^ 2 * C * Real.exp κ' ^ 27 * F) := by
          rw [haℓ]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left h2EE
            zero_le_one) hZe (by positivity) (by positivity)) hX
      _ = 32 * Real.exp 1 * b' ^ 2 * (2 * C) * Real.exp κ' ^ 27 * (F * Real.exp (-(κ' * dM))) := by
          ring

/-- **The `ℓ^∞(ℓ²)` operator norm from the component rows** (home: `PiEuclideanOpNorm`; the sup
norms of QED3.tex:7783–7784 at 31a47c5 are formed with the Euclidean spinor norm): if every row sum
of `A` is at most `R`, then `‖A‖_{∞(2)} ≤ √|s| R`. -/
theorem _root_.Matrix.norm_toPiEuclideanCLM_le_of_row {𝕜 m n s s' : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype s] [Fintype s'] [DecidableEq s']
    (A : Matrix (m × s) (n × s') 𝕜) {R : ℝ} (hR : 0 ≤ R) (h : ∀ i, ∑ j, ‖A i j‖ ≤ R) :
    ‖Matrix.toPiEuclideanCLM A‖ ≤ √(Fintype.card s) * R := by
  refine (Matrix.piEuclidean_opNorm_le_sqrt_card_mul_linfty_opNorm A).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [Matrix.linfty_opNorm_def]
  have : (Finset.univ.sup fun i ↦ ∑ j, ‖A i j‖₊) ≤ ⟨R, hR⟩ := Finset.sup_le fun i _ ↦ by
    have h' : ((∑ j, ‖A i j‖₊ : NNReal) : ℝ) ≤ R := by
      push_cast
      exact h i
    exact h'
  exact this

/-- **The spin block `|A(z, z')|_2` from the block majorant** (home: `PiEuclideanOpNorm`; the
`|·|_2` of the coarse displays of QED3.tex:7801–7806 at 31a47c5 is the `ℓ² → ℓ²` norm of the spin
block, `Matrix.comp`): for a matrix on unit blocks and spin components,
`|A(z, z')|_2 ≤ √|s| · blockMajorant(A)(z, z')`. -/
theorem _root_.Matrix.norm_comp_symm_apply_le_sqrt_card_mul_blockMajorant {𝕜 m s : Type*}
    [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype s] [DecidableEq s]
    (A : Matrix (m × s) (m × s) 𝕜) (z z' : m) :
    (letI : NormedAddCommGroup (Matrix s s 𝕜) := Matrix.instL2OpNormedAddCommGroup;
      ‖(Matrix.comp m m s s 𝕜).symm A z z'‖) ≤
      √(Fintype.card s) * Matrix.blockMajorant Prod.fst Prod.fst A z z' := by
  let : NormedAddCommGroup (Matrix s s 𝕜) := Matrix.instL2OpNormedAddCommGroup
  let := Matrix.normedAddCommGroup (m := m) (n := m) (α := Matrix s s 𝕜)
  have h1 : ‖(Matrix.comp m m s s 𝕜).symm A z z'‖ ≤
      Matrix.blockNorm id id ((Matrix.comp m m s s 𝕜).symm A) z z' := by
    have h := Matrix.norm_entry_le_entrywise_sup_norm
      (Matrix.blockIndicator id id ((Matrix.comp m m s s 𝕜).symm A) z z') (i := z) (j := z')
    rw [Matrix.blockIndicator_apply, ite_eq_left (show id z = z ∧ id z' = z' from ⟨rfl, rfl⟩)]
      at h
    exact h
  exact h1.trans ((Matrix.blockNorm_comp_symm_le_blockNorm_piEuclidean id id A z z').trans
    (Matrix.blockNorm_piEuclidean_le_sqrt_card_mul_blockMajorant _ _ A z z'))

/-- `√|s| ≤ 2` for at most four spin components. -/
theorem sqrt_card_le_two {s : Type*} [Fintype s] (hs : Fintype.card s ≤ 4) :
    √(Fintype.card s : ℝ) ≤ 2 := by
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  exact Real.sqrt_le_sqrt (by exact_mod_cast hs)

/-- **The walk-ratio premise at a smaller radius**: `32 P Y ≤ 1/2` and `0 ≤ P' ≤ P` give
`32 P' Y ≤ 1/2` (for `Y < 0` both sides of the premise are `≤ 0`). -/
theorem mul_le_half_of_le_radius {P P' Y : ℝ} (hP' : 0 ≤ P') (hPP : P' ≤ P)
    (h : 32 * P * Y ≤ 1 / 2) : 32 * P' * Y ≤ 1 / 2 := by
  rcases le_or_gt 0 Y with hY | hY
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hPP]) hY) h
  · have : 32 * P' * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith only [hP']) hY.le
    linarith only [this]

/-- **The short-pair smallness at the source instance**: `|q| θ₀ ℓ₁ ≤ e^ε`, `|q| θ₁ ℓ₁ ≤ 3 e^ε`
(`abs_mul_referenceDistance_le`) and NLM1's charge condition `3 M e^ε ≤ 1` at `M ≥ 8` give
`6 |q| ℓ₁ (θ₀ + θ₁) ≤ 1` (the premise `hqs` of `weakenedFamilies_euclidean_le_printedFamilyBounds`,
`θ ≤ 1`; it gives the premise `3 |q| ℓ₁ (θ₀ + θ₁) ≤ 1` of
`Extraction.norm_pairTransport_mul_circleExp_sub_one_le_holderScale`). -/
theorem six_mul_abs_mul_referenceDistance_le {q e ε ℓ₁ θ₀ θ₁ M : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hε : 0 ≤ ε) (hℓ : 0 < ℓ₁) (hq : |q| = e) (hθ₀ℓ : θ₀ * ℓ₁ = e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hM : 8 ≤ M) (h3M : 3 * M * e ^ ε ≤ 1) : 6 * (|q| * (ℓ₁ * (θ₀ + θ₁))) ≤ 1 := by
  obtain ⟨-, -, h0, h1, -, -⟩ := abs_mul_referenceDistance_le he he1 hε hℓ hq hθ₀ℓ hθ₁ℓ
  have hε0 : 0 < e ^ ε := Real.rpow_pos_of_pos he ε
  have h24 : 24 * e ^ ε ≤ 3 * M * e ^ ε :=
    mul_le_mul_of_nonneg_right (by linarith only [hM]) hε0.le
  have hx : |q| * (ℓ₁ * (θ₀ + θ₁)) = |q| * θ₀ * ℓ₁ + |q| * θ₁ * ℓ₁ := by ring
  rw [hx]
  linarith only [h0, h1, h24, h3M]

open AffineSignedPerm ChamberDirac Parametrix CubicalCell LatticeGauge in
/-- **prop:coarse-local-family-bounds at the carrier's families, in the source's Euclidean spinor
norm** (reduction, NOT the source statement: `a' = 2 C` is the carrier's
row constant, not yet the printed `a' = max(C_5, C_00) Σ_n e^{-γ|n|_∞}` (QED3.tex:7151–7154), and
the hypotheses are FBM1's bounds over abstract data, not the chain's instance; Divergences
DEF-CHAMBER-HK-PHASE). The Hölder quotient is the source's `δ_{α,A}` (QED3.tex:7130–7137): the
phases are `U_A` (`pairTransport`), the weight is `d_X^α` with
`d_X = max(|c - c'|_∞, η_k)` (6781, 8563; `η_k = 1/ℓ₁`), and the pairs are all pairs at sup
distance at most `ℓ₁` (every pair with `0 < d_X < 1`, including the distinct sites of one
cluster). Given FBM1's bounds `WeakenedHolderGaugeBounds` and
`WeakenedCovarianceGaugeBounds` at `(ϑ, C ≥ 0, C_V, C_C)` and their data, with the parameters
attached to the `M`-cubes and their `3³` neighbours (`cubeNeighbours`, `K_c = 27`,
QED3.tex:7474–7487), at the source instance `a ℓ₁ = 1`,
`b_- ≤ b' = b_k`, the phase bound `|q| Λ θ₁ ≤ 1/12` (`abs_mul_frameLength_le`), the block data
`ϑ D/ℓ₁ + 2 ϑ R ≤ 1`, `ϑ D/ℓ₁ ≤ κ' ≤ log r` (`fermionRate_conditions_of_mul_le`,
`exp_fermionPolymerRate_le_of_parameterRadius`), at most four spin components and every
connection `A` within `θ₁` of `A₀`, with `A₀` within `θ₀` of `dν_k` near the enlarged cubes,
`6 |q| ℓ₁ (θ₀ + θ₁) ≤ 1` (`six_mul_abs_mul_referenceDistance_le`) and `α ≤ 1`:
* `‖H(t)‖_{∞→∞} ≤ 32 e b' a' r²⁷` for `|t_□| ≤ r` (eq:weakened-H-bound, QED3.tex:7797–7798);
* `‖δ_{α,A} H(t)‖_{∞→∞} ≤ 304 e b' a' r²⁷` on the short pairs (QED3.tex:7799–7800): the
  short-pair clause of `WeakenedHolderGaugeBounds` at the phases `U_A`, within
  `θ d_X^α` of the gauge ratios at `θ = 6 |q| ℓ₁ (θ₀ + θ₁) ≤ 1`
  (`Extraction.norm_pairTransport_mul_circleExp_sub_one_le_holderScale`,
  `weakenedFamilyRows_le_printedFamilyBounds`);
* `|Γ(t)(y, y')|_2 ≤ C_Γ r²⁷ e^{-ϑ d_Y(y, y')}` with the printed
  `C_Γ = 2 (1 + 2e)/b_- + 128 e (1 + 2e)² a'` (eq:weakened-Gamma-bound, QED3.tex:7801–7803, 7810);
* `|M(Z)(y, y')|_2 ≤ 32 e b'² a' e^{27κ'} e^{-ϑ d_Y(y, y') - κ' d_M(Z)}` for every face-connected
  polymer `Z` of `M`-cubes (QED3.tex:7804–7806), with the tree length `d_M`
  (`EuclideanSpace.torusTreeLength`, QED3.tex:7467) and `|Z|_M = #Z`
  (`ncard_setOf_cubeSites_subset`). The polymer clause is used at the radius `e^{κ'}`, where its
  premise follows from the one at `r` (`p_X = e^{27κ'}`, QED3.tex:7564–7567).
The norms are the `ℓ^∞(ℓ²)` operator norm (`Matrix.toPiEuclideanCLM`) and the `ℓ² → ℓ²` norm of
the spin block (`Matrix.comp`); the conversion from the carrier's component rows costs `√4 = 2`
(`weakenedFamilyRows_le_printedFamilyBounds`). The chain takes `r = M^{α₀}`. -/
theorem weakenedFamilies_euclidean_le_printedFamilyBounds {s : Type*} [DecidableEq s] [Fintype s]
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ} {B B₁ Bc : Type*} [DecidableEq B]
    [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] {L : ℕ} [NeZero L] {b κ α ϑ C CV CC : ℝ}
    (hbd : WeakenedHolderGaugeBounds.{0} γ w ρ B B₁ Bc L b κ α ϑ C CV CC)
    (hcov : WeakenedCovarianceGaugeBounds γ w ρ B B₁ Bc L b κ ϑ C CV CC) (hC : 0 ≤ C)
    (hs4 : Fintype.card s ≤ 4) {N : ℕ} [NeZero N]
    (p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod N)) (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {ℓ₁ : ℕ} [NeZero ℓ₁] {β : (Fin (2 + 1) → ZMod N) → B} (hβt : IsTorusBlocks (L * ℓ₁) β)
    {β₁ : (Fin (2 + 1) → ZMod N) → B₁} (hβ₁t : IsTorusBlocks ℓ₁ β₁)
    (hL₁ : blockMean (s := s)
          (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1)
    {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {a b' c' : ℝ} (hb' : 0 < b')
    (hc' : 0 ≤ c')
    (hdy : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re)
    (hfy : ∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re)
    (hcy : ∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re)
    (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b')) (hfi : 0 ≤ a * b') (hci : κ / ℓ₁ ≤ a * b')
    {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1 / ℓ₁) {sc K : ℕ} [NeZero K] (hNK : sc * K = N)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hN3 : 3 * sc + L * ℓ₁ ≤ N)
    (hsc : 4 * (L * ℓ₁) < sc) {r : ℝ} (hr : 1 ≤ r) {π : B₁ → Bc}
    (hQPQ : ∀ ψ : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) ↦
          β₁ v.1) ψ * blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin (2 + 1) → ZMod N) ×
            SignedPerm (Fin (2 + 1)) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ)
    {q : ℝ} {τ : (CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) →ₗ[ℂ]
        ((Fin (2 + 1) → ZMod N) × SignedPerm (Fin (2 + 1)) → ℂ)}
    {ctr : (Fin (2 + 1) → ZMod N) → Fin (2 + 1) → ZMod N} {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hctr : ∀ x x', β x = β x' → ctr x = ctr x')
    (hτd : ∀ (f : (Fin (2 + 1) → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
          p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ))
    (hτr : ∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ) v,
        (τ (fun l ↦ (A l : ℂ)) v).im = 0)
    (hτb : ∀ (A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ) v (ε : ℝ),
        (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε)
    {A₀ : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℝ}
    {ν : (Fin (2 + 1) → ZMod K) → (Fin (2 + 1) → ZMod N) → ℝ} {θ₀ θ₁ : ℝ} (hθ₀ : 0 ≤ θ₀)
    (hA₀ : ∀ k x μ, (∃ x', torusDist x x' ≤ 3 * (L * ℓ₁) ∧
        x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀)
    (h1 : CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2) (h2 : 2 * |q| * (Λ * θ₁) ≤ 1) {e : ℝ}
    (hey : ∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e) (hei : |a * b'| ≤ e)
    (hvG : 2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 *
          (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁)))))) *
        (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ (2 + 3) * r ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1)))) +
          4 * e * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2)
    {dY : B₁ → B₁ → ℝ} {D : ℝ} (hd : ∀ x x', (ℓ₁ : ℝ) * dY (β₁ x) (β₁ x') ≤ torusDist x x' + D)
    (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {R : ℝ} (hπ : ∀ z z', π z = π z' → dY z z' ≤ R)
    (ha : a * ℓ₁ = 1) {bm : ℝ} (hbm : 0 < bm) (hb'm : bm ≤ b') (hΛθ : |q| * (Λ * θ₁) ≤ 1 / 12)
    (hD0 : 0 ≤ ϑ / ℓ₁ * D) (hDR : ϑ / ℓ₁ * D + ϑ * (R + R) ≤ 1) {κ' : ℝ} (hDκ : ϑ / ℓ₁ * D ≤ κ')
    (hκr : Real.exp κ' ≤ r) (hqs : 6 * (|q| * (ℓ₁ * (θ₀ + θ₁))) ≤ 1) (hα1 : α ≤ 1)
    {A : CubicalCell (Fin (2 + 1) → ZMod N) (Fin (2 + 1)) 1 → ℂ} (hA : ∀ l, ‖A l - A₀ l‖ ≤ θ₁) :
    (∀ t : (Fin (2 + 1) → ZMod K) → ℂ, (∀ i, ‖t i‖ ≤ r) →
      ‖Matrix.toPiEuclideanCLM (weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ
        cubeNeighbours π 1 a b' (expLinkC q A) (expPhaseC q τ A) t)‖ ≤
        32 * Real.exp 1 * b' * (2 * C) * r ^ 27) ∧
    (∀ (Q : Type) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q', ZMod.torusSupDist (fst q').1 (snd q').1 ≤ ℓ₁) →
      ∀ t : (Fin (2 + 1) → ZMod K) → ℂ, (∀ i, ‖t i‖ ≤ r) →
      ‖Matrix.toPiEuclideanCLM (holderQuotient (s := s) fst snd
          (fun q' ↦ (max (ZMod.torusSupDist (fst q').1 (snd q').1 : ℝ) 1 / ℓ₁) ^ α)
          (fun q' ↦ Extraction.pairTransport q (fun l ↦ A (LatticeLink.equivCubicalCell l))
            (fst q').1 (snd q').1) *
        weakenedMeanField γ w ρ p L ℓ₁ β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b'
          (expLinkC q A) (expPhaseC q τ A) t)‖ ≤
        304 * Real.exp 1 * b' * (2 * C) * r ^ 27) ∧
    (∀ t : (Fin (2 + 1) → ZMod K) → ℂ, (∀ i, ‖t i‖ ≤ r) → ∀ y y' : B₁,
      (letI : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup;
        ‖(Matrix.comp B₁ B₁ s s ℂ).symm (weakenedCovariance γ w ρ p L ℓ₁ β₁
          (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' c' (expLinkC q A) (expPhaseC q τ A)
          t) y y'‖) ≤
        (2 * (1 + 2 * Real.exp 1) / bm + 128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * (2 * C)) *
          r ^ 27 * Real.exp (-(ϑ * dY y y'))) ∧
    ∀ Z : Finset (Fin (2 + 1) → ZMod K),
      ((SimpleGraph.cubeWallGraph (Fin (2 + 1)) (ZMod K)).induce
        (Z : Set (Fin (2 + 1) → ZMod K))).Connected → ∀ y y' : B₁,
      (letI : NormedAddCommGroup (Matrix s s ℂ) := Matrix.instL2OpNormedAddCommGroup;
        ‖(Matrix.comp B₁ B₁ s s ℂ).symm (weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁
          (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC q A) (expPhaseC q τ A) Z)
          y y'‖) ≤
        32 * Real.exp 1 * b' ^ 2 * (2 * C) * Real.exp (27 * κ') *
          Real.exp (-(ϑ * dY y y') - κ' * (EuclideanSpace.torusTreeLength K Z).toReal) := by
  have hX' : ∀ k : Fin (2 + 1) → ZMod K, #(cubeNeighbours k) ≤ 27 := fun k ↦
    (card_cubeNeighbours_le k).trans (by simp)
  have hκ0 : 0 ≤ κ' := hD0.trans hDκ
  have hκ1 : 1 ≤ Real.exp κ' := Real.one_le_exp hκ0
  have hrq' : (2 : ℝ) ^ (2 + 3) * Real.exp κ' ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| *
      θ₁ * (Fintype.card s * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1)))) +
      4 * e * ((1 + Fintype.card s) / 2 *
        (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2 := by
    have h := mul_le_half_of_le_radius (P := r ^ 27) (P' := Real.exp κ' ^ 27)
      (Y := (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s *
        (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1)))) + 4 * e * ((1 + Fintype.card s) / 2 *
          (2 * (Real.exp (ϑ * ((2 + 1) * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁))
      (pow_nonneg (Real.exp_pos _).le _) (pow_le_pow_left₀ (Real.exp_pos _).le hκr 27)
      (le_of_eq_of_le (by ring) hrq)
    exact le_of_eq_of_le (by ring) h
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  have hA₀β : ∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀ :=
    fun k x μ ⟨x', hx, hx'⟩ ↦ hA₀ k x μ ⟨x', (torusDist_le_of_block_eq hp hβ hx.symm).trans_eq
      (by push_cast; ring), hx'⟩
  have key := hbd N p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m
    hm0 hm1 sc K hNK hdvd hodd hN3 hsc (Fin (2 + 1) → ZMod K) cubeNeighbours 27 hX' r hr π hQPQ q
    τ ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀β h1 h2 e hey hei hvG hrq dY D hd htri R hπ
  have keyκ := hbd N p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m
    hm0 hm1 sc K hNK hdvd hodd hN3 hsc (Fin (2 + 1) → ZMod K) cubeNeighbours 27 hX' (Real.exp κ')
    hκ1 π hQPQ q τ ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀β h1 h2 e hey hei hvG hrq' dY D hd
    htri R hπ
  have hℓ : (0 : ℝ) < ℓ₁ := Nat.cast_pos.2 (NeZero.pos ℓ₁)
  have h2s := sqrt_card_le_two hs4
  have hE0 : (0 : ℝ) ≤ |a * b'| * (Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * r ^ 27 *
      (C * ℓ₁))) := by positivity
  refine ⟨fun t ht ↦ ?_, fun Q _ fst snd hshort t ht ↦ ?_, fun t ht y y' ↦ ?_,
    fun Z hZc y y' ↦ ?_⟩
  · have hP := (weakenedFamilyRows_le_printedFamilyBounds (dY := 0) (dM := 0) (nZ := 1) hℓ ha hbm
      hb'm hΛθ (θ := 0) (by norm_num) hr hC hD0 hDR hDκ (by norm_num) _ rfl).1
    refine (Matrix.norm_toPiEuclideanCLM_le_of_row _ hE0 ((key.1 A hA).1 t ht)).trans ?_
    exact (mul_le_mul_of_nonneg_right h2s hE0).trans hP
  · have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
    have hx0 : 0 ≤ |q| * (ℓ₁ * (θ₀ + θ₁)) := by positivity
    have hθ6 : 0 ≤ 6 * |q| * (ℓ₁ * (θ₀ + θ₁)) := by positivity
    have hrow := (key.1 A hA).2.2 Q fst snd hshort
      (fun q' ↦ Extraction.pairTransport q (fun l ↦ A (LatticeLink.equivCubicalCell l))
        (fst q').1 (snd q').1) (6 * |q| * (ℓ₁ * (θ₀ + θ₁))).toNNReal
      (fun k q' hk _ ↦ by
        rw [Real.coe_toNNReal _ hθ6]
        exact Extraction.norm_pairTransport_mul_circleExp_sub_one_le_holderScale hp hθ₀ hA₀ hA
          (by linarith only [hqs, hx0]) hα1 (hshort q') hk) t ht
    rw [Real.coe_toNNReal _ hθ6] at hrow
    have hE1 : (0 : ℝ) ≤ |a * b'| * (Real.exp (|q| * (Λ * θ₁)) *
        (32 * r ^ 27 * (2 + 2 * (6 * |q| * (ℓ₁ * (θ₀ + θ₁))) + 3 * Real.pi) * (C * ℓ₁))) := by
      have := zero_le_one.trans hr
      positivity
    have hP := (weakenedFamilyRows_le_printedFamilyBounds (dY := 0) (dM := 0) (nZ := 1) hℓ ha hbm
      hb'm hΛθ (θ := 6 * |q| * (ℓ₁ * (θ₀ + θ₁))) (by linarith only [hqs]) hr hC hD0 hDR hDκ
      (by norm_num) _ rfl).2.1
    refine (Matrix.norm_toPiEuclideanCLM_le_of_row _ hE1 hrow).trans ?_
    exact (mul_le_mul_of_nonneg_right h2s hE1).trans hP
  · have hP := (weakenedFamilyRows_le_printedFamilyBounds (dY := dY y y') (dM := 0) (nZ := 1) hℓ
      ha hbm hb'm hΛθ (θ := 0) (by norm_num) hr hC hD0 hDR hDκ (by norm_num) _ rfl).2.2.1
    have hG := (hcov N p hp ℓ₁ β hβt β₁ hβ₁t hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m
      hm0 hm1 sc K hNK hdvd hodd hN3 hsc (Fin (2 + 1) → ZMod K) cubeNeighbours 27 hX' r hr π hQPQ q
      τ ctr Λ hΛ hctr hτd hτr hτb A₀ ν θ₀ θ₁ hθ₀ hA₀β h1 h2 e hey hei hvG hrq dY D hd htri R hπ).1 A
      hA t ht y y'
    have hG0 := Matrix.blockMajorant_nonneg Prod.fst Prod.fst (weakenedCovariance γ w ρ p L ℓ₁ β₁
      (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' c' (expLinkC q A) (expPhaseC q τ A) t)
      y y'
    refine (Matrix.norm_comp_symm_apply_le_sqrt_card_mul_blockMajorant _ y y').trans ?_
    refine (mul_le_mul_of_nonneg_right h2s hG0).trans ?_
    exact (mul_le_mul_of_nonneg_left hG zero_le_two).trans hP
  · have hT := EuclideanSpace.torusTreeLength_add_one_le_card hZc
    have hTne : EuclideanSpace.torusTreeLength K Z ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (le_self_add.trans hT)
    have hZ : (EuclideanSpace.torusTreeLength K Z).toReal + 1 ≤ (#Z : ℕ) := by
      have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hT
      rwa [ENNReal.toReal_add hTne ENNReal.one_ne_top, ENNReal.toReal_one,
        ENNReal.toReal_natCast] at this
    have hP := (weakenedFamilyRows_le_printedFamilyBounds (dY := dY y y') hℓ ha hbm hb'm hΛθ
      (θ := 0) (by norm_num) hr hC hD0 hDR hDκ hZ _ rfl).2.2.2
    have hM := (keyκ.1 A hA).2.1 Z y y'
    have hM0 := Matrix.blockMajorant_nonneg Prod.fst Prod.fst (weakenedDiracPrimitive γ w ρ p L ℓ₁
      β₁ (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours π 1 a b' (expLinkC q A) (expPhaseC q τ A) Z)
      y y'
    refine (Matrix.norm_comp_symm_apply_le_sqrt_card_mul_blockMajorant _ y y').trans ?_
    refine (mul_le_mul_of_nonneg_right h2s hM0).trans ?_
    exact (mul_le_mul_of_nonneg_left hM zero_le_two).trans hP

/-- **NLM1's `H^♯` smallness at constants chosen before the scale**: `C_w` above the uniform row
constant and the printed `32 C_w C_T e^{3ε/2} ≤ 1` (QED3.tex eq:rgnl-fixed-smallness) give the
premise `hsJ`. -/
theorem sharpRow_of_uniform {ab q Λ θ₀ θ₁ ℓ₁ P C b Cw CT e ε : ℝ} (hℓ : 0 ≤ ℓ₁)
    (hab : |ab| * ℓ₁ ≤ b) (hΛθ : |q| * (Λ * θ₁) ≤ 1 / 2)
    (h40 : 0 ≤ 4 * |q| * (ℓ₁ * (θ₀ + θ₁))) (h4 : 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) ≤ 16) (hP : 0 ≤ P)
    (hC : 0 ≤ C) (hCT : 0 ≤ CT) (he : 0 < e)
    (hCwJ : b * Real.exp (1 / 2) * P * (640 + 32 * Real.pi) * C ≤ Cw)
    (hsJ : 32 * Cw * CT * e ^ (3 * ε / 2) ≤ 1) :
    32 * (|ab| * Real.exp (|q| * (Λ * θ₁)) * P *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) * CT *
      e ^ (3 * ε / 2) ≤ 1 := by
  have hJ := (sharpRowConstant_le hℓ hab hΛθ h40 h4 hP hC).trans hCwJ
  have hεp : 0 ≤ CT * e ^ (3 * ε / 2) := mul_nonneg hCT (Real.rpow_pos_of_pos he _).le
  calc _ = 32 * (|ab| * Real.exp (|q| * (Λ * θ₁)) * P *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) *
          (CT * e ^ (3 * ε / 2)) := by ring
    _ ≤ 32 * Cw * (CT * e ^ (3 * ε / 2)) := by gcongr
    _ ≤ 1 := by linarith only [hsJ]

/-- **The product of two phase factors**: `|q| Λ θ₁ ≤ 1/2` gives
`e^{|q|Λθ₁} e^{|q|Λθ₁} ≤ exp(1)`, the printed bound `e^{3𝔦(A)} ≤ exp(1)` of the two averaging
phases (eq:block-compression-bound, QED3.tex:7787–7792 at 31a47c5). -/
theorem exp_mul_exp_le_of_abs_mul_le {q Λ θ₁ : ℝ} (hΛθ : |q| * (Λ * θ₁) ≤ 1 / 2) :
    Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) ≤ Real.exp 1 := by
  rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [hΛθ])

/-- **NLM1's positive-level fluctuation smallness at constants chosen before the scale**: with
`D = D_c ℓ₁`, `C_w` above the uniform constant and the printed
`16 c_X c_γ C_w C_T² M³ e^{ε/2} ≤ 1` (QED3.tex eq:rgnl-fixed-smallness) give the premise `hG₁`. -/
theorem fluctuationRow_of_uniform {X₀ cγ a b' q Λ θ₁ P C ℓ₁ ϑ Dc W CT M b Cw e ε : ℝ}
    (hX₀ : 0 ≤ X₀) (hcγ : 0 ≤ cγ) (hb' : 0 < b') (hℓ : 0 < ℓ₁) (hab : |a * b'| * ℓ₁ ≤ b)
    (hΛθ : |q| * (Λ * θ₁) ≤ 1 / 2) (hP : 0 ≤ P) (hC : 0 ≤ C) (hM : 0 ≤ M) (he : 0 < e)
    (hCwG : b * b' * Real.exp 1 * (2 ^ 6 * P * C) * Real.exp (ϑ * Dc) * (Real.exp W)⁻¹ ≤ Cw)
    (hG : 16 * X₀ * cγ * Cw * CT ^ 2 * M ^ 3 * e ^ (ε / 2) ≤ 1) :
    16 * (X₀ * cγ * (|a| * b' ^ 2 * (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) *
        (2 ^ 6 * P * (C * ℓ₁))) * Real.exp (ϑ / ℓ₁ * (Dc * ℓ₁)) * (Real.exp W)⁻¹)) * CT ^ 2 *
      M ^ 3 * e ^ (ε / 2) ≤ 1 := by
  have hD : ϑ / ℓ₁ * (Dc * ℓ₁) = ϑ * Dc := by field_simp
  have hEE := exp_mul_exp_le_of_abs_mul_le hΛθ
  have hb'0 : 0 ≤ b' := hb'.le
  have hPC : 0 ≤ 2 ^ 6 * P * C := by positivity
  have hb : 0 ≤ b := (mul_nonneg (abs_nonneg _) hℓ.le).trans hab
  have hG' : |a| * b' ^ 2 * (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) *
      (2 ^ 6 * P * (C * ℓ₁))) * Real.exp (ϑ / ℓ₁ * (Dc * ℓ₁)) * (Real.exp W)⁻¹ ≤ Cw := by
    calc _ = (|a * b'| * ℓ₁) * b' * (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁))) *
          (2 ^ 6 * P * C) * Real.exp (ϑ * Dc) * (Real.exp W)⁻¹ := by
          rw [hD, abs_mul, abs_of_pos hb']; ring
      _ ≤ b * b' * Real.exp 1 * (2 ^ 6 * P * C) * Real.exp (ϑ * Dc) * (Real.exp W)⁻¹ := by
          gcongr
      _ ≤ Cw := hCwG
  have hM3 : 0 ≤ M ^ 3 := pow_nonneg hM 3
  have hεp : 0 ≤ e ^ (ε / 2) := (Real.rpow_pos_of_pos he _).le
  have hXc : 0 ≤ X₀ * cγ := mul_nonneg hX₀ hcγ
  calc _ ≤ 16 * (X₀ * cγ * Cw) * CT ^ 2 * M ^ 3 * e ^ (ε / 2) := by gcongr
    _ ≤ 1 := by linarith only [hG]

/-- **NLM1's covariance smallness at constants chosen before the scale**: with `D = D_c ℓ₁`,
`C_w, c_γ ≥ 1`, `C_w` above the uniform row and covariance constants and the printed
`112 C_w² c_γ e^{2ε} ≤ 3` (QED3.tex eq:rgnl-fixed-smallness) give the premise `hCW`. -/
theorem covarianceRow_of_uniform {a b' q Λ θ₀ θ₁ ℓ₁ P C b Cw cγ ϑ Rπ Dc e ε : ℝ}
    (hℓ : 0 < ℓ₁) (hb' : 0 < b') (hab : |a * b'| * ℓ₁ ≤ b) (hΛθ : |q| * (Λ * θ₁) ≤ 1 / 2)
    (h40 : 0 ≤ 4 * |q| * (ℓ₁ * (θ₀ + θ₁))) (h4 : 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) ≤ 16) (hP : 0 ≤ P)
    (hC : 0 ≤ C) (hcγ1 : 1 ≤ cγ) (hCw1 : 1 ≤ Cw) (he : 0 < e)
    (hCwJ : b * Real.exp (1 / 2) * P * (640 + 32 * Real.pi) * C ≤ Cw)
    (hCwΓ : 2 / b' * Real.exp (ϑ * Rπ) + b / b' * 4 * (Real.exp 1 * (2 ^ 6 * P * C)) *
      Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ)) ≤ Cw)
    (hCW : 112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3) :
    112 * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * P * ((2 ^ 6 +
        32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)) *
      max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
        Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * P * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * (Dc * ℓ₁)) * Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1) * e ^ (2 * ε) ≤ 3 := by
  have hJ := (sharpRowConstant_le hℓ.le hab hΛθ h40 h4 hP hC).trans hCwJ
  have hD : ϑ / ℓ₁ * (Dc * ℓ₁) = ϑ * Dc := by field_simp
  have hEE := exp_mul_exp_le_of_abs_mul_le hΛθ
  have hPC : 0 ≤ 2 ^ 6 * P * C := by positivity
  have hbb : 0 ≤ b / b' * 4 :=
    mul_nonneg (div_nonneg ((mul_nonneg (abs_nonneg _) hℓ.le).trans hab) hb'.le) (by norm_num)
  have ha : |a| * ℓ₁ ≤ b / b' := by
    rw [le_div_iff₀ hb']
    calc |a| * ℓ₁ * b' = |a * b'| * ℓ₁ := by rw [abs_mul, abs_of_pos hb']; ring
      _ ≤ b := hab
  have hΓ : 2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
      Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * P * (C * ℓ₁))) *
      Real.exp (ϑ / ℓ₁ * (Dc * ℓ₁)) * Real.exp (ϑ * (Rπ + Rπ)) ≤ Cw := by
    calc _ = 2 / b' * Real.exp (ϑ * Rπ) + |a| * ℓ₁ * 4 * (Real.exp (|q| * (Λ * θ₁)) *
          Real.exp (|q| * (Λ * θ₁)) * (2 ^ 6 * P * C)) * Real.exp (ϑ * Dc) *
          Real.exp (ϑ * (Rπ + Rπ)) := by rw [hD]; ring
      _ ≤ 2 / b' * Real.exp (ϑ * Rπ) + b / b' * 4 * (Real.exp 1 * (2 ^ 6 * P * C)) *
          Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ)) := by gcongr
      _ ≤ Cw := hCwΓ
  have hCw0 : 0 ≤ Cw := zero_le_one.trans hCw1
  have hmax : max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
      Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * P * (C * ℓ₁))) *
      Real.exp (ϑ / ℓ₁ * (Dc * ℓ₁)) * Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1 ≤ Cw * cγ :=
    max_le (mul_le_mul_of_nonneg_right hΓ (zero_le_one.trans hcγ1))
      (one_le_mul_of_one_le_of_one_le hCw1 hcγ1)
  have hmax0 : (0 : ℝ) ≤ max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 *
      (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * P * (C * ℓ₁))) *
      Real.exp (ϑ / ℓ₁ * (Dc * ℓ₁)) * Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1 :=
    zero_le_one.trans (le_max_right _ _)
  have hεp : 0 ≤ e ^ (2 * ε) := (Real.rpow_pos_of_pos he _).le
  calc _ ≤ 112 * (Cw * (Cw * cγ)) * e ^ (2 * ε) := by gcongr
    _ ≤ 3 := by linarith only [hCW]

/-- **The fermion polymer rate below the parameter radius**: `κ ≥ 7 κ₀ + 7`, `L ≥ 1` and
`exp((2L+1)³ κ + log(6 c_X)) ≤ R - 1` (QED3.tex eq:constants-M, `M^{α₀} ≥ 1 + e^{κ̂}`) give
`e^{κ'} ≤ R` at the printed `κ' = κ_w + κ₀`, `κ_w = κ + κ₀ + 3` (QED3.tex:7513, 8242 at
31a47c5). -/
theorem exp_fermionPolymerRate_le_of_parameterRadius {L κd R : ℝ} (hL : 1 ≤ L)
    (hκ : 7 * Polymer.decay₀ + 7 ≤ κd)
    (hR : Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ R - 1) :
    Real.exp (κd + Polymer.decay₀ + 3 + Polymer.decay₀) ≤ R := by
  have hd := Polymer.decay₀_nonneg
  have h27 : (3 : ℝ) ^ 3 ≤ (2 * L + 1) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [hL]) 3
  have hκ0 : 0 ≤ κd := by linarith only [hκ, hd]
  have hlog : 0 ≤ Real.log (6 * Polymer.sizeConst) :=
    Real.log_nonneg (by norm_num [Polymer.sizeConst])
  have h1 := mul_le_mul_of_nonneg_right h27 hκ0
  have h2 : κd + Polymer.decay₀ + 3 + Polymer.decay₀ ≤
      (2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst) := by
    norm_num at h1; linarith only [h1, hκ, hd, hlog]
  linarith only [Real.exp_le_exp.2 h2, hR]

/-- **The weight decay below the parameter radius**: `κ ≥ 7 κ₀ + 7`, `L ≥ 1` and
`exp((2L+1)³ κ + log(6 c_X)) ≤ R - 1` (QED3.tex eq:constants-M, `M^{α₀} ≥ 1 + e^{κ̂}`) give
`exp(κ + κ₀ + 3) ≤ R`. -/
theorem exp_add_decay₀_le_of_parameterRadius {L κd R : ℝ} (hL : 1 ≤ L)
    (hκ : 7 * Polymer.decay₀ + 7 ≤ κd)
    (hR : Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * Polymer.sizeConst)) ≤ R - 1) :
    Real.exp (κd + Polymer.decay₀ + 3) ≤ R :=
  (Real.exp_le_exp.2 (le_add_of_nonneg_right Polymer.decay₀_nonneg)).trans
    (exp_fermionPolymerRate_le_of_parameterRadius hL hκ hR)

/-- **The spinor-weight factors of the connection row**: `card s ≤ 4`, `|w₃| ≤ 6`, `|ρ| ≤ 1` give
`0 ≤ card s (|w₃|/2) (|ρ| + 1) ≤ 24` and `(1 + card s)/2 ≤ 5/2`. -/
theorem card_mul_weight_le {c w ρ : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 4) (hw : |w| ≤ 6)
    (hρ : |ρ| ≤ 1) :
    0 ≤ c * (|w| / 2 * (|ρ| + 1)) ∧ c * (|w| / 2 * (|ρ| + 1)) ≤ 24 ∧ (1 + c) / 2 ≤ 5 / 2 := by
  refine ⟨by positivity, ?_, by linarith only [hc]⟩
  calc c * (|w| / 2 * (|ρ| + 1)) ≤ 4 * (6 / 2 * (1 + 1)) := by gcongr
    _ = 24 := by norm_num

/-- **The reconstruction constant is positive** (home: `ReconstructionRows`, next to
`reconstructionRowConstant`): `C_T > 0` for `b₀ > 0`. -/
theorem reconstructionRowConstant_pos (L : ℕ) {b₀ : ℝ} (hb₀ : 0 < b₀) :
    0 < AffineSignedPerm.reconstructionRowConstant L b₀ := by
  unfold AffineSignedPerm.reconstructionRowConstant; positivity

/-- **All FBM1 / NLM1 small-charge premises of the norm clause from conditions chosen before the
scale** (the premises `hey`, `hei` at `e₀ = b / ℓ₁`, `h1`, `hvG`, `hrq`, `hG₁`, `hsJ`, `hCW` of
`activityNorm_reblockFamily_chamberFluctuationLogarithm_le_of_domains` at `ℓ₁ = L^k`, `|q| = e`,
the reference distances, `s_c = M ℓ₁`, `D = D_c ℓ₁` and `P = r²⁷` with `P² = M`): from `C_w`
above the uniform constants, `C_w, c_γ ≥ 1`, `M ≥ (128 C_C C)²`, the FBM1 charge conditions
`2 C_V C (1 + 3L) e^ε ≤ 1`, `128 P C K e^ε ≤ 1` and the printed
`32 C_w C_T e^{3ε/2} ≤ 1`, `16 c_X c_γ C_w C_T² M³ e^{ε/2} ≤ 1`, `112 C_w² c_γ e^{2ε} ≤ 3`
(QED3.tex:11255–11259 at 31a47c5). The premises `hG₁`, `hsJ`, `hCW` are those of the source frame:
a coarse phase map of length `Λ_c ≥ 0` with `2 Λ_c ≤ 3 L ℓ₁` contributes the frame factor
`ρ_c = e^{|q| Λ_c θ₁}` (`ρ_c²` in `hG₁`, `ρ_c` in `hsJ`, `hCW`). The printed charge condition
`160 L^{1+3ε/2} M e^ε ≤ 1` (eq:nlm-normalization-hypotheses) bounds one phase of the frame,
`|q| (Λ + Λ_c) θ₁ ≤ 27/2 L e^ε ≤ 1/2`, so the rows carry the sharp frame factor: `e^{1/2}` for one
phase and the printed `exp(1)` for the product of two (eq:coarse-phase-bounds,
eq:block-compression-bound, QED3.tex:7773–7792 at 31a47c5; Divergences DEF-CHAMBER-HK-PHASE). -/
theorem smallCharge_of_uniform {X : Type*} {c : X → ℂ}
    {q e ε ℓ₁ θ₀ θ₁ Λ L CV C CC ϑ b a b' S S' sc M P Cw cγ CT X₀ Dc Rπ W : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hℓ : 1 ≤ ℓ₁) (hq : |q| = e)
    (hθ₀ℓ : θ₀ * ℓ₁ = e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hΛ : 1 ≤ Λ) (hΛL : Λ ≤ 3 * (L * ℓ₁)) {Λc : ℝ} (hΛc0 : 0 ≤ Λc)
    (hΛcL : 2 * Λc ≤ 3 * (L * ℓ₁)) (h160 : 160 * L ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (hL : 1 ≤ L) (hb : 0 ≤ b)
    (hdy : ∀ x, ‖c x‖ ^ 2 ≤ b / ℓ₁ * (c x).re) (hdi : ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b'))
    (hfi : 0 ≤ a * b') (hb' : 0 < b') (hCV : 0 ≤ CV) (hC : 0 ≤ C) (hϑ : 0 ≤ ϑ) (hS0 : 0 ≤ S)
    (hS : S ≤ 24) (hS' : S' ≤ 5 / 2) (hP : 1 ≤ P) (hPM : P ^ 2 = M) (hsc : sc = M * ℓ₁)
    (hX₀ : 0 ≤ X₀) (hCT : 0 ≤ CT) (hcγ1 : 1 ≤ cγ) (hCw1 : 1 ≤ Cw)
    (hMF : (128 * CC * C) ^ 2 ≤ M) (hFV : 2 * CV * C * (1 + 3 * L) * e ^ ε ≤ 1)
    (hFH : 128 * P * C * (144 * Real.exp ϑ + 720 * b * L * Real.exp (ϑ * (3 * L))) * e ^ ε ≤ 1)
    (hCwJ : b * Real.exp (1 / 2) * P * (640 + 32 * Real.pi) * C ≤ Cw)
    (hCwG : b * b' * Real.exp 1 * (2 ^ 6 * P * C) * Real.exp (ϑ * Dc) * (Real.exp W)⁻¹ ≤ Cw)
    (hCwΓ : 2 / b' * Real.exp (ϑ * Rπ) + b / b' * 4 * (Real.exp 1 * (2 ^ 6 * P * C)) *
      Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ)) ≤ Cw)
    (hsJ : 32 * Cw * CT * e ^ (3 * ε / 2) ≤ 1)
    (hG : 16 * X₀ * cγ * Cw * CT ^ 2 * M ^ 3 * e ^ (ε / 2) ≤ 1)
    (hCW : 112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3) :
    (∀ x, ‖c x‖ ≤ b / ℓ₁) ∧ |a * b'| ≤ b / ℓ₁ ∧ CV * (|q| * ((ℓ₁ + Λ) * θ₀)) * C ≤ 1 / 2 ∧
      2 * (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * S) + 4 * (b / ℓ₁) *
        (S' * (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁)))))) * (2 * (C * ℓ₁)) ≤ 1 / 2 ∧
      (2 : ℝ) ^ 5 * P * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * S) + 4 * (b / ℓ₁) *
        (S' * (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) * (C * ℓ₁) ≤ 1 / 2 ∧
      16 * (X₀ * cγ * (Real.exp (|q| * (Λc * θ₁)) ^ 2 * (|a| * b' ^ 2 *
        (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) * (2 ^ 6 * P * (C * ℓ₁))) *
        Real.exp (ϑ / ℓ₁ * (Dc * ℓ₁))) * (Real.exp W)⁻¹)) * CT ^ 2 * M ^ 3 *
        e ^ (ε / 2) ≤ 1 ∧
      32 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * P *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)))) * CT *
        e ^ (3 * ε / 2) ≤ 1 ∧
      112 * (Real.exp (|q| * (Λc * θ₁)) * (|a * b'| * Real.exp (|q| * (Λ * θ₁)) * P *
        ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁))) *
        max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
          Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * P * (C * ℓ₁))) *
          Real.exp (ϑ / ℓ₁ * (Dc * ℓ₁)) * Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1) *
        e ^ (2 * ε) ≤ 3 := by
  have hℓ0 : 0 < ℓ₁ := lt_of_lt_of_le one_pos hℓ
  obtain ⟨hθ₀, hθ₁, hq0, hq1, h40, h4⟩ :=
    abs_mul_referenceDistance_le he he1 hε hℓ0 hq hθ₀ℓ hθ₁ℓ
  have hε1 : e ^ ε ≤ 1 := Real.rpow_le_one he.le he1 hε
  have hΛθ : |q| * (Λ * θ₁) ≤ 9 * L * e ^ ε := by
    have h := mul_le_mul_of_nonneg_left hΛL (mul_nonneg (abs_nonneg q) hθ₁)
    have h' := mul_le_mul_of_nonneg_left hq1 (by linarith only [hL] : (0 : ℝ) ≤ 3 * L)
    linarith only [h, h']
  have hB : 0 ≤ b / ℓ₁ := div_nonneg hb hℓ0.le
  have hei := abs_le_of_sq_le_mul hB hfi hdi
  have hab : |a * b'| * ℓ₁ ≤ b := (le_div_iff₀ hℓ0).1 hei
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hM : 0 ≤ M := hPM ▸ sq_nonneg P
  have hK : 0 ≤ 144 * Real.exp ϑ + 720 * b * L * Real.exp (ϑ * (3 * L)) := by positivity
  have hrow := connectionRow_of_uniform hℓ0 hC hP hPM hsc hK he
    (connectionRow_mul_le hϑ hℓ hb hS0 hS hS' hθ₁ (zero_le_one.trans hΛ) he hq1 hΛθ) hMF hFH
  -- the frame: one phase of total length `Λ + Λ_c` is at most `e^{1/2}` (`160 L e^ε ≤ 1`)
  have hΛc : |q| * ((Λ + Λc) * θ₁) ≤ 1 / 2 := by
    have hM1 : 1 ≤ M := hPM ▸ one_le_pow₀ hP
    have hea : 0 ≤ e ^ ε := (Real.rpow_pos_of_pos he _).le
    have hL1 : L ≤ L ^ (1 + 3 * ε / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL
        (by linarith only [hε] : (1 : ℝ) ≤ 1 + 3 * ε / 2)
    have hLM : L * e ^ ε ≤ L ^ (1 + 3 * ε / 2) * M * e ^ ε := mul_le_mul_of_nonneg_right
      (hL1.trans (le_mul_of_one_le_right ((zero_le_one.trans hL).trans hL1) hM1)) hea
    have hsum : 2 * (Λ + Λc) ≤ 9 * (L * ℓ₁) := by linarith only [hΛL, hΛcL]
    have h := mul_le_mul_of_nonneg_left hsum (mul_nonneg (abs_nonneg q) hθ₁)
    have h' := mul_le_mul_of_nonneg_left hq1 (by linarith only [hL] : (0 : ℝ) ≤ 9 * L)
    linarith only [h, h', hLM, h160]
  have hsplit : Real.exp (|q| * ((Λ + Λc) * θ₁)) =
      Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λc * θ₁)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hEm : Real.exp (|q| * (Λ * θ₁)) ≤ Real.exp (|q| * ((Λ + Λc) * θ₁)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hΛc0) hθ₁) (abs_nonneg q))
  have hEE : Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) ≤
      Real.exp (|q| * ((Λ + Λc) * θ₁)) * Real.exp (|q| * ((Λ + Λc) * θ₁)) :=
    mul_self_le_mul_self (Real.exp_pos _).le hEm
  have hG' := fluctuationRow_of_uniform hX₀ (zero_le_one.trans hcγ1) hb' hℓ0 hab hΛc hP0 hC hM he
    hCwG hG
  have hJ' := sharpRow_of_uniform hℓ0.le hab hΛc h40 h4 hP0 hC hCT he hCwJ hsJ
  have hW' := covarianceRow_of_uniform hℓ0 hb' hab hΛc h40 h4 hP0 hC hcγ1 hCw1 he hCwJ hCwΓ hCW
  rw [hsplit] at hG' hJ' hW'
  rw [hsplit] at hEE
  have hK2 : (0 : ℝ) ≤ 2 ^ (2 + 4) * P * (C * ℓ₁) :=
    mul_nonneg (mul_nonneg (by norm_num) hP0) (mul_nonneg hC hℓ0.le)
  have hmax : max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
      Real.exp (|q| * (Λ * θ₁)) * (2 ^ (2 + 4) * P * (C * ℓ₁))) *
      Real.exp (ϑ / ℓ₁ * (Dc * ℓ₁)) * Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1 ≤
      max ((2 / b' * Real.exp (ϑ * Rπ) + |a| * 4 * (Real.exp (|q| * (Λ * θ₁)) *
        Real.exp (|q| * (Λc * θ₁)) * (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λc * θ₁))) *
        (2 ^ (2 + 4) * P * (C * ℓ₁))) * Real.exp (ϑ / ℓ₁ * (Dc * ℓ₁)) *
        Real.exp (ϑ * (Rπ + Rπ))) * cγ) 1 :=
    max_le_max (mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hEE hK2)
        (by positivity : (0 : ℝ) ≤ |a| * 4)) (Real.exp_pos _).le) (Real.exp_pos _).le) _)
      (zero_le_one.trans hcγ1)) le_rfl
  have hK : (0 : ℝ) ≤ |a * b'| * (Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λc * θ₁))) * P *
      ((2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi)) * (C * ℓ₁)) := by
    have : 0 ≤ 2 ^ 6 + 32 * (2 + 4 * |q| * (ℓ₁ * (θ₀ + θ₁)) + Real.pi) := by
      linarith only [h40, Real.pi_pos]
    exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (by positivity)) hP0)
      (mul_nonneg this (mul_nonneg hC hℓ0.le))
  have hεp : 0 ≤ e ^ (2 * ε) := (Real.rpow_pos_of_pos he _).le
  have key := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hmax hK) (show (0 : ℝ) ≤ 112 by norm_num)) hεp
  exact ⟨norm_le_of_sq_le_mul_re hB hdy, hei,
    smallConnection_of_uniform hCV hC (zero_le_one.trans hL) hθ₀ hΛL hq0 hFV, hrow.1, hrow.2,
    le_of_eq_of_le (by ring) hG', le_of_eq_of_le (by ring) hJ',
    le_of_eq_of_le (by ring) (key.trans hW')⟩

/-- **The polymer premise at the source's radius `e^{κ'}`**: the premise `hrq` of the polymer
clause of `WeakenedHolderGaugeBounds` at `r = e^{κ'}`, the radius of the polymer propagators
(`p_X = e^{27κ'}`, QED3.tex:7564–7567 at 31a47c5). The data are those of
`smallCharge_of_uniform` (`ℓ₁ ≥ 1`, `|q| = e`, the reference distances, `Λ ≤ 3 L ℓ₁`,
`s_c = M ℓ₁`, `e₀ = b / ℓ₁`, `S ≤ 24`, `S' ≤ 5/2`). The radius is below the chain's:
`e^{27κ'} ≤ P = M^{27α₀}` (`exp_fermionPolymerRate_le_of_parameterRadius`). The second fermion
condition of `M_F` holds in the carrier's form `128 C_C C e^{27κ'} ≤ M` (the source's
`M ≥ 108π C_V a' exp(27κ')`, eq:constants-M, QED3.tex:20907–20910, which gives
`q(e^{27κ'}) ≤ 1/2`, eq:weakened-walk-contraction, 7516–7520). The FBM1 charge condition
`128 P C K e^ε ≤ 1` is the one of `smallCharge_of_uniform`. -/
theorem smallCharge_polymerRadius_of_uniform {q e ε ℓ₁ θ₀ θ₁ Λ L C CC ϑ b S S' sc M P κ' : ℝ}
    (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) (hℓ : 1 ≤ ℓ₁) (hq : |q| = e)
    (hθ₀ℓ : θ₀ * ℓ₁ = e ^ (-3 / 4 + ε))
    (hθ₁ℓ : θ₁ * ℓ₁ = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hΛ : 1 ≤ Λ) (hΛL : Λ ≤ 3 * (L * ℓ₁)) (hL : 1 ≤ L) (hb : 0 ≤ b) (hC : 0 ≤ C) (hϑ : 0 ≤ ϑ)
    (hS0 : 0 ≤ S) (hS : S ≤ 24) (hS' : S' ≤ 5 / 2) (hM : 0 < M) (hsc : sc = M * ℓ₁)
    (hκ' : 0 ≤ κ') (hκP : Real.exp κ' ^ 27 ≤ P)
    (hMF' : 128 * CC * C * Real.exp (27 * κ') ≤ M)
    (hFH : 128 * P * C * (144 * Real.exp ϑ + 720 * b * L * Real.exp (ϑ * (3 * L))) * e ^ ε ≤ 1) :
    (2 : ℝ) ^ 5 * Real.exp κ' ^ 27 * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * S) +
      4 * (b / ℓ₁) * (S' * (2 * (Real.exp (ϑ * (3 * L)) * (4 * |q| * (Λ * θ₁))))))) *
      (C * ℓ₁) ≤ 1 / 2 := by
  have hℓ0 : 0 < ℓ₁ := lt_of_lt_of_le one_pos hℓ
  obtain ⟨-, hθ₁, -, hq1, -, -⟩ := abs_mul_referenceDistance_le he he1 hε hℓ0 hq hθ₀ℓ hθ₁ℓ
  have hΛθ : |q| * (Λ * θ₁) ≤ 9 * L * e ^ ε := by
    have h := mul_le_mul_of_nonneg_left hΛL (mul_nonneg (abs_nonneg q) hθ₁)
    have h' := mul_le_mul_of_nonneg_left hq1 (by linarith only [hL] : (0 : ℝ) ≤ 3 * L)
    linarith only [h, h']
  have h27 : Real.exp κ' ^ 27 = Real.exp (27 * κ') := by
    rw [← Real.exp_nat_mul]; norm_num
  have hK : 0 ≤ 144 * Real.exp ϑ + 720 * b * L * Real.exp (ϑ * (3 * L)) := by
    have : 0 ≤ L := by linarith only [hL]
    positivity
  exact polymerRow_of_uniform hℓ0 hC (one_le_pow₀ (Real.one_le_exp hκ')) hκP hM hsc hK he
    (connectionRow_mul_le hϑ hℓ hb hS0 hS hS' hθ₁ (zero_le_one.trans hΛ) he hq1 hΛθ)
    (h27 ▸ hMF') hFH

/-- **The cube side exceeds four blocks**: `4 L < M` and `s_c = M ℓ₁` give `4 L ℓ₁ < s_c`. -/
theorem four_mul_mul_lt_of_eq {L M ℓ₁ sc : ℕ} (hℓ : 0 < ℓ₁) (h : 4 * L < M)
    (hsc : sc = M * ℓ₁) : 4 * (L * ℓ₁) < sc := by
  subst hsc; rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right h hℓ

/-- **The parameter radius at `α₀ = 1/54`**: `((x^{1/54})^{27})² = x` for `x ≥ 0`
(`27 α₀ = 1/2`, QED3.tex eq:constants-M). -/
theorem rpow_one_div_fiftyFour_pow_sq {x : ℝ} (hx : 0 ≤ x) :
    ((x ^ (1 / 54 : ℝ)) ^ 27) ^ 2 = x := by
  rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

/-- **The coarse frame factor is absorbed** (home: `ContourRadii`, after
`transport_hypotheses_le`; Divergences DEF-CHAMBER-HK-PHASE): in NLM1's regime (the hypotheses of
`transport_hypotheses_le`), a coarse phase map of length `Λ_c` with `2 Λ_c ≤ 3 L ℓ₁` has
`|q| Λ_c θ₁ ≤ 1/4`, so the frame factor `ρ_c = e^{|q| Λ_c θ₁}` of the source coarse phases is at
most `e^{1/4}`. At the source data `Λ_c = 3 L^k ⌊L/2⌋`, `ℓ₁ = L^k` this is
`exp_abs_mul_coarseTransportLength_le`. -/
theorem abs_mul_coarseLength_le {e ε M : ℝ} (he : 0 < e) (hε : 0 ≤ ε) (he4 : e ^ ε ≤ 1 / 4)
    (hM : 1 ≤ M) (h3M : 3 * M * e ^ ε ≤ 1) (h88 : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) {L : ℕ}
    (hL : 1 ≤ L) (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) {q θ₀ θ₁ Λc : ℝ}
    {ℓ₁ sc : ℕ} (hq : |q| = e) (hθ₀ : θ₀ * ℓ₁ ≤ e ^ (-3 / 4 + ε)) (hθ₁0 : 0 ≤ θ₁)
    (hθ₁ : θ₁ * ℓ₁ ≤ e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hsc : (sc : ℝ) ≤ M * ℓ₁) (hΛc : 2 * Λc ≤ 3 * (L * ℓ₁)) :
    |q| * (Λc * θ₁) ≤ 1 / 4 ∧ Real.exp (|q| * (Λc * θ₁)) ≤ Real.exp (1 / 4) := by
  obtain ⟨-, -, h⟩ := transport_hypotheses_le he hε he4 hM h3M h88 hL h160 hq hθ₀ hθ₁0 hθ₁ hsc
    hΛc
  have h4 : 2 * |q| * (2 * Λc * θ₁) = 4 * (|q| * (Λc * θ₁)) := by ring
  have h' : |q| * (Λc * θ₁) ≤ 1 / 4 := by linarith only [h, h4]
  exact ⟨h', Real.exp_le_exp.2 h'⟩

/-- **The source coarse length is at most half the transport length**: `Λ_c = 3 L^k ⌊L/2⌋`
(the length of `coarseTransportMap` in `coarseTransportMap_frame_conditions`) has
`2 Λ_c ≤ 3 L ℓ₁` at `ℓ₁ = L^k`. -/
theorem two_mul_coarseTransportLength_le (L k : ℕ) :
    2 * ((((2 + 1) * (L ^ k * (L / 2)) : ℕ) : ℝ)) ≤ 3 * ((L : ℝ) * ((L ^ k : ℕ) : ℝ)) := by
  have h : 2 * (L / 2) ≤ L := Nat.mul_div_le L 2
  have h' : 2 * ((2 + 1) * (L ^ k * (L / 2))) ≤ 3 * (L * L ^ k) :=
    calc 2 * ((2 + 1) * (L ^ k * (L / 2))) = 3 * (L ^ k * (2 * (L / 2))) := by ring
      _ ≤ 3 * (L ^ k * L) := by gcongr
      _ = 3 * (L * L ^ k) := by ring
  exact_mod_cast h'

/-- **The frame factor at the source data is at most `e^{1/4}`** (Divergences
DEF-CHAMBER-HK-PHASE): in NLM1's regime at `ℓ₁ = L^k`, the coarse transports of
`coarseTransportMap_frame_conditions` (length `Λ_c = 3 L^k ⌊L/2⌋`) have
`ρ_c = e^{|q| Λ_c θ₁} ≤ e^{1/4}`. -/
theorem exp_abs_mul_coarseTransportLength_le {e ε M : ℝ} (he : 0 < e) (hε : 0 ≤ ε)
    (he4 : e ^ ε ≤ 1 / 4) (hM : 1 ≤ M) (h3M : 3 * M * e ^ ε ≤ 1)
    (h88 : 88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1) {L k : ℕ} (hL : 1 ≤ L)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) {q θ₀ θ₁ : ℝ} {sc : ℕ}
    (hq : |q| = e) (hθ₀ : θ₀ * (L ^ k : ℕ) ≤ e ^ (-3 / 4 + ε)) (hθ₁0 : 0 ≤ θ₁)
    (hθ₁ : θ₁ * (L ^ k : ℕ) ≤ e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    (hsc : (sc : ℝ) ≤ M * (L ^ k : ℕ)) :
    Real.exp (|q| * ((((2 + 1) * (L ^ k * (L / 2)) : ℕ) : ℝ) * θ₁)) ≤ Real.exp (1 / 4) :=
  (abs_mul_coarseLength_le he hε he4 hM h3M h88 hL h160 hq hθ₀ hθ₁0 hθ₁ hsc
    (two_mul_coarseTransportLength_le L k)).2

end Uniform

section Witness

/-! ### The hypotheses of the norm clause are jointly satisfiable

prop:ordered-constants (QED3.tex:20899–20923 and 21138–21149 at 31a47c5) fixes, in this order,
`L`, the photon and fermion constants, a power `M` of `L` (eq:constants-M), the weights, and a
running-charge ceiling `ē₀ > 0` below which every charge condition holds. -/

open Filter Topology Polymer

/-- A charge condition `A e^s ≤ c` with `c > 0` and a positive rate `s` holds for every small
positive charge. -/
theorem eventually_mul_rpow_le (A : ℝ) {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), A * e ^ s ≤ c := by
  have h : Tendsto (fun e : ℝ ↦ A * e ^ s) (𝓝[>] 0) (𝓝 (A * 0 ^ s)) :=
    ((Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto.mono_left
      nhdsWithin_le_nhds).const_mul A
  rw [Real.zero_rpow hs.ne', mul_zero] at h
  exact h.eventually_le_const hc

/-- A property of every small positive real holds on an interval `(0, ē]` with `ē > 0`. -/
theorem exists_pos_forall_le_of_eventually_nhdsGT {P : ℝ → Prop}
    (h : ∀ᶠ e in 𝓝[>] (0 : ℝ), P e) : ∃ ē : ℝ, 0 < ē ∧ ∀ e, 0 < e → e ≤ ē → P e := by
  obtain ⟨ē, hē, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  exact ⟨ē, hē, fun e he heē ↦ hsub ⟨he, heē⟩⟩

/-- **The printed common constant is at least one** (home: `TopSystem`, after
`topConst₁_le_topConst`): for `γ_w ≥ 0` and `M ≥ 1`, `C_w = 64 K_pol C_w^{(1)} ≥ 1`
(eq:rgcov-top-constants, QED3.tex:12900–12905 at 31a47c5). -/
theorem one_le_topConst {CF CP γw M : ℝ} (hγw : 0 ≤ γw) (hM : 1 ≤ M) :
    1 ≤ topConst CF CP γw M := by
  have h1 : 1 ≤ Real.exp (2 * γw) := Real.one_le_exp (by linarith only [hγw])
  have h2 : 1 ≤ M ^ (27 / 54 : ℝ) := Real.one_le_rpow hM (by norm_num)
  have h4 : 4 ≤ topConst₁ CF CP γw M := le_trans (by nlinarith) (four_exp_le_topConst₁ CF CP γw M)
  have hK := Polymer.one_le_count₀
  rw [topConst]; nlinarith

/-- **The printed common constant dominates its entries** (home: `TopSystem`): for `γ_w ≥ 0` and
`M ≥ 1`, every `x ≤ C_w^{(1)}` has `x ≤ C_w = 64 K_pol C_w^{(1)}`. -/
theorem le_topConst_of_le_topConst₁ {CF CP γw M x : ℝ} (hγw : 0 ≤ γw) (hM : 1 ≤ M)
    (hx : x ≤ topConst₁ CF CP γw M) : x ≤ topConst CF CP γw M := by
  have h1 : 1 ≤ Real.exp (2 * γw) := Real.one_le_exp (by linarith only [hγw])
  have h2 : 1 ≤ M ^ (27 / 54 : ℝ) := Real.one_le_rpow hM (by norm_num)
  have h4 : 4 ≤ topConst₁ CF CP γw M := le_trans (by nlinarith) (four_exp_le_topConst₁ CF CP γw M)
  have hK := Polymer.one_le_count₀
  refine hx.trans ?_
  rw [topConst]; nlinarith

/-- **The carrier's fermion constant `C^F`, uniform in the fine penalty**: for `L > 1` there is
`C^F` above the three fermion rows of the chain at the sharp frame factor (`e^{1/2}` for one
phase, `exp(1)` for two, `smallCharge_of_uniform`): the `H^♯` row `b e^{1/2} r²⁷ (640 + 32π) C`
and, at every `b' ∈ [1 - L⁻¹, 1]` (the range of FBM1's `b_k`, `k ≥ 1`), the polymer row
`b b' exp(1) 2⁶ r²⁷ C e^{ϑ D_c} e^{-(κ + κ₀ + 3)}` and the covariance row
`(2/b') e^{ϑ R_π} + 4 (b/b') exp(1) 2⁶ r²⁷ C e^{ϑ D_c} e^{2ϑ R_π}`. These rows are at the
carrier's `∃` constants `(ϑ, C)` of `exists_weakenedFamiliesC_covariance_spec_of_gauge`, NOT at
the printed constants of prop:coarse-local-family-bounds (QED3.tex:7794–7808; Divergences
DEF-CHAMBER-HK-PHASE); at `a' = C`, `γ = ϑ` they are below the printed `C^F`
(`fermionRows_le_printedFermionConstant`). -/
theorem exists_fermionRowConstant (L : ℕ) (hL1 : 1 < L) (b ϑ C κd r Dc Rπ : ℝ) :
    ∃ CF : ℝ, b * Real.exp (1 / 2) * r ^ 27 * (640 + 32 * Real.pi) * C ≤ CF ∧
      ∀ b' : ℝ, 1 - (L : ℝ)⁻¹ ≤ b' → b' ≤ 1 →
        b * b' * Real.exp 1 * (2 ^ 6 * r ^ 27 * C) * Real.exp (ϑ * Dc) *
          (Real.exp (κd + decay₀ + 3))⁻¹ ≤ CF ∧
        2 / b' * Real.exp (ϑ * Rπ) + b / b' * 4 * (Real.exp 1 * (2 ^ 6 * r ^ 27 * C)) *
          Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ)) ≤ CF := by
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have hLi : (L : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hL2
  have hG : ∀ {b' x y z u v : ℝ}, 0 ≤ b' → b' ≤ 1 →
      x * b' * y * z * u * v ≤ |x * y * z * u * v| := fun {b' x y z u v} h0 h1 ↦ by
    rw [show x * b' * y * z * u * v = b' * (x * y * z * u * v) by ring]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) h0).trans
      (mul_le_of_le_one_left (abs_nonneg _) h1)
  have hΓ : ∀ {b' x y z u v : ℝ}, 1 / 2 ≤ b' →
      2 / b' * x + y / b' * 4 * z * u * v ≤ 2 * |2 * x + y * 4 * z * u * v| :=
      fun {b' x y z u v} h ↦ by
    rw [show 2 / b' * x + y / b' * 4 * z * u * v = (2 * x + y * 4 * z * u * v) / b' by ring,
      div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (2 * x + y * 4 * z * u * v), le_abs_self (2 * x + y * 4 * z * u * v)]
  refine ⟨max _ (max _ _), le_max_left _ _, fun b' hb'1 hb'2 ↦ ⟨(hG (by linarith) hb'2).trans
    (le_max_of_le_right (le_max_left _ _)), (hΓ (by linarith)).trans
    (le_max_of_le_right (le_max_right _ _))⟩⟩

/-- **The fermion rows below FBM1's printed `C^F`** (reduction, NOT the source statement: the
identification of the carrier's `∃` constants `(ϑ, C)` of
`exists_weakenedFamiliesC_covariance_spec_of_gauge` with the printed rate and row constant
`(γ, a')`, QED3.tex:7151–7154 at 31a47c5, is owed; Divergences DEF-CHAMBER-HK-PHASE). With the
printed `C_Γ = 2 (1 + 2e)/b_- + 128 e (1 + 2e)² a'`,
`C_1 = max{304 e max(1, b) a' M^{27α₀}, C_Γ M^{27α₀}, 32 e max(1, b²) a' e^{27κ'}}` and
`C^F = 2 max{C_1, C_By, 304 e max(1, b) a', C_Γ, e b² (32 a')²}` (QED3.tex:20966–20971 and
eq:constants-fermion-calibration, 20974–20984; `r = M^{α₀}`, `b_- = 1 - L⁻¹`) at any `a' ≥ C`
(the chain takes `a' = 2 C`, `weakenedFamilyRows_le_printedFamilyBounds`): for
`0 ≤ b ≤ 1` (the source keeps `b = 1`, QED3.tex:20963), `C ≥ 0`, `r ≥ 1`, `ϑ D_c ≥ 0`,
`ϑ (D_c + 2 R_π) ≤ 1` and `ϑ D_c ≤ W` (`fermionRate_conditions_of_mul_le` under the printed
`γ L ≤ 1/6`, QED3.tex:7776–7777), the three fermion rows of
`exists_fermionRowConstant` at the sharp frame factor are at most `C^F` at every
`b' ∈ [b_-, 1]`. -/
theorem fermionRows_le_printedFermionConstant {L : ℕ} (hL : 2 ≤ L)
    {b C a' r ϑ Dc Rπ W κ' CBy : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hC : 0 ≤ C) (hCa : C ≤ a')
    (hr : 1 ≤ r) (hDc : 0 ≤ ϑ * Dc) (hD : ϑ * (Dc + 2 * Rπ) ≤ 1) (hW : ϑ * Dc ≤ W) :
    ∀ CΓ CF : ℝ, CΓ = 2 * (1 + 2 * Real.exp 1) / (1 - (L : ℝ)⁻¹) +
        128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * a' →
      CF = 2 * max (max (304 * Real.exp 1 * max 1 b * a' * r ^ 27) (max (CΓ * r ^ 27)
          (32 * Real.exp 1 * max 1 (b ^ 2) * a' * Real.exp (27 * κ'))))
        (max CBy (max (304 * Real.exp 1 * max 1 b * a')
          (max CΓ (Real.exp 1 * b ^ 2 * (32 * a') ^ 2)))) →
      b * Real.exp (1 / 2) * r ^ 27 * (640 + 32 * Real.pi) * C ≤ CF ∧
      ∀ b' : ℝ, 1 - (L : ℝ)⁻¹ ≤ b' → b' ≤ 1 →
        b * b' * Real.exp 1 * (2 ^ 6 * r ^ 27 * C) * Real.exp (ϑ * Dc) * (Real.exp W)⁻¹ ≤ CF ∧
        2 / b' * Real.exp (ϑ * Rπ) + b / b' * 4 * (Real.exp 1 * (2 ^ 6 * r ^ 27 * C)) *
          Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ)) ≤ CF := by
  intro CΓ CF hCΓ hCF
  have ha : 0 ≤ a' := hC.trans hCa
  have key : b * Real.exp (1 / 2) * r ^ 27 * (640 + 32 * Real.pi) * a' ≤ CF ∧
          ∀ b' : ℝ, 1 - (L : ℝ)⁻¹ ≤ b' → b' ≤ 1 →
            b * b' * Real.exp 1 * (2 ^ 6 * r ^ 27 * a') * Real.exp (ϑ * Dc) * (Real.exp W)⁻¹ ≤ CF ∧
            2 / b' * Real.exp (ϑ * Rπ) + b / b' * 4 * (Real.exp 1 * (2 ^ 6 * r ^ 27 * a')) *
              Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ)) ≤ CF := by
    have he := Real.exp_pos 1
    have hh : (3 : ℝ) / 2 ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have hee : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hr27 : 1 ≤ r ^ 27 := one_le_pow₀ hr
    have hCr : 0 ≤ a' * r ^ 27 := mul_nonneg ha (zero_le_one.trans hr27)
    have hmb : b ≤ max 1 b := le_max_right _ _
    have hm0 : 0 ≤ max 1 b := zero_le_one.trans (le_max_left _ _)
    have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hLi : (L : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hL'
    have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := by linarith
    have hA : 2 * (304 * Real.exp 1 * max 1 b * a' * r ^ 27) ≤ CF := by
      rw [hCF]; exact mul_le_mul_of_nonneg_left (le_max_of_le_left (le_max_left _ _)) (by norm_num)
    have hG : 2 * (CΓ * r ^ 27) ≤ CF := by
      rw [hCF]
      exact mul_le_mul_of_nonneg_left (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))
        (by norm_num)
    have hk : 0 ≤ Real.exp 1 * (a' * r ^ 27) := mul_nonneg he.le hCr
    refine ⟨?_, fun b' hb'1 hb'2 ↦ ⟨?_, ?_⟩⟩
    · have h1 : 640 + 32 * Real.pi ≤ 608 * Real.exp (1 / 2) := by
        linarith [Real.pi_le_four]
      calc b * Real.exp (1 / 2) * r ^ 27 * (640 + 32 * Real.pi) * a'
          = b * (a' * r ^ 27) * (Real.exp (1 / 2) * (640 + 32 * Real.pi)) := by ring
        _ ≤ max 1 b * (a' * r ^ 27) * (Real.exp (1 / 2) * (608 * Real.exp (1 / 2))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hmb hCr)
              (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (by positivity)
              (mul_nonneg hm0 hCr)
        _ = 2 * (304 * Real.exp 1 * max 1 b * a' * r ^ 27) := by rw [← hee]; ring
        _ ≤ CF := hA
    · have hb'0 : 0 < b' := hbm0.trans_le hb'1
      have hbb : b * b' ≤ max 1 b := (mul_le_of_le_one_right hb0 hb'2).trans hmb
      have hE : Real.exp (ϑ * Dc) * (Real.exp W)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, ← Real.exp_sub, ← Real.exp_zero]
        exact Real.exp_le_exp.2 (by linarith)
      have hX : 0 ≤ 64 * Real.exp 1 * (a' * r ^ 27) := mul_nonneg (by positivity) hCr
      have hm : 0 ≤ Real.exp 1 * (a' * r ^ 27) * max 1 b := mul_nonneg hk hm0
      calc _ = 64 * Real.exp 1 * (a' * r ^ 27) * (b * b') *
            (Real.exp (ϑ * Dc) * (Real.exp W)⁻¹) := by ring
        _ ≤ 64 * Real.exp 1 * (a' * r ^ 27) * max 1 b * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hbb hX) hE (by positivity) (mul_nonneg hX hm0)
        _ ≤ 2 * (304 * Real.exp 1 * max 1 b * a' * r ^ 27) := by linarith
        _ ≤ CF := hA
    · have hb'0 : 0 < b' := hbm0.trans_le hb'1
      have hRe : Real.exp (ϑ * Rπ) ≤ (1 + 2 * Real.exp 1) * r ^ 27 := by
        have h1 : Real.exp (ϑ * Rπ) ≤ Real.exp 1 := Real.exp_le_exp.2 (by linarith)
        nlinarith [mul_nonneg he.le (sub_nonneg.2 hr27)]
      have h2b : 2 / b' ≤ 2 / (1 - (L : ℝ)⁻¹) :=
        div_le_div_of_nonneg_left (by norm_num) hbm0 hb'1
      have hT1 : 2 / b' * Real.exp (ϑ * Rπ) ≤
          2 / (1 - (L : ℝ)⁻¹) * ((1 + 2 * Real.exp 1) * r ^ 27) :=
        mul_le_mul h2b hRe (Real.exp_pos _).le (div_nonneg (by norm_num) hbm0.le)
      have hbb : b / b' ≤ 2 := by rw [div_le_iff₀ hb'0]; linarith
      have hE2 : Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ)) ≤ Real.exp 1 := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      have h256 : 0 ≤ 256 * (Real.exp 1 * (a' * r ^ 27)) := mul_nonneg (by norm_num) hk
      have h3 : 0 ≤ Real.exp 1 ^ 2 * (Real.exp 1 * (a' * r ^ 27)) := mul_nonneg (sq_nonneg _) hk
      have hT2 : b / b' * 4 * (Real.exp 1 * (2 ^ 6 * r ^ 27 * a')) * Real.exp (ϑ * Dc) *
          Real.exp (ϑ * (Rπ + Rπ)) ≤ 128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * a' * r ^ 27 := by
        calc _ = 256 * (Real.exp 1 * (a' * r ^ 27)) * (b / b') *
              (Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ))) := by ring
          _ ≤ 256 * (Real.exp 1 * (a' * r ^ 27)) * 2 * Real.exp 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hbb h256) hE2 (by positivity)
                (mul_nonneg h256 (by norm_num))
          _ ≤ _ := by nlinarith
      have hCΓ0 : 0 ≤ CΓ := by
        rw [hCΓ]
        exact add_nonneg (div_nonneg (by positivity) hbm0.le) (mul_nonneg (by positivity) ha)
      have hCΓr : 0 ≤ CΓ * r ^ 27 := mul_nonneg hCΓ0 (zero_le_one.trans hr27)
      calc _ ≤ 2 / (1 - (L : ℝ)⁻¹) * ((1 + 2 * Real.exp 1) * r ^ 27) +
            128 * Real.exp 1 * (1 + 2 * Real.exp 1) ^ 2 * a' * r ^ 27 := add_le_add hT1 hT2
        _ = CΓ * r ^ 27 := by rw [hCΓ]; ring
        _ ≤ 2 * (CΓ * r ^ 27) := by linarith
        _ ≤ CF := hG
  -- the rows increase with the row constant
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have h64 : 2 ^ 6 * r ^ 27 * C ≤ 2 ^ 6 * r ^ 27 * a' :=
    mul_le_mul_of_nonneg_left hCa (mul_nonneg (by norm_num) (pow_nonneg hr0 _))
  have he1 : 0 ≤ Real.exp 1 := (Real.exp_pos _).le
  refine ⟨(mul_le_mul_of_nonneg_left hCa (mul_nonneg (mul_nonneg (mul_nonneg hb0
    (Real.exp_pos _).le) (pow_nonneg hr0 _)) (by positivity))).trans key.1,
    fun b' hb'1 hb'2 ↦ ?_⟩
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hb'0 : 0 ≤ b' := by
    have : (L : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hL'
    linarith
  have hbb : 0 ≤ b / b' * 4 := mul_nonneg (div_nonneg hb0 hb'0) (by norm_num)
  refine ⟨le_trans ?_ (key.2 b' hb'1 hb'2).1, le_trans ?_ (key.2 b' hb'1 hb'2).2⟩
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h64 (mul_nonneg (mul_nonneg hb0 hb'0) he1))
      (Real.exp_pos _).le) (inv_pos.2 (Real.exp_pos _)).le
  · refine add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h64 he1) hbb)
      (Real.exp_pos _).le) (Real.exp_pos _).le) _

/-- **Witness of the rate hypotheses of `fermionRows_le_printedFermionConstant`**: a rate `ϑ ≥ 0`
with the printed `ϑ L ≤ 1/6` (QED3.tex:7776–7777 at 31a47c5) and block data `D_c, R_π ≥ 0` with
`D_c + 2 R_π ≤ 6 L` (at the torus blocks `D_c = 3`, `R_π = 3 (L - 1)`, the block maps of
`torusBlockIndex`), at `W = κ + κ₀ + 3` with `κ ≥ 0`, have `ϑ D_c ≥ 0`, `ϑ (D_c + 2 R_π) ≤ 1` and
`ϑ D_c ≤ W`. -/
theorem fermionRate_conditions_of_mul_le {L ϑ κd Dc Rπ : ℝ} (hϑ : 0 ≤ ϑ) (h6 : ϑ * L ≤ 1 / 6)
    (hDc : 0 ≤ Dc) (hRπ : 0 ≤ Rπ) (hDR : Dc + 2 * Rπ ≤ 6 * L) (hκ : 0 ≤ κd) :
    0 ≤ ϑ * Dc ∧ ϑ * (Dc + 2 * Rπ) ≤ 1 ∧ ϑ * Dc ≤ κd + decay₀ + 3 := by
  have hd := decay₀_nonneg
  have h1 : ϑ * (Dc + 2 * Rπ) ≤ 1 :=
    calc ϑ * (Dc + 2 * Rπ) ≤ ϑ * (6 * L) := mul_le_mul_of_nonneg_left hDR hϑ
      _ = 6 * (ϑ * L) := by ring
      _ ≤ 1 := by linarith
  have h2 : ϑ * Dc ≤ ϑ * (Dc + 2 * Rπ) := mul_le_mul_of_nonneg_left (by linarith) hϑ
  exact ⟨mul_nonneg hϑ hDc, h1, by linarith⟩

/-- **Witness for the hypotheses of
`exists_constants_activityNorm_reblockFamily_chamberFluctuationLogarithm_le`**, in the order of
prop:ordered-constants (QED3.tex:20899–20923, 21138–21149 at 31a47c5). For odd `L > 1` and the
constants `(ϑ, C, C_V, C_C, C_P, γ_P)` of that theorem there is a polymer decay rate `κ` with
eq:rg-contraction-polymer-parameters; every sufficiently large power `M` of `L` satisfies the
instance's form of eq:constants-M (`M ≥ L²`, `M > 4L`, the two fermion conditions of `M_F` in
the carrier's form `M ≥ (128 C_C C)²` and `M ≥ 128 C_C C e^{27κ'}` at the printed
`κ' = κ_w + κ₀`, `κ_w = κ + κ₀ + 3` (QED3.tex:20907–20910, 7513, 8242 at 31a47c5; the source's
`(108π C_V a')²` and `108π C_V a' exp(27κ')`, giving eq:weakened-walk-contraction at the radii
`M^{α₀}` and `e^{κ'}`: `connectionRow_of_uniform`, `smallCharge_polymerRadius_of_uniform`),
`804 α₀ log M ≤ γ_P M`, `M^{α₀} ≥ 1 + e^{κ̂}`); for every `D_c, R_π`, every rate `γ_w ≥ 0`
and every fermion constant `C^F` above the fermion rows at the sharp frame factor at every fine
penalty `b' ∈ [1 - L⁻¹, 1]` (the range of FBM1's `b_k`, `k ≥ 1`: `sub_le_blockPenaltyCoeff`,
`blockPenaltyCoeff_le_one`; such a `C^F` is the printed `C^F` of
eq:constants-fermion-calibration, `fermionRows_le_printedFermionConstant`, or
`exists_fermionRowConstant`), the printed weight
`C_w = 64 K_pol max{C^F, C^P, 4 e^{2γ_w} M^{27α₀}}`, `C^P = 116 C_P M^{402α₀}` (`topConst`,
eq:rgcov-top-constants, QED3.tex:12900–12905 at 31a47c5) is at least `1` and above those rows and
`C^P`, so that `C_w` does not depend on the scale; and for every `c_γ`,
`C_T` and `0 < ε ≤ 1/200` there is a charge ceiling `ē > 0` such that every charge
`0 < e ≤ ē` satisfies all the instance's charge conditions. The rate `γ_w` and `c_γ` (the row
sums at `γ_w`) are not constrained here: `exists_summabilityConstant` gives `c_γ`. -/
theorem exists_pow_chargeCeiling_activityNorm_conditions (L : ℕ) (hL : Odd L) (hL1 : 1 < L)
    (b ϑ C CV CC CP : ℝ) {γP : ℝ} (hγP : 0 < γP) :
    ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
    ∀ᶠ M in Filter.map (L ^ ·) atTop, L ^ 2 ≤ M ∧ 4 * L < M ∧ (128 * CC * C) ^ 2 ≤ M ∧
      128 * CC * C * Real.exp (27 * (κd + decay₀ + 3 + decay₀)) ≤ M ∧
      804 * (1 / 54 : ℝ) * Real.log M ≤ γP * M ∧
      Real.exp ((2 * L + 1) ^ 3 * κd + Real.log (6 * sizeConst)) ≤ (M : ℝ) ^ (1 / 54 : ℝ) - 1 ∧
      ∀ Dc Rπ γw CF : ℝ, 0 ≤ γw →
      b * Real.exp (1 / 2) * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * (640 + 32 * Real.pi) * C ≤ CF →
      (∀ b' : ℝ, 1 - (L : ℝ)⁻¹ ≤ b' → b' ≤ 1 →
        b * b' * Real.exp 1 * (2 ^ 6 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * C) *
          Real.exp (ϑ * Dc) * (Real.exp (κd + decay₀ + 3))⁻¹ ≤ CF ∧
        2 / b' * Real.exp (ϑ * Rπ) + b / b' * 4 * (Real.exp 1 * (2 ^ 6 * ((M : ℝ) ^ (1 /
          54 : ℝ)) ^ 27 * C)) * Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ)) ≤ CF) →
      ∀ Cw : ℝ, Cw = topConst CF (116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402) γw M → 1 ≤ Cw ∧
      b * Real.exp (1 / 2) * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * (640 + 32 * Real.pi) * C ≤ Cw ∧
      (∀ b' : ℝ, 1 - (L : ℝ)⁻¹ ≤ b' → b' ≤ 1 →
        b * b' * Real.exp 1 * (2 ^ 6 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * C) *
          Real.exp (ϑ * Dc) * (Real.exp (κd + decay₀ + 3))⁻¹ ≤ Cw ∧
        2 / b' * Real.exp (ϑ * Rπ) + b / b' * 4 * (Real.exp 1 * (2 ^ 6 * ((M : ℝ) ^ (1 /
          54 : ℝ)) ^ 27 * C)) * Real.exp (ϑ * Dc) * Real.exp (ϑ * (Rπ + Rπ)) ≤ Cw) ∧
      116 * CP * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 402 ≤ Cw ∧
      ∀ cγ CT ε : ℝ, 0 < ε → ε ≤ 1 / 200 → ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
        e ≤ 1 ∧
        88 * M ^ 3 * e ^ (1 / 4 - 6 * ε) ≤ 1 ∧
        160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1 ∧
        e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1 ∧
        10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * e ^ (1 / 4 - 5 * ε) ≤ 1 ∧
        10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κd) * L ^ 3 * e ^ ε ≤ 1 ∧
        2 * CV * C * (1 + 3 * L) * e ^ ε ≤ 1 ∧
        128 * ((M : ℝ) ^ (1 / 54 : ℝ)) ^ 27 * C * (144 * Real.exp ϑ + 720 * b * L * Real.exp (ϑ *
          (3 * L))) * e ^ ε ≤ 1 ∧
        32 * Cw * CT * e ^ (3 * ε / 2) ≤ 1 ∧
        16 * sizeConst * cγ * Cw * CT ^ 2 * M ^ 3 * e ^ (ε / 2) ≤ 1 ∧
        112 * Cw ^ 2 * cγ * e ^ (2 * ε) ≤ 3 ∧
        2 * Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * e ^ (ε / 4) ≤ 1 := by
  have hL3 : 3 ≤ L := by obtain ⟨r, rfl⟩ := hL; omega
  have hL3' : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have hd₀ : 0 ≤ decay₀ := decay₀_nonneg
  refine ⟨9 * decay₀ + 7, by linarith, ?_, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 hL3') (by linarith : (0 : ℝ) ≤ 3 * decay₀ + 3)]
  have hLt : Tendsto (fun j : ℕ ↦ ((L ^ j : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hL1)
  have hlog : ∀ᶠ x : ℝ in atTop, 804 * (1 / 54 : ℝ) * Real.log x ≤ γP * x := by
    filter_upwards [Real.isLittleO_log_id_atTop.bound
      (show 0 < γP / (804 * (1 / 54)) by positivity), eventually_ge_atTop 0] with x hx hx0
    simp only [Real.norm_eq_abs, id, abs_of_nonneg hx0] at hx
    calc 804 * (1 / 54 : ℝ) * Real.log x ≤ 804 * (1 / 54) * (γP / (804 * (1 / 54)) * x) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) (by norm_num)
      _ = γP * x := by field_simp
  have hexp : ∀ᶠ x : ℝ in atTop, Real.exp ((2 * L + 1) ^ 3 * (9 * decay₀ + 7) +
      Real.log (6 * sizeConst)) ≤ x ^ (1 / 54 : ℝ) - 1 :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 54)).eventually_ge_atTop
      (Real.exp ((2 * L + 1) ^ 3 * (9 * decay₀ + 7) + Real.log (6 * sizeConst)) + 1)).mono
      fun x hx ↦ by linarith
  refine Filter.eventually_map.2 ?_
  filter_upwards [eventually_ge_atTop 3, hLt.eventually (eventually_ge_atTop ((128 * CC * C) ^ 2)),
    hLt.eventually (eventually_ge_atTop
      (128 * CC * C * Real.exp (27 * (9 * decay₀ + 7 + decay₀ + 3 + decay₀)))),
    hLt.eventually hlog, hLt.eventually hexp] with j hj h1 h1' h2 h3
  have hL2 : L ^ 2 ≤ L ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  have h4L : 4 * L < L ^ j := by
    have h9 : 9 ≤ L * L := Nat.mul_le_mul hL3 hL3
    calc 4 * L < 9 * L := by omega
      _ ≤ L * L * L := Nat.mul_le_mul_right L h9
      _ = L ^ 3 := by ring
      _ ≤ L ^ j := Nat.pow_le_pow_right (by omega) hj
  refine ⟨hL2, h4L, h1, h1', h2, h3, fun Dc Rπ γw CF hγw hCFJ hCFGΓ Cw hCw ↦ ?_⟩
  subst hCw
  have hM1 : (1 : ℝ) ≤ ((L ^ j : ℕ) : ℝ) := Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by omega))
  refine ⟨one_le_topConst hγw hM1,
    le_topConst_of_le_topConst₁ hγw hM1 (hCFJ.trans (le_topConst₁_left _ _ _ _)),
    fun b' hb'1 hb'2 ↦ ⟨le_topConst_of_le_topConst₁ hγw hM1
      ((hCFGΓ b' hb'1 hb'2).1.trans (le_topConst₁_left _ _ _ _)),
      le_topConst_of_le_topConst₁ hγw hM1
        ((hCFGΓ b' hb'1 hb'2).2.trans (le_topConst₁_left _ _ _ _))⟩,
    le_topConst_of_le_topConst₁ hγw hM1 (le_topConst₁_right _ _ _ _),
    fun cγ CT ε hε hε' ↦ exists_pos_forall_le_of_eventually_nhdsGT ?_⟩
  have h6 : 0 < 1 / 4 - 6 * ε := by linarith
  have h5 : 0 < 1 / 4 - 5 * ε := by linarith
  have hch : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1 :=
    ((eventually_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4)).and
      (eventually_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 2) hε)).mono fun e he ↦ by
        rw [one_mul, one_mul] at he; linarith [he.1, he.2]
  exact ((eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds).and <|
    (eventually_mul_rpow_le _ one_pos h6).and <| (eventually_mul_rpow_le _ one_pos hε).and <|
    hch.and <| (eventually_mul_rpow_le _ one_pos h5).and <|
    (eventually_mul_rpow_le _ one_pos hε).and <| (eventually_mul_rpow_le _ one_pos hε).and <|
    (eventually_mul_rpow_le _ one_pos hε).and <|
    (eventually_mul_rpow_le _ one_pos (by positivity)).and <|
    (eventually_mul_rpow_le _ one_pos (by positivity)).and <|
    (eventually_mul_rpow_le _ (by norm_num) (by positivity)).and <|
    eventually_mul_rpow_le _ one_pos (by positivity)

/-- **The summability constant `c_γ`, independent of the torus** (QED3.tex:6228–6236 at 31a47c5:
`c_γ` bounds `sup_Υ ∑_{Υ'} e^{-γ_w d(Υ, Υ')}` over basis elements and
`sup_b ∑_{b'} e^{-γ_w d(b, b')}` over unit bonds, "the counts above make `c_γ` independent of
`k, ℓ`"; QED3.tex:11812, the kernel summation of `Γ_k`): for the side `L`, the basis index
type `κ` and rates `γ_w, ϑ > 0` there is `c_γ ≥ 1` bounding, on every torus `(ℤ/(L N))³`, the
bond and basis row sums at `γ_w` (`sum_exp_neg_mul_norm_valMinAbs_site_le`,
`sum_exp_neg_mul_setTorusSupDist_sliceBasisSites_le`) and the row sums `∑_{y'} e^{-ϑ d(y, y')}`
in the torus distance (`sum_exp_neg_mul_torusDist_le`). -/
theorem exists_summabilityConstant (L : ℕ) [NeZero L] (κ : Type*) [Fintype κ] {γw ϑ : ℝ}
    (hγw : 0 < γw) (hϑ : 0 < ϑ) :
    ∃ cγ : ℝ, 1 ≤ cγ ∧ ∀ (N : ℕ) [NeZero N],
      (∀ x : Fin 3 → ZMod (L * N), ∑ j : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3),
        Real.exp (-(γw * ‖fun σ ↦ (x σ - j.site σ).valMinAbs‖)) ≤ cγ) ∧
      (∀ Υ : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N,
        ∑ Υ' : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N,
          Real.exp (-γw * setTorusSupDist (sliceBasisSites L N Υ) (sliceBasisSites L N Υ')) ≤
            cγ) ∧
      ∀ y : Fin 3 → ZMod (L * N), ∑ y', Real.exp (-(ϑ * torusDist y y')) ≤ cγ := by
  refine ⟨max 1 (max (3 * Abelian.torusExpSum 3 (γw / 3)) (max (Real.exp (2 * γw * (3 * L)) *
    ((Fintype.card κ + 3) * Abelian.torusExpSum 3 (γw / 3))) ((2 / (1 - Real.exp (-ϑ))) ^ 3))),
    le_max_left _ _, fun N _ ↦ ⟨fun x ↦ ?_, fun Υ ↦ ?_, fun y ↦ ?_⟩⟩
  · have h := sum_exp_neg_mul_norm_valMinAbs_site_le x hγw
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    exact h.trans (le_max_of_le_right (le_max_left _ _))
  · have h := sum_exp_neg_mul_setTorusSupDist_sliceBasisSites_le Υ hγw
    simp only [Fintype.card_fin, Nat.cast_ofNat] at h
    exact h.trans (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · have h := sum_exp_neg_mul_torusDist_le y hϑ
    simp only [Fintype.card_fin] at h
    exact h.trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

end Witness

section TorusBlocks

/-! ### The block maps of the torus

The block maps of the ordered instance are the coarse-graining maps `torusBlockIndex` of the torus
(FBM1 §3.1, the blocks `Δ_z` of the lattice): `β₁` the blocks of side `ℓ₁ = L^k` of the fine torus,
`π` the blocks of side `L` of the scale-`k` torus, and `β = π ∘ β₁` the blocks of side `L^{k+1}`.
They carry the block-diameter constant `D_c = 3` and the coarse radius `R_π = 3 (L - 1)`. -/

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter

/-- The fibres of the coarse-graining map of side `L` of the torus `(ℤ/LN)^ι` have `L^d` sites. -/
theorem card_filter_torusBlockIndex_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {L N : ℕ}
    [NeZero L] [NeZero N] (z : ι → ZMod N) :
    #{x : ι → ZMod (L * N) | torusBlockIndex L N x = z} = L ^ Fintype.card ι := by
  rw [card_filter, sum_eq_sum_sum_torusBlockSite]
  simp only [torusBlockIndex_torusBlockSite, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- The fibres of `(x, c) ↦ ⌊x / L⌋` on `(ℤ/LN)^ι × C` have `L^d |C|` points. -/
theorem card_filter_torusBlockIndex_fst_eq {ι C : Type*} [Fintype ι] [DecidableEq ι] [Fintype C]
    {L N : ℕ} [NeZero L] [NeZero N] (z : ι → ZMod N) :
    #{v : (ι → ZMod (L * N)) × C | torusBlockIndex L N v.1 = z} =
      L ^ Fintype.card ι * Fintype.card C := by
  rw [card_filter_fst_eq_mul (fun x ↦ torusBlockIndex L N x = z), card_filter_torusBlockIndex_eq]

/-- **Nested torus blocks**: the blocks of side `L` of the coarse torus `(ℤ/LJ)^ι`, pulled back
along the blocks of side `ℓ` of `(ℤ/ℓLJ)^ι`, are the aligned blocks of side `Lℓ`. -/
theorem isTorusBlocks_torusBlockIndex_comp {ι : Type*} (ℓ L J : ℕ) [NeZero ℓ] [NeZero L]
    [NeZero J] : IsTorusBlocks (L * ℓ)
      (fun x : ι → ZMod (ℓ * (L * J)) ↦ torusBlockIndex L J (torusBlockIndex ℓ (L * J) x)) := by
  refine ⟨⟨J, by ring⟩, fun x x' ↦ ?_⟩
  rw [(isTorusBlocks_torusBlockIndex (ι := ι) L J).2]
  simp only [val_torusBlockIndex, Nat.div_div_eq_div_mul]
  rw [mul_comm ℓ L]

/-- **Blocking contracts distances** up to `d n`: `n d(⌊x⌋, ⌊y⌋) ≤ d(x, y) + d n`. -/
theorem mul_torusDist_torusBlockIndex_le_add_card_mul {ι : Type*} [Fintype ι] {n N : ℕ}
    [NeZero n] [NeZero N] (x y : ι → ZMod (n * N)) :
    (n : ℝ) * torusDist (torusBlockIndex n N x) (torusBlockIndex n N y) ≤
      torusDist x y + Fintype.card ι * n := by
  refine (mul_torusDist_torusBlockIndex_le x y).trans ?_
  gcongr
  exact sub_le_self _ zero_le_one

/-- **The `M`-cubes of a polymer** (QED3.tex:7460–7462 at 31a47c5: `𝒫_k` is the set of unions of
cubes of `π_k`, and `|X|_M` is the number of cubes of `X`): on the torus `(ℤ/n)^ι` tiled by the
cubes of side `s` (`n = s N`), the cubes whose sites lie in the union `X = ⋃_{c ∈ Z} □_c` of a set
`Z` of cubes are exactly the cubes of `Z`, so `|X|_M = #Z`. The polymer propagators
`perturbedPolymerKernel` and the local Dirac primitives `M(Z)` are indexed by such a `Z` (the
cubes of `cubeNeighbours` met by the walk, side `s_c = M ℓ₁`), so the factor `r^{-#Z}` of the
polymer clause of `WeakenedHolderGaugeBounds` is `r^{-|X|_M}`. -/
theorem ncard_setOf_cubeSites_subset {ι : Type*} {n s N : ℕ} [NeZero n]
    (hn : n = s * N) (Z : Finset (ι → ZMod N)) :
    {c : ι → ZMod N | cubeSites (n := n) s N {c} ⊆ cubeSites s N (Z : Set (ι → ZMod N))}.ncard =
      #Z := by
  have hset : {c : ι → ZMod N |
      cubeSites (n := n) s N {c} ⊆ cubeSites s N (Z : Set (ι → ZMod N))} = Z := by
    ext c
    refine ⟨fun h ↦ ?_, fun h ↦ cubeSites_mono s N (Set.singleton_subset_iff.2 h)⟩
    obtain ⟨x, hx⟩ := LargeField.cubeIndex_surjective (ι := ι) hn c
    have hxc : x ∈ cubeSites (n := n) s N {c} := hx
    have hxZ : cubeIndex s N x ∈ (Z : Set (ι → ZMod N)) := h hxc
    rwa [hx] at hxZ
  rw [hset, Set.ncard_coe_finset]

end TorusBlocks

end AbelianGauge
