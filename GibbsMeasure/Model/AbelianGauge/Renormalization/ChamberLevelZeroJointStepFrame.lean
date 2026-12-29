/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroExactStepFrame

/-!
# The exact step at level zero in one frame

QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0`: eq:rgnl-exact-step (l.12702–12706) with the
data l.12730–12741, at the carrier's determinant family `chamberDeterminantTerm ρ L M K' 0 μ q α_χ`,
in ONE frame in which the determinant quotient (l.12819–12825) and the covariance
`Γ_0(1) = F⁻¹` (eq:level-zero-covariance l.7730–7732) are both discharged at the step's pairs
`R̃_0^- × 𝔛_0` (prop:rgnl-finite-locality l.11580–11582); the background lies in `G̃_0` by
`R̃ + 𝔛 ⊂ G̃` (l.8424–8431, l.8736–8745). Only the bound of `F` (eq:rgnl-F-bound
l.11822–11824 at `k = 0`) stays a premise.

* `AbelianGauge.isLocallyGaugeBounded_fst_add_snd_of_mem_splitGaugeDomain_prod`:
  `R̃_k^- + 𝔛_k ⊂ G̃_k` under the charge condition `e^{1/4} + e^ε ≤ 1`.
* `AbelianGauge.exists_chargeCeiling_levelZeroCovariance_conditions`: one charge ceiling for the
  charge conditions of the level-zero covariance at the reference distances.
* `exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_mem_domain` (in
  `AbelianGauge`): the exact step at level zero in one frame, a REDUCTION on the bound of `F`.

## References

* QED3.tex 31a47c5: l.7730–7732, l.8424–8431, l.8736–8745, l.11240, l.11580–11582,
  l.11822–11824, l.12699–12706, l.12730–12741, l.12819–12825.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroJointFrame

/-- **`R̃_k^- + 𝔛_k ⊂ G̃_k` at the thresholds of the step** (QED3.tex 31a47c5 l.8424–8431: "If
`e_k^{1/4} + e_k^ε < 1`, both `𝔛_k` and `R̃_k + 𝔛_k` lie in `G̃_k`"; eq:rg-total-domain-inclusion
l.8736–8745): for a charge `q > 0` with `q^{1/4} + q^ε ≤ 1` and an enlargement `R ≥ 5 M`, every
pair `ζ ∈ R̃_k^- × 𝔛_k` (the split domain at `(1 - q^ε) θ_i` and `θ_i = q^{-3/4+iε}`, the external
domain at `q^{-1+2ε}` and `q^{-1+3ε}`) has `ζ.1 + ζ.2 ∈ G̃_k` (enlargement `5 M`, bound
`q^{-1+ε}`). GENERALISATION, said: the closed condition `q^{1/4} + q^ε ≤ 1` only; neither the two
other conditions of eq:rg-domain-charge-conditions (l.8738–8740) nor `ε ≤ 1/200` is used. -/
theorem isLocallyGaugeBounded_fst_add_snd_of_mem_splitGaugeDomain_prod {ι : Type*} [Fintype ι]
    [LinearOrder ι] {n N M : ℕ} {R θ q ε : ℝ} (hq : 0 < q) (hR : ((5 * M : ℕ) : ℝ) ≤ R)
    (hqε : q ^ (1 / 4 : ℝ) + q ^ ε ≤ 1)
    {ζ : (LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ)}
    (hζ : ζ ∈ splitGaugeDomain n N M R θ ((1 - q ^ ε) * connectionThreshold q ε 1)
      ((1 - q ^ ε) * connectionThreshold q ε 2) ((1 - q ^ ε) * connectionThreshold q ε 3)
      (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3) ×ˢ
      differenceDomain n (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε))) :
    IsLocallyGaugeBounded n N M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε)) (ζ.1 + ζ.2) := by
  have hqe := Real.rpow_pos_of_pos hq ε
  have hle : ∀ i : ℕ, (1 - q ^ ε) * connectionThreshold q ε i ≤ connectionThreshold q ε i :=
    fun i ↦ mul_le_of_le_one_left (connectionThreshold_pos hq i).le (by linarith only [hqe])
  refine isLocallyGaugeBounded_add_of_mem_gaugeDomain
    (splitGaugeDomain_mono (hle 1) (hle 2) (hle 3) le_rfl le_rfl le_rfl hζ.1) hζ.2 hR
    (Real.rpow_pos_of_pos hq _).le ?_
  have h1 : connectionThreshold q ε 1 = q ^ (-1 + ε) * q ^ (1 / 4 : ℝ) := by
    rw [connectionThreshold_one, ← Real.rpow_add hq]
    congr 1
    ring
  have h2 : q ^ (-1 + 2 * ε) = q ^ (-1 + ε) * q ^ ε := by
    rw [← Real.rpow_add hq]
    congr 1
    ring
  rw [h1, h2, ← mul_add]
  exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hq _).le hqε

open Filter Topology in
/-- **One charge ceiling for the charge conditions of the level-zero covariance** (QED3.tex
31a47c5 l.8736–8740 and eq:rgnl-fixed-smallness l.11248–11263; the conditions of
`exists_levelZeroCovariance_one_eq_inv_and_isUnit_det_levelZero_stepData` at the reference
distances `θ₀ = e^{-3/4+ε}`, `θ₁ = e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4`): for `0 < ε ≤ 1/200`,
every `L ≥ 0` and all constants `C_V, G₀ ≥ 0` there is a ceiling `ē > 0` such that every charge
`0 < q ≤ ē` has `r_1 > 1`, `q^{1/4} + q^ε ≤ 1`, `2q(3Lθ₁) ≤ 1` and
`C_V q(3L(θ₀ + 2θ₁)) G₀ ≤ 1/2`. The ceiling depends on `(L, ε, C_V, G₀)` only. -/
theorem exists_chargeCeiling_levelZeroCovariance_conditions {L ε CV G₀ : ℝ} (hL : 0 ≤ L)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hCV : 0 ≤ CV) (hG₀ : 0 ≤ G₀) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ q : ℝ, 0 < q → q ≤ ē →
      1 < contourRadius₁ q ε ∧ q ^ (1 / 4 : ℝ) + q ^ ε ≤ 1 ∧
      2 * q * (3 * L * (q ^ (-3 / 4 + ε) + q ^ (-1 + 2 * ε) + q ^ (-3 / 4 + 4 * ε) / 4)) ≤ 1 ∧
      CV * (q * (3 * L * (q ^ (-3 / 4 + ε) + 2 * (q ^ (-3 / 4 + ε) + q ^ (-1 + 2 * ε) +
        q ^ (-3 / 4 + 4 * ε) / 4)))) * G₀ ≤ 1 / 2 := by
  refine exists_pos_forall_le_of_eventually_nhdsGT ?_
  have h6 : 0 < 1 / 4 - 6 * ε := by linarith
  filter_upwards [(eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin, eventually_mul_rpow_le 88 one_pos h6,
    eventually_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 4),
    eventually_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 1 / 2) hε,
    eventually_mul_rpow_le (18 * L) one_pos hε,
    eventually_mul_rpow_le (21 * L * CV * G₀) (by norm_num : (0 : ℝ) < 1 / 2) hε]
    with e he1 he0 hc1 hc2 hc3 hc4 hc5
  have he0' : (0 : ℝ) < e := he0
  obtain ⟨-, -, hθ₀, hθ₁, -, -⟩ := abs_mul_referenceDistance_le (q := e)
    (θ₀ := e ^ (-3 / 4 + ε)) (θ₁ := e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)
    he0' he1.le hε.le one_pos (abs_of_pos he0') (mul_one _) (mul_one _)
  rw [abs_of_pos he0', mul_one] at hθ₀ hθ₁
  rw [one_mul] at hc2 hc3
  have hr : 1 < contourRadius₁ e ε :=
    one_lt_contourRadius₁_of_small (M := 1) he0' he1.le hε.le hε' le_rfl
      (by rw [one_pow, mul_one]; exact hc1)
  refine ⟨hr, by linarith only [hc2, hc3], ?_, ?_⟩
  · have h6L : 0 ≤ 6 * L := by linarith only [hL]
    calc 2 * e * (3 * L * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4))
        = 6 * L * (e * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4)) := by
          ring
      _ ≤ 6 * L * (3 * e ^ ε) := mul_le_mul_of_nonneg_left hθ₁ h6L
      _ = 18 * L * e ^ ε := by ring
      _ ≤ 1 := hc4
  · have hK : 0 ≤ 3 * L * CV * G₀ :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL) hCV) hG₀
    calc CV * (e * (3 * L * (e ^ (-3 / 4 + ε) + 2 * (e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) +
            e ^ (-3 / 4 + 4 * ε) / 4)))) * G₀
        = (3 * L * CV * G₀) * (e * e ^ (-3 / 4 + ε) + 2 * (e * (e ^ (-3 / 4 + ε) +
            e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4))) := by ring
      _ ≤ (3 * L * CV * G₀) * (e ^ ε + 2 * (3 * e ^ ε)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hθ₀, hθ₁]) hK
      _ = 21 * L * CV * G₀ * e ^ ε := by ring
      _ ≤ 1 / 2 := hc5

/-- Label RV138-f. REDUCTION ON hFb IN A FRAME THAT IS NOT THE PRINT'S ORDER OF CONSTANTS. The frame
binds one charge ceiling ē₀ and one cube floor M₀ after (ρ, L, ε), before the charge q and the cube
side M. QED3.tex 31a47c5 chooses M, a large power of L (l.20912–20921), before the charge ceiling
(l.20847–20849, l.21145–21148), and its charge conditions contain M (3Me^ε ≤ 1, 96M³e^{1/4} ≤ 1,
88M³e^{1/4−6ε} ≤ 1, l.11252–11258; 'All are imposed by the fixed choice of the charge ceiling',
l.11268). The premise hFb is supplied on the carrier only below a ceiling that depends on M:
exists_pow_chargeCeiling_levelZeroFiniteActivity_bound gives it for a basis bE, 0 ≤ θ < 1 and p
fixed first, every sufficiently large power M of L and 0 < q ≤ ē(M), at κ = 9κ₀ + 7, e_F = q, ε_F =
ε, the printed weight h_0/4, the printed radius p₀ = (−log q)^p, ‖m‖ ≤ 8q^{3/4−8ε}, μ ≥ 0, α ≥ 0.
With no premise on F this statement is therefore known at those data and at q ≤ min(ē₀, ē(M)) only
[PhotonDomainStep:169 and JointStepFrame:161: that is
exists_pow_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero]. For ē(M) < q ≤ ē₀, for M
not a power of L, for θ ≥ 1, another weight, radius or mass slot, no statement supplies hFb and it
is not shown that hFb holds: the uniformity of ē₀ in M is a property of the reduction, not of the
exact step.
**The exact step at level zero in ONE frame, a REDUCTION on the bound of `F` only** (QED3.tex
31a47c5 thm:rgnl-current-step at `k = 0`: eq:rgnl-exact-step l.12702–12706 with the data
l.12730–12738, eq:rgnl-external-scalar-map l.12659–12663, the determinant quotient
l.12819–12825 and `Γ_0 = F_0⁻¹`, eq:level-zero-covariance l.7730–7732). PREMISE, named first
(anonymous binders, named as in the exact step at level zero): `hFb` (eq:rgnl-F-bound
l.11822–11824 at `k = 0`) with its constants `κ ≥ 7κ₀ + 7`, `0 ≤ e_F`,
`c_S e_F^{1/4-5ε_F} ≤ 1`. WEAKER THAN THE PRINT, said first: the domain hypothesis is the pair of
the step `ζ₀ ∈ R̃_0^- × 𝔛_0` (prop:rgnl-finite-locality l.11580–11582), not the theorem's
`A' ∈ Dom_1`, `𝒞' ∈ 𝔛_1` (l.12699–12701); one charge ceiling `ē₀` and one cube threshold `M₀`
fixed by `(ρ, L, ε)` before the data of the step (that the print's ceiling and cube side meet
them is not shown); `L ∣ M`, which follows from the print's standing `M = L^m` (l.6072, l.7210,
l.10243); `M/L` odd, `4L < M`, `M ≥ M₀`, `K' ≥ 13`; a unit-mesh mass `μ ∈ (0, 1]`; a real
character `α_χ`; the matrix `Γ` hermitian, an involution, anticommuting with the chamber gammas;
the output density is the carrier's `chamberInputDensity`; `ε^{v,+}` is the exact value
`L³(ε^v + δε_0^0)`. The hypotheses `L ≥ 5` and `0 < ε ≤ 1/200` are the print's (l.8736,
l.11240). DISCHARGED: the determinant quotient `hD` at
`E^d_0 = chamberDeterminantTerm ρ L M K' 0 μ q α_χ`
(`exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift_connectionScale`) at
the background `B = ζ₀.1 + ζ₀.2 ∈ G̃_0`
(`isLocallyGaugeBounded_fst_add_snd_of_mem_splitGaugeDomain_prod`, l.8424–8431); the covariance
`Γ_0(1) = F⁻¹` at `β = ⌊·/L⌋`, `ℓ = L`, `τ = τ₁`
(`exists_levelZeroCovariance_one_eq_inv_and_isUnit_det_levelZero_stepData`), whose constants
`G₀, C_V, C_C` are absorbed into `ē₀` (`exists_chargeCeiling_levelZeroCovariance_conditions`) and
into `M₀`; the invertibility of `F` follows from `hD`. The clause l.12739–12741
(`0 ≤ ε^{v,+} - L³ε^v ≤ L³q⁷`, with `m⁺ = L m` and `ε^{v,+} = L³(ε^v + δε_0^0)` of
l.12732–12738) is `levelZeroStepScalars`. STATEMENT: that of
`exists_chargeCeiling_stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero` at
`(β, ℓ, τ) = (⌊·/L⌋, L, τ₁)`. BINDER ORDER: `κb`, `G`, `ρ`, `L`, `ε`; `∃ ē₀`; `∃ M₀`; `q`; `M`,
`K'`; `μ`; `α_χ`; `Γ`; `θ`; the data. -/
theorem exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_mem_domain
    {κb : Type*} [Fintype κb] {G : Type*}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      13 ≤ K' → ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, Γ.IsHermitian → Γ * Γ = 1 →
      (∀ i, Γ * chamberGamma i * Γ = -chamberGamma i) → ∀ θ : ℝ,
      ∀
    (α : ℝ) (εv m : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2))]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ)
    [Fact (0 < p₀)]
    (A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (h₁ : L * (M * K') = L ^ 0 * (L * (M * K')))
    (_ : towerSize L (M * K') 1 = L ^ 0 * (L * (M * K')))
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K'))
    (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K'))
    (_ : L * L ^ 0 * (M * K') = L ^ 0 * (L * (M * K')))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
    (_ : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) (M * K') h A' +
      (connectionScale L (L ^ 0) (M * K') (C', 0)).1 + chamberSeamField (L ^ 0 * (L * (M * K'))) αχ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (_ : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (ζ₀ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))
    (_ : ζ₀ = ((connectionScale L (L ^ 0) (M * K')
        (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).1 +
      fun l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) ↦
        ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
      (connectionScale L (L ^ 0) (M * K') (chamberPhotonField L (0 + 1) (M * K') hT' A', C')).2))
    (_ : ζ₀ ∈ splitGaugeDomain (L ^ 0) (L * (M * K')) M ((L : ℝ) * M) θ
        ((1 - q ^ ε) * connectionThreshold q ε 1) ((1 - q ^ ε) * connectionThreshold q ε 2)
        ((1 - q ^ ε) * connectionThreshold q ε 3) (connectionThreshold q ε 1)
        (connectionThreshold q ε 2) (connectionThreshold q ε 3) ×ˢ
        differenceDomain (L ^ 0) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)))
    {κ eF εF : ℝ}
    (_ : ∀ Y ∈ 𝒳,
      ∀ z : (∀ _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'),
        Set.Icc (-p₀) p₀),
      weightedCoeffNorm (((Pi.basisFun ℂ ((ChamberSite (L ^ 0 * (L * (M * K'))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ (ActivityLeg (L ^ 0 * (L * (M * K')))
            (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))).reindex toLex)
        (fun g ↦ Sum.elim (fun _ ↦ Real.sqrt 48) wl (ofLex g))
        (levelZeroFiniteActivity chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
            torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ Γ (1 / (L : ℝ))
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α L m
          (weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 bE fun c ↦ (z c : ℝ)) 𝒳 ζ₀ Y) ≤
        36 * sizeConst ^ 2 * count₀ ^ 2 * eF ^ (1 / 4 - 5 * εF) *
          Real.exp (-(κ - 2 * decay₀ - 2) * size (L * K') Y))
    (_ : 7 * decay₀ + 7 ≤ κ) (_ : 0 ≤ eF)
    (_ : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * eF ^ (1 / 4 - 5 * εF) ≤ 1)
    (lblk : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Fin 3 → ZMod (L * K'))
    (_ : ∀ Υ, ∃ x ∈ sliceBasisSites L (M * K') Υ, cubeIndex M (L * K') x = lblk Υ)
    (φ : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (_ : φ =
      ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))ᵀ
        (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * (M * K')))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
              v.1))
          fun v ↦ (chamberBlockPhase L 0 (M * K') q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ)))ᵀ))
    (u : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (_ : WeightedEven.val _ 1 u = ExteriorAlgebra.map φ (gaussianForm (((48 : ℂ)⁻¹ * m) •
      (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) (ChamberSite (L ^ 0 * (L
          * (M * K'))) × (Fin 2 ⊕ Fin 2)) ℂ))))
    (Ψ : Finset (Fin 3 → ZMod (L * K')) →
      WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod (M * K')) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    (_ : ∀ X ∈ connectedPolymers (L * K'), WeightedEven.val _ 1 (Ψ X) =
      ExteriorAlgebra.map (φ ∘ₗ pairMap
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (ζ₀.1 + ζ₀.2) y.1.1.1 y.1.2.1)))
        (evalMatrix (1 : Matrix (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := (Fin 2 ⊕ Fin 2))
            (fun y : HolderPair (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q (-(ζ₀.1 + ζ₀.2)) y.1.1.1 y.1.2.1))))
      (levelZeroFluctuationLogarithm chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ 0 * (L * (M * K')))) (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
          torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ Γ (1 / (L : ℝ))
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α m 𝒳 bE
        p₀ wl 𝒳 𝒳 X ζ₀))
    (f : (G → ℂ) →ₗ[ℂ] (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (cube : ChamberSite (L * L ^ 0 * (M * K')) → (Fin 3 → ZMod K')),
      stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀
          (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦ torusBlockIndex L (M * K') (siteCast h₀
            x.1))
          (fun x : ChamberSite (L ^ 0 * (L * (M * K'))) ↦
            chamberStepBlockPhase L 0 (M * K') q αχ A' C' (siteCast h₀ x.1)) (1 / L) L
          (chamberStepOutgoingPhase L 0 (M * K') q A')
          (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ ↦
            chamberLevelZeroDensity ρ μ (L ^ 0 * (L * (M * K'))) q αχ εv m
            (connectedPolymers (L * K')) 𝔓
            (linkTransport h₁ (chamberBlockField L (M * K') 0 bE A' z))
            (connectionScale L (L ^ 0) (M * K') (C', 0)).1) =
      chamberInputDensity ρ ((L : ℝ) * μ) L (0 + 1) (M * K') (L * L ^ 0 * M) hT' cube
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) α ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)
        ((L : ℂ) ^ 3 * (εv + (sliceBoxEnergy (Fin 3) L κb (M * K') p₀ : ℂ))) ((L : ℂ) * m)
        (connectedPolymers K')
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (C'' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ↦
          ∑ X ∈ connectedPolymers (L * K') with X.image (torusCoarse L K') = Y,
            (𝔓 X (connectionScale L (L ^ 0) (M * K') (C'', 0)).1 +
              externalDeterminant (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X
                (connectionScale L (L ^ 0) (M * K') (C'', 0)).1))
        (fun (Y : Finset (Fin 3 → ZMod K'))
            (ζ' : (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ)) ↦
          reblockFamily 𝒳 (fun X : Finset (Fin 3 → ZMod (L * K')) ↦ X.image (torusCoarse L K')) f
              (connectionScale L (L ^ 0) (M * K'))
              (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
                (determinantShift (chamberDeterminantTerm ρ L M K' 0 μ q αχ) X ζ)) Y ζ' +
            levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
                torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ Γ
              (1 / (L : ℝ)) (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1
                ZMod.torusLift) q α αχ m 𝒳 bE p₀ wl 𝒳 𝒳 𝒳 Y ζ')
        (levelZeroStepActivity_mem_even chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (ZMod.torusCast (L ^ 0 * (L * (M * K')))) (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
            torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L μ Γ (1 / (L : ℝ))
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ m
          𝒳 bE p₀ wl 𝒳 𝒳 𝒳 f (chamberDeterminantTerm ρ L M K' 0 μ q αχ))
        A' C' := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, HU⟩ :=
    exists_levelZeroCovariance_one_eq_inv_and_isUnit_det_levelZero_stepData ρ hρ L hLo
  obtain ⟨ē₀, hē₀, M₀, H4⟩ :=
    exists_chargeCeiling_levelZero_det_div_det_eq_exp_sum_determinantShift_connectionScale hρ hρ1
      L hLo (by omega) hε
  obtain ⟨ē₁, hē₁, HC⟩ := exists_chargeCeiling_levelZeroCovariance_conditions
    (by positivity : (0 : ℝ) ≤ L) hε hε' hCV hG₀
  refine ⟨min ē₀ ē₁, lt_min hē₀ hē₁, max M₀ (2 ^ 5 * CC * G₀), ?_⟩
  intro q hq hqē M K' _ _ hLM hodd h4 hM₀ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti θ α εv m 𝔓 _ _ _ _
    bE p₀ _ A' C' h₀ h₁ h₂ h hT' e B hB 𝒳 h𝒳 wl _ _ ζ₀ hζ₀ hzdom κ eF εF hFb hκ he hcS lblk
    hlblk φ hφ u hu Ψ hΨ f cube
  have hC := HC q hq (hqē.trans (min_le_right _ _))
  have hL5' : (5 : ℝ) ≤ L := by exact_mod_cast hL5
  have hM4 : (4 : ℝ) * L < M := by exact_mod_cast h4
  have h5M : (5 : ℝ) * M ≤ L * M := mul_le_mul_of_nonneg_right hL5' (Nat.cast_nonneg M)
  have hsum : ζ₀.1 + ζ₀.2 = B :=
    levelZeroStepPair_fst_add_snd_eq L αχ A' C' h hT' B hB _ rfl ζ₀ hζ₀
  have hdom : IsLocallyGaugeBounded (L ^ 0) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε))
      B := by
    rw [← hsum]
    exact isLocallyGaugeBounded_fst_add_snd_of_mem_splitGaugeDomain_prod hq
      (by exact_mod_cast h5M) hC.2.1 hzdom
  have h3ML : 3 * M + L ≤ L * M := by
    have h' : (3 : ℝ) * M + L ≤ L * M := by linarith only [h5M, hM4, hL5']
    exact_mod_cast h'
  have hRM : 3 * (M : ℝ) / 2 + 3 * L + 2 ≤ L * M := by linarith only [h5M, hM4, hL5']
  have hM2 : (2 : ℝ) ^ 5 * CC * G₀ ≤ M := (le_max_right _ _).trans hM₀
  have hM₀' : M₀ ≤ M := (le_max_left _ _).trans hM₀
  have hΓ₀ := (HU Γ hΓ hΓΓ hanti M K' h₀ μ hμ.le hLM hodd h4 h3ML hRM hM2 q ε θ
    (q ^ (-3 / 4 + ε)) (q ^ (-3 / 4 + ε) + q ^ (-1 + 2 * ε) + q ^ (-3 / 4 + 4 * ε) / 4) hq hC.1
    le_rfl le_rfl hC.2.2.1 hC.2.2.2 ζ₀ hzdom B hsum).1
  have hD := H4 q hq (hqē.trans (min_le_left _ _)) M K' hLM hodd h4 hM₀' hK' μ hμ.le hμ1 αχ hχ
    hT' h h₀ A' C' B hB hdom
  exact stepTransform_chamberLevelZeroDensity_eq_chamberInputDensity_levelZero_of_det_quotient
    (by omega) hLo hLM hρ hμ q α αχ εv m 𝔓 bE p₀ A' C' h₀ h₁ h₂ h hT' e B hB
    (chamberDeterminantTerm ρ L M K' 0 μ q αχ) _ rfl hD
    (fun x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))) ↦
      torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L Γ
    (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) h𝒳 wl ζ₀ hζ₀
    _ rfl hΓ₀ hFb hκ he hcS (by rw [pow_zero, one_mul]; omega)
    (isTorusBlocks_torusCoarse_torusCoarse_pow_zero L (M * K')) lblk hlblk φ hφ u hu Ψ hΨ f cube

end LevelZeroJointFrame

end AbelianGauge
