/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroJointStepFrame
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderStep

/-!
# The exact step at level zero on the printed domain, and a witness at a non-zero field

QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0` (l.12695–12741) with its printed domain
hypothesis `A' ∈ Dom_1`, `𝒞' ∈ 𝔛_1` (l.12699–12701; `Dom_k` is l.6221–6224, the carrier's
`chamberPhotonDomain`): the pair of the step lies in `R̃_0^- × 𝔛_0` by the scaled-domain
inclusion (eq:rg-scaled-domain-inclusion l.9540–9544) and the seam translation, so the exact step
at level zero in one frame holds on `Dom_1 × 𝔛_1`; and a witness that applies it at a non-zero
block field.

* `AbelianGauge.connectionScale_add_seam_mem_splitGaugeDomain_prod_of_mem_chamberPhotonDomain`:
  `A' ∈ Dom_{k+1}` and `𝒞' ∈ 𝔛_{k+1}` put the pair of the step in `R̃_k^- × 𝔛_k`.
* `AbelianGauge.exists_ne_zero_mem_chamberPhotonDomain`: a non-zero constant block field in
  `Dom_k`, with a non-zero photon field.
* `exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_photonDomain` (in
  `AbelianGauge`): the exact step at level zero in one frame on `Dom_1 × 𝔛_1`, a REDUCTION on the
  bound of `F`.
* `exists_chargeCeiling_exists_ne_zero_stepTransform_eq_chamberInputDensity_levelZero` (in
  `AbelianGauge`): the witness, a non-zero block field of `Dom_1` with `𝒞' = 0` at every charge
  below the ceiling, every admissible cube side and every `θ ≥ 0`, at which the exact step holds
  given the bound of `F`.

## References

* QED3.tex 31a47c5: l.4357, l.6221–6224, l.9540–9546, l.11822–11824, l.12695–12741.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra
open LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace CubicalCell

section LevelZeroPhotonDomain

/-- **The pair of the step lies in `R̃_k^- × 𝔛_k` on the printed domain** (QED3.tex 31a47c5
l.12699–12701: `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}`; `Dom_{k+1}` of l.6221–6224 is
`chamberPhotonDomain`, `H_{k+1}^ph A' ∈ ¼ R̃_{k+1}`; eq:rg-scaled-domain-inclusion l.9540–9546):
for `L ≥ 3`, `K' ≥ 13`, `q > 0`, `ε ≤ 1`, `θ ≥ 0` and `q^ε ≤ 1 - L^{-7/8+ε/2}` (the side
condition of `connectionScale_mem_splitGaugeDomain`), if `A'` lies in `Dom_{k+1}` at the charge
`e_{k+1} = L^{1/2} q` and `𝒞'` in `𝔛_{k+1}` at that charge, then the pair
`((ζ_L).1 + A_χ, (ζ_L).2)` of `ζ = (H_{k+1}^ph A', 𝒞')` lies in `R̃_k^- × 𝔛_k` at the charge `q`,
for every character `α_χ` (`connectionScale_add_seam_mem_splitGaugeDomain_prod` after
`¼ R̃_{k+1} ⊂ R̃_{k+1}`). -/
theorem connectionScale_add_seam_mem_splitGaugeDomain_prod_of_mem_chamberPhotonDomain
    {L M K' k : ℕ} [NeZero L] [NeZero M] [NeZero K'] (hL3 : 3 ≤ L) (hK' : 13 ≤ K') {q ε θ : ℝ}
    (hq : 0 < q) (hε1 : ε ≤ 1) (hθ : 0 ≤ θ) (hc : q ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2))
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (hT' : L * L ^ k * (M * K') = L ^ (k + 1) * (M * K'))
    {A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ}
    (hA' : A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) hT' M
      ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ)
    {C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ}
    (hC' : C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
      (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε))) :
    ((connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K') hT' A', C')).1 +
        (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) ↦
          ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)),
      (connectionScale L (L ^ k) (M * K')
        (chamberPhotonField L (k + 1) (M * K') hT' A', C')).2) ∈
      splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
        ((1 - q ^ ε) * connectionThreshold q ε 1) ((1 - q ^ ε) * connectionThreshold q ε 2)
        ((1 - q ^ ε) * connectionThreshold q ε 3) (connectionThreshold q ε 1)
        (connectionThreshold q ε 2) (connectionThreshold q ε 3) ×ˢ
        differenceDomain (L ^ k) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) := by
  have hLq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  have hle : ∀ i : ℕ, connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε i / 4 ≤
      connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε i := fun i ↦ by
    have := connectionThreshold_pos (ε := ε) hLq i
    linarith
  exact connectionScale_add_seam_mem_splitGaugeDomain_prod (M := M) hL3 hK' hq hε1 hθ hc αχ
    (ζ := (chamberPhotonField L (k + 1) (M * K') hT' A', C'))
    ⟨splitGaugeDomain_mono (hle 1) (hle 2) (hle 3) (hle 1) (hle 2) (hle 3) hA', hC'⟩

/-- **A non-zero block field of `Dom_k`** (QED3.tex 31a47c5 l.6221–6224; `H_k^ph` preserves
constants, l.4357): for every positive charge `e`, every exponent `ε` and every Hölder exponent
`α ≥ 0` there is a constant block field `A ≠ 0` in `Dom_k` whose photon field
`H_k^ph A = L^{-k} A` is non-zero: the domain `R̃_k` at the thresholds `t_{i,k}/4` is open and
contains `0` (`isOpen_splitGaugeDomain`, `zero_mem_connectionDomain`), and a small constant lies
in a ball around `0`. -/
theorem exists_ne_zero_mem_chamberPhotonDomain (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] (n : ℕ)
    [NeZero n] (hn : n * N = L ^ k * N) (M : ℕ) {e : ℝ} (he : 0 < e) (ε : ℝ) {α : ℝ}
    (hα : 0 ≤ α) :
    ∃ A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ, A ≠ 0 ∧
      chamberPhotonField L k N hn A ≠ 0 ∧ A ∈ chamberPhotonDomain L k N n hn M e ε α := by
  have hpos : ∀ i : ℕ, 0 < connectionThreshold e ε i / 4 := fun i ↦
    div_pos (connectionThreshold_pos he i) (by norm_num)
  have h0 : (0 : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ∈
      Extraction.gaugeDomain (ι := Fin 3) n N M ((L : ℝ) * M) α (connectionThreshold e ε 1 / 4)
        (connectionThreshold e ε 2 / 4) (connectionThreshold e ε 3 / 4) :=
    (Extraction.zero_mem_connectionDomain (ι := Fin 3) (M := M) (R := (L : ℝ) * M) (θ := α) n N
      (hpos 1) (hpos 2) (hpos 3) one_pos one_pos).1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
    (Extraction.isOpen_splitGaugeDomain (ι := Fin 3) (n := n) (N := N) (M := M)
      (R := (L : ℝ) * M) (t₁ := connectionThreshold e ε 1 / 4)
      (t₂ := connectionThreshold e ε 2 / 4) (t₃ := connectionThreshold e ε 3 / 4)
      (u₁ := connectionThreshold e ε 1 / 4) (u₂ := connectionThreshold e ε 2 / 4)
      (u₃ := connectionThreshold e ε 3 / 4) hα) 0 h0
  have hLk : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
  have hz : chamberPhotonField L k N hn 0 = 0 := by
    have h2 := chamberPhotonField_smul L N k hn 0 0
    rwa [zero_smul, Complex.ofReal_zero, zero_smul] at h2
  have hPh : chamberPhotonField L k N hn (fun _ ↦ r / 2) =
      fun _ ↦ ((((L : ℝ) ^ k)⁻¹ * (r / 2) : ℝ) : ℂ) := by
    have h1 := chamberPhotonField_add_dirConst L k N hn 0 (fun _ ↦ r / 2)
    rw [zero_add (M := LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ), hz,
      zero_add (M := LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)] at h1
    exact h1
  have hc : 0 < ((L : ℝ) ^ k)⁻¹ * (r / 2) :=
    mul_pos (inv_pos.2 (lt_of_lt_of_le one_pos hLk)) (half_pos hr)
  have hcr : ((L : ℝ) ^ k)⁻¹ * (r / 2) < r :=
    calc ((L : ℝ) ^ k)⁻¹ * (r / 2) ≤ 1 * (r / 2) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hLk) (half_pos hr).le
      _ < r := by linarith
  have hm : chamberPhotonField L k N hn (fun _ ↦ r / 2) ∈
      Extraction.gaugeDomain (ι := Fin 3) n N M ((L : ℝ) * M) α (connectionThreshold e ε 1 / 4)
        (connectionThreshold e ε 2 / 4) (connectionThreshold e ε 3 / 4) := by
    rw [hPh]
    refine hball (Metric.mem_ball.2 ?_)
    rw [dist_zero_right]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hc.le).2 fun _ ↦ ?_) hcr
    rw [Complex.norm_real, Real.norm_of_nonneg hc.le]
  refine ⟨fun _ ↦ r / 2, fun hA ↦ ?_, ?_, hm⟩
  · have h1 := congrFun hA ⟨0, 0⟩
    simp only [Pi.zero_apply] at h1
    linarith
  · rw [hPh]
    intro hz'
    have h1 := congrFun hz' ⟨0, 0⟩
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at h1
    linarith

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
**The exact step at level zero on the printed domain `Dom_1 × 𝔛_1`, a REDUCTION on the bound
of `F` only** (QED3.tex 31a47c5 thm:rgnl-current-step at `k = 0`: eq:rgnl-exact-step
l.12702–12706 for `A' ∈ Dom_1` and `𝒞' ∈ 𝔛_1`, l.12699–12701, with the data l.12730–12741).
PREMISE, named first (anonymous binders, named as in the exact step at level zero): `hFb`
(eq:rgnl-F-bound l.11822–11824 at `k = 0`) with its constants `κ ≥ 7κ₀ + 7`, `0 ≤ e_F`,
`c_S e_F^{1/4-5ε_F} ≤ 1`. WEAKER THAN THE PRINT, said first: the frame of
`exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_mem_domain` (one charge
ceiling `ē₀` and one cube threshold `M₀` fixed by `(ρ, L, ε)` before the data; `L ∣ M`, `M/L`
odd, `4L < M`, `M ≥ M₀`, `K' ≥ 13`; a unit-mesh mass `μ ∈ (0, 1]`; a real character `α_χ`; the
matrix `Γ` hermitian, an involution, anticommuting with the chamber gammas; the output density is
the carrier's `chamberInputDensity`; `ε^{v,+} = L³(ε^v + δε_0^0)` exactly) and a Hölder exponent
`θ ≥ 0` of the domains. The domain hypothesis is the print's: `A' ∈ Dom_1` at the charge
`e_1 = L^{1/2} q` (`chamberPhotonDomain`, l.6221–6224) and `𝒞' ∈ 𝔛_1` at that charge; every
real harmonic part of `A'` is allowed, as printed. DISCHARGED: the pair of the step lies in
`R̃_0^- × 𝔛_0` (`connectionScale_add_seam_mem_splitGaugeDomain_prod_of_mem_chamberPhotonDomain`;
its side condition `q^ε ≤ 1 - L^{-7/8+ε/2}` is absorbed into `ē₀`, which still depends on
`(ρ, L, ε)` only), then everything the frame discharges (the determinant quotient, `Γ_0(1) = F⁻¹`
and the invertibility of `F`). The clause l.12739–12741 is `levelZeroStepScalars`. BINDER ORDER:
that of the frame (`κb`, `G`, `ρ`, `L`, `ε`; `∃ ē₀`; `∃ M₀`; `q`; `M`, `K'`; `μ`; `α_χ`; `Γ`;
`θ`; the data), with `0 ≤ θ` after `θ` and the two domain premises in place of the pair's. -/
theorem exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_photonDomain
    {κb : Type*} [Fintype κb] {G : Type*}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      13 ≤ K' → ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, Γ.IsHermitian → Γ * Γ = 1 →
      (∀ i, Γ * chamberGamma i * Γ = -chamberGamma i) → ∀ θ : ℝ, 0 ≤ θ →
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
    (_ : A' ∈ chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M
      ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ)
    (_ : C' ∈ differenceDomain (ι := Fin 3) (L * L ^ 0)
      (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)))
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
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_mem_domain
      (κb := κb) (G := G) hρ hρ1 L hLo hL5 hε hε'
  have hL1 : (1 : ℝ) < L := Nat.one_lt_cast.2 (by omega)
  have hc0 : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1 (by linarith))
  obtain ⟨ē₂, hē₂, H₂⟩ :=
    exists_pos_forall_le_of_eventually_nhdsGT (eventually_mul_rpow_le 1 hc0 hε)
  refine ⟨min ē₀ ē₂, lt_min hē₀ hē₂, M₀, ?_⟩
  intro q hq hqē M K' _ _ hLM hodd h4 hM₀ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti θ hθ α εv m 𝔓 _ _ _
    _ bE p₀ _ A' C' h₀ h₁ h₂ h hT' e B hB 𝒳 h𝒳 wl _ _ ζ₀ hζ₀ hA' hC' κ eF εF hFb hκ he hcS lblk
    hlblk φ hφ u hu Ψ hΨ f cube
  have hc : q ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    (one_mul (q ^ ε)).symm.le.trans (H₂ q hq (hqē.trans (min_le_right _ _)))
  have hzdom :=
    connectionScale_add_seam_mem_splitGaugeDomain_prod_of_mem_chamberPhotonDomain (k := 0)
      (by omega) hK' hq (by linarith) hθ hc αχ hT' hA' hC'
  exact H q hq (hqē.trans (min_le_left _ _)) M K' hLM hodd h4 hM₀ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ
    hanti θ α εv m 𝔓 bE p₀ A' C' h₀ h₁ h₂ h hT' e B hB h𝒳 wl ζ₀ hζ₀
    (by rw [hζ₀]; exact hzdom) hFb hκ he hcS lblk hlblk φ hφ u hu Ψ hΨ f cube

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
[:371: as :169; the theorem's witness with the premise supplied is label RV138-g]. For ē(M) < q ≤
ē₀, for M not a power of L, for θ ≥ 1, another weight, radius or mass slot, no statement supplies
hFb and it is not shown that hFb holds: the uniformity of ē₀ in M is a property of the reduction,
not of the exact step.
**Witness: the exact step at level zero applies at a non-zero block field** (QED3.tex 31a47c5
thm:rgnl-current-step at `k = 0`, l.12699–12706, at `𝒞' = 0`). WHAT IT DOES NOT SHOW, said
first: the bound of `F` (`hFb`, eq:rgnl-F-bound l.11822–11824 at `k = 0`, with `κ ≥ 7κ₀ + 7`,
`0 ≤ e_F`, `c_S e_F^{1/4-5ε_F} ≤ 1`) stays the one named premise; the block field is one
constant field (no curvature, no fluctuation) and `𝒞' = 0`; the data of the step that the frame
takes with their defining equations or conditions (`B`, `𝒳`, `wl`, `ζ₀`, `lblk`, `φ`, `u`, `Ψ`)
and the free data stay universally quantified, as do `μ`, `α_χ` and `Γ` with their conditions
(which hold at `μ = 1`, `α_χ = 0` and `Γ = γ₅`, the last by `levelZeroChargeCeiling_data`). The
weaker-than-print items of
`exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_photonDomain` apply.
STATEMENT: for odd `L ≥ 5`, `0 < ε ≤ 1/200` and `0 < ρ ≤ 1` there are a charge ceiling `ē₀ > 0`
and a cube threshold `M₀` such that for every charge `0 < q ≤ ē₀`, every cube side `M` and torus
factor `K'` with `L ∣ M`, `M/L` odd, `4L < M`, `M ≥ M₀`, `K' ≥ 13` (such sides exist:
`exists_chamberDeterminantStep_data` at `T = M₀`) and every `θ ≥ 0` there is a block field
`A' ≠ 0` with `H_1^ph A' ≠ 0` and `A' ∈ Dom_1` at `e_1 = L^{1/2} q`, while `0 ∈ 𝔛_1`, at which the
exact step at level zero holds for `𝒞' = 0` and all data of the step satisfying `hFb`
(`exists_ne_zero_mem_chamberPhotonDomain`, `zero_mem_differenceDomain_chamber`, then the exact
step on `Dom_1 × 𝔛_1`). BINDER ORDER: `κb`, `G`, `ρ`, `L`, `ε`; `∃ ē₀`; `∃ M₀`; `q`; `M`, `K'`;
`hT'`, `θ`; `∃ A'`; `μ`; `α_χ`; `Γ`; the data with `𝒞'` and `𝒞' = 0`. -/
theorem exists_chargeCeiling_exists_ne_zero_stepTransform_eq_chamberInputDensity_levelZero
    {κb : Type*} [Fintype κb] {G : Type*}
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M → M₀ ≤ M →
      13 ≤ K' → ∀ (hT' : L * L ^ 0 * (M * K') = L ^ (0 + 1) * (M * K')) (θ : ℝ), 0 ≤ θ →
      ∃ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ, A' ≠ 0 ∧
        chamberPhotonField L (0 + 1) (M * K') hT' A' ≠ 0 ∧
        A' ∈ chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε θ ∧
        (0 : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ∈
          differenceDomain (ι := Fin 3) (L * L ^ 0) (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) ∧
      ∀ μ : ℝ, 0 < μ → μ ≤ 1 → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1) →
      ∀ Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, Γ.IsHermitian → Γ * Γ = 1 →
      (∀ i, Γ * chamberGamma i * Γ = -chamberGamma i) →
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
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) (_ : C' = 0)
    (h₀ : L ^ 0 * (L * (M * K')) = L * (M * K')) (h₁ : L * (M * K') = L ^ 0 * (L * (M * K')))
    (_ : towerSize L (M * K') 1 = L ^ 0 * (L * (M * K')))
    (h : L ^ 0 * (L * (M * K')) = L ^ (0 + 1) * (M * K'))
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
  obtain ⟨ē₀, hē₀, M₀, H⟩ :=
    exists_chargeCeiling_stepTransform_eq_chamberInputDensity_levelZero_of_photonDomain
      (κb := κb) (G := G) hρ hρ1 L hLo hL5 hε hε'
  refine ⟨ē₀, hē₀, M₀, ?_⟩
  intro q hq hqē M K' _ _ hLM hodd h4 hM₀ hK' hT' θ hθ
  have hLq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  obtain ⟨A', hA0, hH0, hAD⟩ :=
    exists_ne_zero_mem_chamberPhotonDomain L (0 + 1) (M * K') (L * L ^ 0) hT' M hLq ε hθ
  have hX := zero_mem_differenceDomain_chamber (n := L * L ^ 0) (N := M * K') (ε := ε) hLq
  refine ⟨A', hA0, hH0, hAD, hX, ?_⟩
  intro μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti α εv m 𝔓 _ _ _ _ bE p₀ _ C' hC0 h₀ h₁ h₂ h e B hB 𝒳 h𝒳
    wl _ _ ζ₀ hζ₀ κ eF εF hFb hκ he hcS lblk hlblk φ hφ u hu Ψ hΨ f cube
  subst hC0
  exact H q hq hqē M K' hLM hodd h4 hM₀ hK' μ hμ hμ1 αχ hχ Γ hΓ hΓΓ hanti θ hθ α εv m 𝔓 bE p₀ A'
    0 h₀ h₁ h₂ h hT' e B hB h𝒳 wl ζ₀ hζ₀ hAD hX hFb hκ he hcS lblk hlblk φ hφ u hu Ψ hΨ f cube

end LevelZeroPhotonDomain

end AbelianGauge
