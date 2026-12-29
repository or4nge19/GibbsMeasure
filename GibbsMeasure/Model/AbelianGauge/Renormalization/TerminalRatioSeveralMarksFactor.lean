/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalSeamInsertionInverse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRatioSeveralMarks
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderComplexMark

/-!
# prop:interacting-factor at several marks with the factor form discharged

QED3.tex 31a47c5 prop:interacting-factor (l.18077–18107, proof l.18110–18130) at a complex mark
`𝒞` with `‖𝒞‖_∞ ≤ M`, with the reference `D_*(c_θ + 𝒞)` of the proof (l.18110–18112) at the
antiperiodic seam, and its several-mark logarithm (l.18094–18107) on the polydisc.

* `AbelianGauge.exists_chamberTerminalDensity_eq_mul_one_add_of_twist_seam_insertion`: the factor
  form at a complex mark with the reference inverses, the curve identities and the phase bounds
  along the curve discharged (REDUCTION).
* `AbelianGauge.exists_log_chamberTerminalDensity_twist_sum_mark_of_complexMark`: the
  several-mark logarithm `𝒢(t; θ, A)` with its factor-form premise discharged (REDUCTION).

## References

* QED3.tex 31a47c5: l.14871–14882, l.17409–17427, l.17686–17696, l.17807–17824,
  l.17926–17935, l.18035–18039, l.18077–18130.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Matrix.Norms.L2Operator

namespace AbelianGauge

/-- **prop:interacting-factor at a complex mark with the twisted seam reference: a REDUCTION**
(QED3.tex 31a47c5 eq:interacting-factor-bound l.18088–18091, proof l.18110–18120, density form
l.18124–18130; the reference `D_*(c_θ + 𝒞)` of l.18110–18112 with
eq:interacting-enlarged-inverse l.17686–17696 and eq:interacting-complex-covariance
l.17807–17824). PREMISES, named first: the terminal input at the shifted seam,
`‖F_k(A_{χ'})⁻¹‖ ≤ 𝒮₀` at `χ'_ν = (θ_ν + π)/q` in the norm of weight one (l.17409–17413); the
activity and mass bounds (l.14901–14902, l.18035–18039) and the domain `(H_k^ph A, 𝒞) ∈ dom`; the
field rows at `B = H_k^ph A + 𝒞 + A_χ` (eq:interacting-global-field-rows l.17424–17427); the
bounds of `W = H_k^ph A - c_θ` (its photon charges, their blocks `P` and its phase direction
`τ_k W`, l.14871–14882). WEAKER than the print, said first: the norm of weight one and `2𝒮₀ ≤ 𝒮`
in place of the calibrated `𝒮` of l.17440; the reference smallness as `12 𝔦 ≤ 1`, `24 𝔦 ≤ μ` and
`146 𝔦 𝒮₀ ≤ 1/2` with `𝔦 = L^k |q| M`; the factor and stop conditions of
`exists_chamberTerminalDensity_eq_mul_one_add_of_complexMark` as hypotheses; `α_χ = π/q`.
DISCHARGED: the fine and coarse inverse at the reference `𝒞 + c_θ + A_χ`
(`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_insertion_le`,
`isUnit_det_and_l2_opNorm_inv_coarseOperatorC_twist_seam_insertion_le`, `g₁ ≥ b⁻¹ + 4/μ`); the
curve identities `B = W + (𝒞 + c_θ + A_χ)` (`linkPhaseC_smul_add`, `chamberSitePhase_smul_add`);
the bond and site phases along the curve (`W` is real, so the curve keeps `Im = Im 𝒞`:
`e^{1/4}` and `e^{3𝔦/2}`); the hopping rows `3(ρ + 1)`. Conclusion: `det D_k(𝒞 + c_θ + A_χ) ≠ 0`;
`det F_k(B) ≠ 0` (the Neumann enlargement along the curve,
`isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment`); and
`y_k^x(A; 𝒞) = e^{-ε^v N³ + ∑_X 𝔓(X, 𝒞)} (det D_k(𝒞 + c_θ + A_χ) / det D_k(A_χ)) (1 + r)` with
`‖r‖ ≤ ½ e^{1/4-9ε}`. -/
theorem exists_chamberTerminalDensity_eq_mul_one_add_of_twist_seam_insertion {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (μk : ℝ) (hμ : 0 < μk) (L : ℕ) [NeZero L] (hLo : Odd L)
    (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ)
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) {q : ℝ} (hq : q ≠ 0) (α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (hαχ : αχ = fun _ ↦ Real.pi / q) (εv m : ℂ)
    (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (θ : Fin 3 → ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {M : ℝ} (hM : ∀ l, ‖C l‖ ≤ M)
    (h𝔦 : 12 * ((L : ℝ) ^ k * |q| * M) ≤ 1) (h𝔦μ : 24 * ((L : ℝ) ^ k * |q| * M) ≤ μk)
    {𝒮₀ : ℝ}
    (hS₀ : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))
          (chamberSitePhase L k q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))⁻¹ : ℝ) ≤ 𝒮₀)
    (hsm₀ : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮₀ ≤ 1 / 2)
    {e ε C₀ cκ cfl : ℝ} {h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ} {κ : ℝ}
    {d : Finset Cb → ℝ}
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (hE : activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)))
    (hζ : (chamberPhotonField L k N hT A, C) ∈ dom) (hm : ‖m‖ ≤ e ^ (3 / 4 - 8 * ε))
    (hH : ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (chamberPhotonField L k N hT A + C + chamberSeamField T αχ))
      (chamberSitePhase L k q (chamberPhotonField L k N hT A + C + chamberSeamField T αχ)))
      (chamberPairQuotient L k sc q α (chamberPhotonField L k N hT A + C +
        chamberSeamField T αχ)) i j‖ ≤ C₀)
    (hHb : ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (chamberPhotonField L k N hT A + C + chamberSeamField T αχ))
      (chamberSitePhase L k q (chamberPhotonField L k N hT A + C + chamberSeamField T αχ)))
      (chamberPairQuotient L k sc q α (-(chamberPhotonField L k N hT A + C +
        chamberSeamField T αχ))) i j‖ ≤ C₀)
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮) (h2𝒮 : 2 * 𝒮₀ ≤ 𝒮) {g₁ : ℝ}
    (hg₁ : (blockPenaltyCoeff (L : ℝ) k)⁻¹ + 4 / μk ≤ g₁)
    {P : Finset (Fin 3 → ZMod N)} {εB : ℝ} (hεB0 : 0 ≤ εB)
    (hcP : ∀ x, bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
        (chamberPhotonField L k N hT A - fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦
          ((θ l'.dir / (q * T) : ℝ) : ℂ))
          (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) N (siteCast hT x.1) ∈ P ∧
        torusBlockIndex (L ^ k) N
          (siteCast hT (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1) ∈ P)
    (hcε : ∀ x, ‖bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
        (chamberPhotonField L k N hT A - fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦
          ((θ l'.dir / (q * T) : ℝ) : ℂ))
          (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB)
    (hd : ∀ x, ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
        (fun b ↦ (chamberPhotonField L k N hT A - fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦
          ((θ l'.dir / (q * T) : ℝ) : ℂ))
          (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
      3 / 2 * εB * (if torusBlockIndex (L ^ k) N (siteCast hT x) ∈ P then 1 else 0))
    (hsmall : 146 * εB * 𝒮 ≤ 1 / 2)
    (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hC₀ : 1 ≤ C₀) (hCK : 226 * 𝒮 ^ 2 ≤ C₀ ^ 2)
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (hcfl : 0 ≤ cfl) (hg : 4 * C₀ * (N : ℝ) ^ 3 * g₁ ≤ e ^ (-(1 / 4) + ε))
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε))
    (hεB : εB ≤ e ^ (1 - ε) / 2) (hh : ∀ g, e ^ (-(1 / 4) + ε) ≤ h g)
    (hne : ∀ Z ∈ Pol, Z.Nonempty) (hcκ0 : 0 ≤ cκ)
    (hcκ : ∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ)
    (hCb : (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3)
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (hwt : ∀ g, wt g = C₀⁻¹ * e ^ (-(1 / 4) + ε)) :
    (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μk
        (linkPhaseC q (C + ((fun l ↦ ((θ l.dir / (q * T) : ℝ) : ℂ)) + chamberSeamField T αχ)))
        (chamberSitePhase L k q
          (C + ((fun l ↦ ((θ l.dir / (q * T) : ℝ) : ℂ)) + chamberSeamField T αχ)))).det ≠ 0 ∧
    (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberPhotonField L k N hT A + C + chamberSeamField T αχ))
        (chamberSitePhase L k q
          (chamberPhotonField L k N hT A + C + chamberSeamField T αχ))).det ≠ 0 ∧
    ∃ r : ℂ, chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C =
        Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C) *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk
              (linkPhaseC q
                (C + ((fun l ↦ ((θ l.dir / (q * T) : ℝ) : ℂ)) + chamberSeamField T αχ)))
              (chamberSitePhase L k q
                (C + ((fun l ↦ ((θ l.dir / (q * T) : ℝ) : ℂ)) + chamberSeamField T αχ)))).det /
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))).det) * (1 + r) ∧
      ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  subst hT hαχ
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, 0⟩)
  have h𝔦0 : 0 ≤ (L : ℝ) ^ k * |q| * M := by positivity
  have h𝒮₀ : 0 ≤ 𝒮₀ := (NNReal.coe_nonneg _).trans hS₀
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hLk1 : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1.le
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := by positivity
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1 hk
  have hbm : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := sub_le_blockPenaltyCoeff hL1 hk
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k := hbm0.trans_le hbm
  have hg₁1 : 1 ≤ g₁ := by
    have h1 : 1 ≤ (blockPenaltyCoeff (L : ℝ) k)⁻¹ := (one_le_inv₀ hb).2 hb1
    have h2 : 0 ≤ 4 / μk := by positivity
    linarith
  have hqM : |q| * M ≤ (L : ℝ) ^ k * |q| * M :=
    calc |q| * M = 1 * (|q| * M) := (one_mul _).symm
      _ ≤ (L : ℝ) ^ k * (|q| * M) := mul_le_mul_of_nonneg_right hLk1 (by positivity)
      _ = (L : ℝ) ^ k * |q| * M := by ring
  have h𝔦4 : (L : ℝ) ^ k * |q| * M ≤ 1 / 4 := by linarith
  have hqM4 : |q| * M ≤ 1 / 4 := by linarith
  obtain ⟨hFr, hSr⟩ := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_twist_seam_insertion_le
    hρ hρ1 L hLo hL k hk N hμ hq θ C hM h𝔦4 h𝒮₀ hS₀ hsm₀
  obtain ⟨hDr, hKr⟩ := isUnit_det_and_l2_opNorm_inv_coarseOperatorC_twist_seam_insertion_le
    hρ hρ1 L hLo hL k hk N hμ hq θ C hM h𝔦 h𝔦μ h𝒮₀ hS₀ hsm₀
  obtain ⟨R0, hR0⟩ : ∃ R0 : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ,
      R0 = C + ((fun l ↦ ((θ l.dir / (q * ((L ^ k * N : ℕ) : ℝ)) : ℝ) : ℂ)) +
        chamberSeamField (L ^ k * N) fun _ ↦ Real.pi / q) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ,
      W = chamberPhotonField L k N rfl A -
        fun l' : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) ↦
          ((θ l'.dir / (q * ((L ^ k * N : ℕ) : ℝ)) : ℝ) : ℂ) := ⟨_, rfl⟩
  rw [← hR0] at hFr hSr hDr hKr ⊢
  rw [← hW] at hcP hcε hd
  have hWim : ∀ l, (W l).im = 0 := fun l ↦ by
    rw [hW]
    simp only [Pi.sub_apply, Complex.sub_im, chamberPhotonField, Complex.ofReal_im, sub_zero]
  have hRim : ∀ l, (R0 l).im = (C l).im := fun l ↦ by
    rw [hR0]
    simp only [Pi.add_apply, Complex.add_im, Complex.ofReal_im, chamberSeamField, add_zero]
  have him : ∀ (s : ℝ) (l : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3)),
      |q * (((s : ℂ) • W + R0) l).im| ≤ |q| * M := by
    intro s l
    have e : (((s : ℂ) • W + R0) l).im = (C l).im := by
      simp [hWim, hRim]
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hM l)) (abs_nonneg _)
  have eB : chamberPhotonField L k N rfl A + C +
      chamberSeamField (L ^ k * N) (fun _ ↦ Real.pi / q) = (1 : ℂ) • W + R0 := by
    rw [hW, hR0]
    funext l
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
    ring
  have hθh : Real.exp (1 / 4) * (3 * (ρ + 1)) ≤ 8 := by
    have h43 := exp_one_div_four_le
    have hρ' : 3 * (ρ + 1) ≤ 6 := by linarith
    calc Real.exp (1 / 4) * (3 * (ρ + 1)) ≤ 4 / 3 * 6 :=
          mul_le_mul h43 hρ' (by linarith) (by norm_num)
      _ = 8 := by norm_num
  have hhop : ∀ (r : SignedPerm (Fin 3)) (a : Fin 2 ⊕ Fin 2), ∑ a',
      ‖bondHopping chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) a a'‖ ≤
        3 * (ρ + 1) := fun r a ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := chamberGamma)
      (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ ρ r a).trans (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ]
  have hψb : ∀ (s : ℝ) x, ‖(chamberSitePhase L k q ((s : ℂ) • W + R0) x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) ∧
      ‖(((chamberSitePhase L k q ((s : ℂ) • W + R0) x)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) := fun s x ↦ by
    have h := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift
      hLo h𝔦0 (fun b ↦ ((s : ℂ) • W + R0) (LatticeLink.equivCubicalCell.symm b))
      (fun l ↦ by
        rw [Real.norm_eq_abs]
        refine (him s _).trans (le_of_eq ?_)
        field_simp) (x, 1)
    refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring
  have hz : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, bondChargeC (ZMod.torusCast (L ^ k * N))
      (fun l ↦ Complex.I * q * W (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
      ‖bondPhaseC (ZMod.torusCast (L ^ k * N)) (fun l ↦ linkPhaseC q R0 l *
        Complex.exp (s * (Complex.I * q * W (LatticeLink.equivCubicalCell.symm l)))) x
        (Fin.last 3)‖ ≤ Real.exp (1 / 4) := by
    intro s _ x _
    rw [← linkPhaseC_smul_add q W R0 (s : ℂ)]
    unfold bondPhaseC
    split_ifs
    · exact (norm_exp_I_mul_le_and_inv_le ((him s _).trans hqM4)).1
    · exact (norm_exp_I_mul_le_and_inv_le ((him s _).trans hqM4)).2
    · rw [norm_one]
      exact Real.one_le_exp (by norm_num)
  have hψ : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖((chamberSitePhase L k q R0 * fun y ↦
      Units.mk0 (Complex.exp (s * (Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N))
        L k ZMod.torusLift (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
        (Complex.exp_ne_zero _)) x : ℂ)‖ ≤ Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) := by
    intro s _ x
    rw [← chamberSitePhase_smul_add L k q W R0 (s : ℂ)]
    exact (hψb s x).1
  have hψ' : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖((((chamberSitePhase L k q R0 * fun y ↦
      Units.mk0 (Complex.exp (s * (Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N))
        L k ZMod.torusLift (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))))
        (Complex.exp_ne_zero _)) x)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * M) / 2) := by
    intro s _ x
    rw [← chamberSitePhase_smul_add L k q W R0 (s : ℂ)]
    exact (hψb s x).2
  have hdη : ∀ x : Fin 3 → ZMod (L ^ k * N), ((L ^ k : ℕ) : ℝ)⁻¹ * ‖Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
      3 / 2 * (((L ^ k : ℕ) : ℝ)⁻¹ * εB) := fun x ↦ by
    have h1 : ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤ 3 / 2 * εB := by
      refine (hd x).trans ?_
      have hite : (if torusBlockIndex (L ^ k) N (siteCast rfl x) ∈ P then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      calc 3 / 2 * εB * (if torusBlockIndex (L ^ k) N (siteCast rfl x) ∈ P then (1 : ℝ) else 0)
          ≤ 3 / 2 * εB * 1 := mul_le_mul_of_nonneg_left hite (by positivity)
        _ = 3 / 2 * εB := mul_one _
    calc _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (3 / 2 * εB) := mul_le_mul_of_nonneg_left h1 hη.le
      _ = 3 / 2 * (((L ^ k : ℕ) : ℝ)⁻¹ * εB) := by ring
  have hsmη : 146 * (((L ^ k : ℕ) : ℝ)⁻¹ * εB) * 𝒮 ≤ ((L ^ k : ℕ) : ℝ)⁻¹ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsmall hη.le
    calc 146 * (((L ^ k : ℕ) : ℝ)⁻¹ * εB) * 𝒮 = ((L ^ k : ℕ) : ℝ)⁻¹ * (146 * εB * 𝒮) := by
          ring
      _ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * (1 / 2) := h1
      _ = ((L ^ k : ℕ) : ℝ)⁻¹ / 2 := by ring
  have hseg := isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment
    (ZMod.torusCast (L ^ k * N)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μk sum_smul_bondDirection_standard hη hb.le hb1
    (nbr := fun z z' : Fin 3 → ZMod N ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
    (fun x ↦ by
      simpa only [siteCast_rfl] using
        torusBlockIndex_chamberNeighbor_last (fun ν ↦ ZMod.torusCast_single _ ν) x)
    card_filter_faceNeighbour_le card_filter_faceNeighbour_le' (ω := fun _ _ ↦ (1 : ℝ≥0))
    (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by rw [NNReal.coe_one]; exact Real.one_le_exp zero_le_one)
    (z := linkPhaseC q R0)
    (c := fun l ↦ Complex.I * q * W (LatticeLink.equivCubicalCell.symm l))
    (εc := ((L ^ k : ℕ) : ℝ)⁻¹ * εB) (mul_nonneg hη.le hεB0)
    (Real.exp_pos _).le (by positivity) hθh h𝔦4 hcε hhop (chamberSitePhase L k q R0)
    (U := fun s y ↦ Units.mk0 (Complex.exp (s * (Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1)))) (Complex.exp_ne_zero _))
    (fun y ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))
    (fun _ _ ↦ rfl) hdη hz hψ hψ' (by linarith) hFr (hSr.trans h2𝒮) hsmη (T := 1)
    ⟨zero_le_one, le_rfl⟩
  have e1 : (fun l ↦ linkPhaseC q R0 l * Complex.exp (((1 : ℝ) : ℂ) *
      (Complex.I * q * W (LatticeLink.equivCubicalCell.symm l)))) =
        linkPhaseC q (chamberPhotonField L k N rfl A + C +
          chamberSeamField (L ^ k * N) fun _ ↦ Real.pi / q) := by
    rw [Complex.ofReal_one, ← linkPhaseC_smul_add q W R0 1, ← eB]
  have e2 : (chamberSitePhase L k q R0 * fun y ↦ Units.mk0 (Complex.exp (((1 : ℝ) : ℂ) *
      (Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1)))) (Complex.exp_ne_zero _)) =
        chamberSitePhase L k q (chamberPhotonField L k N rfl A + C +
          chamberSeamField (L ^ k * N) fun _ ↦ Real.pi / q) := by
    rw [Complex.ofReal_one, ← chamberSitePhase_smul_add L k q W R0 1, ← eB]
  rw [e1, e2] at hseg
  refine ⟨hDr.ne_zero, hseg.1.ne_zero, ?_⟩
  exact exists_chamberTerminalDensity_eq_mul_one_add_of_complexMark ρ μk L hL k hk N hρ hμ sc
    rfl cube q α (fun _ ↦ Real.pi / q) m Pol εv 𝔓 𝓔 h𝓔 (chamberPhotonField L k N rfl A) C A rfl
    hE hζ hm hH hHb (linkPhaseC q R0) (chamberSitePhase L k q R0) h𝒮 hFr (hSr.trans h2𝒮) hDr
    (hKr.trans hg₁) hg₁1
    (c := fun l ↦ Complex.I * q * W (LatticeLink.equivCubicalCell.symm l))
    (U := fun s y ↦ Units.mk0 (Complex.exp (s * (Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1)))) (Complex.exp_ne_zero _))
    (fun y ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift
        (fun b ↦ W (LatticeLink.equivCubicalCell.symm b)) (y, 1))
    (by rw [eB, linkPhaseC_smul_add]; simp only [one_mul])
    (by rw [eB, chamberSitePhase_smul_add])
    hεB0 (Real.exp_pos _).le (by positivity) hθh h𝔦4 hcP hcε hhop (fun _ _ ↦ rfl) hd hz hψ hψ'
    hsmall he0 he1 hε0 hC₀ hCK hs₃ hcfl hg hs₂ hεB hh hne hcκ0 hcκ hCb hwt

/-- **prop:interacting-factor at several marks, for every real twist and every field of a set,
with the factor form discharged: one logarithm `𝒢(t; θ, A)`, a REDUCTION** (QED3.tex 31a47c5
l.18094–18107 on `𝔻(r) × ℝ³ × S`, the factor form l.18088–18091 at every mark of the polydisc;
the form of `𝒢` read by prop:interacting-complement l.19081–19084). PREMISES, named first: the
terminal input at the shifted seam at every real twist, `‖F_k(A_{χ'(θ)})⁻¹‖ ≤ 𝒮₀` (at the stop
torus by `exists_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le`); the sup bound of the
marked field on the polydisc, `‖𝒞(t)‖_∞ ≤ M` for `|t_i| < r`; the activity and mass bounds; and,
at every real twist `θ` and every `A ∈ S`, at `A_θ = A + θ/(qN)`: the interaction family
`V(θ, A)` analytic in the marks (l.18056–18059), the bounds of `W = H_k^ph A_θ - c_θ`
(l.14871–14882), and at every mark the domain, and the field rows at
`B(t) = H_k^ph A_θ + 𝒞(t) + A_χ` (l.17424–17427); the analyticity of `t ↦ ∑_X 𝔓(X, 𝒞(t))`.
DISCHARGED: the factor form at every mark, the invertibility of `D_k` at the reference and of
`F_k(B(t))` (`exists_chamberTerminalDensity_eq_mul_one_add_of_twist_seam_insertion` at
`𝒞(t) + c_θ + A_χ`, with `δ = e^{1/4-9ε}`). WEAKER than the print, said first: the premises
above; everything said first in
`exists_chamberTerminalDensity_eq_mul_one_add_of_twist_seam_insertion`; the logarithm is chosen
field by field, so the joint continuity in `(t, θ, A)` of l.18102–18104 is not stated; the density
is `chamberTerminalDensity` at `A_θ`, not identified here with a stop density at an external
connection. Conclusion: that of `exists_log_chamberTerminalDensity_twist_sum_mark_of_factor`. -/
theorem exists_log_chamberTerminalDensity_twist_sum_mark_of_complexMark {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (μk : ℝ) (hμ : 0 < μk) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ)
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) {q : ℝ} (hq : q ≠ 0) (α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (hαχ : αχ = fun _ ↦ Real.pi / q) (εv m : ℂ)
    (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    {σ : Type*} [Fintype σ] [DecidableEq σ] (c : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {r : ℝ} (hr : 0 < r) (S : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))
    (h𝔓 : AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ ∑ X ∈ Pol, 𝔓 X (fun l ↦ ∑ i, t i * c i l))
      (Metric.ball 0 r))
    (V : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (σ → ℂ) →
      ExteriorAlgebra.WeightedEven
        (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1)
    {M : ℝ} (hMc : ∀ t ∈ Metric.ball (0 : σ → ℂ) r, ∀ l, ‖∑ i, t i * c i l‖ ≤ M)
    (h𝔦 : 12 * ((L : ℝ) ^ k * |q| * M) ≤ 1) (h𝔦μ : 24 * ((L : ℝ) ^ k * |q| * M) ≤ μk)
    {𝒮₀ : ℝ}
    (hS₀ : ∀ θ : Fin 3 → ℝ, (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q))
          (chamberSitePhase L k q (chamberSeamField T
            fun I ↦ (θ (Set.powersetCard.ofSingleton.symm I) + Real.pi) / q)))⁻¹ : ℝ) ≤ 𝒮₀)
    (hsm₀ : 146 * ((L : ℝ) ^ k * |q| * M) * 𝒮₀ ≤ 1 / 2)
    {e ε C₀ cκ cfl : ℝ} {h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ} {κ : ℝ}
    {d : Finset Cb → ℝ}
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (hE : activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)))
    (hm : ‖m‖ ≤ e ^ (3 / 4 - 8 * ε))
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮) (h2𝒮 : 2 * 𝒮₀ ≤ 𝒮) {g₁ : ℝ}
    (hg₁ : (blockPenaltyCoeff (L : ℝ) k)⁻¹ + 4 / μk ≤ g₁)
    {P : Finset (Fin 3 → ZMod N)} {εB : ℝ} (hεB0 : 0 ≤ εB) (hsmall : 146 * εB * 𝒮 ≤ 1 / 2)
    (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hC₀ : 1 ≤ C₀) (hCK : 226 * 𝒮 ^ 2 ≤ C₀ ^ 2)
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (hcfl : 0 ≤ cfl) (hg : 4 * C₀ * (N : ℝ) ^ 3 * g₁ ≤ e ^ (-(1 / 4) + ε))
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε))
    (hεB : εB ≤ e ^ (1 - ε) / 2) (hh : ∀ g, e ^ (-(1 / 4) + ε) ≤ h g)
    (hne : ∀ Z ∈ Pol, Z.Nonempty) (hcκ0 : 0 ≤ cκ)
    (hcκ : ∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ)
    (hCb : (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3)
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (hwt : ∀ g, wt g = C₀⁻¹ * e ^ (-(1 / 4) + ε))
    (hP : ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
      (∀ t, ExteriorAlgebra.WeightedEven.val _ 1 (V θ A t) = chamberStepInteraction ρ μk L k N
        sc hT cube q α αχ m Pol 𝓔 (chamberPhotonField L k N hT
          (fun l ↦ A l + θ l.dir / (q * N))) (fun l ↦ ∑ i, t i * c i l)) ∧
      AnalyticOnNhd ℂ (V θ A) (Metric.ball 0 r) ∧
      (∀ x, bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
          (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3) ≠ 0 →
        torusBlockIndex (L ^ k) N (siteCast hT x.1) ∈ P ∧
          torusBlockIndex (L ^ k) N
            (siteCast hT (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1) ∈ P) ∧
      (∀ x, ‖bondChargeC (ZMod.torusCast T) (fun l ↦ Complex.I * q *
          (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm l)) x (Fin.last 3)‖ ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * εB) ∧
      (∀ x, ‖Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
          (fun b ↦ (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) -
            fun l' : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((θ l'.dir / (q * T) : ℝ) : ℂ))
            (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
        3 / 2 * εB * (if torusBlockIndex (L ^ k) N (siteCast hT x) ∈ P then 1 else 0)) ∧
      ∀ t ∈ Metric.ball (0 : σ → ℂ) r,
        (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)),
          fun l ↦ ∑ i, t i * c i l) ∈ dom ∧
        (∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) +
            (fun l ↦ ∑ i, t i * c i l) + chamberSeamField T αχ))
          (chamberSitePhase L k q
            (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) +
              (fun l ↦ ∑ i, t i * c i l) + chamberSeamField T αχ)))
          (chamberPairQuotient L k sc q α
            (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) +
              (fun l ↦ ∑ i, t i * c i l) + chamberSeamField T αχ)) i j‖ ≤ C₀) ∧
        ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) +
            (fun l ↦ ∑ i, t i * c i l) + chamberSeamField T αχ))
          (chamberSitePhase L k q
            (chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) +
              (fun l ↦ ∑ i, t i * c i l) + chamberSeamField T αχ)))
          (chamberPairQuotient L k sc q α
            (-(chamberPhotonField L k N hT (fun l ↦ A l + θ l.dir / (q * N)) +
              (fun l ↦ ∑ i, t i * c i l) + chamberSeamField T αχ))) i j‖ ≤ C₀) :
    ∃ G : (σ → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ,
      (∀ θ A, G 0 (θ, A) = 0) ∧ ∀ θ : Fin 3 → ℝ, ∀ A ∈ S,
        AnalyticOnNhd ℂ (fun t ↦ G t (θ, A)) (Metric.ball 0 r) ∧
        (∀ t : σ → ℂ, (∀ i, ‖t i‖ < r) →
          chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, t i * c i l) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
              (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ ∑ i, (0 : σ → ℂ) i * c i l) *
              Complex.exp (G t (θ, A))) ∧
        ∀ i : σ, ContinuousOn (fun u : ℂ ↦ G (Pi.single i u) (θ, A)) (Metric.ball 0 r) ∧
          ∀ u ∈ Metric.ball (0 : ℂ) r, Complex.exp (G (Pi.single i u) (θ, A)) =
            chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ u * c i l) /
              chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
                (fun l ↦ A l + θ l.dir / (q * N)) (fun l ↦ 0 * c i l) := by
  have hs₃' : e ^ (1 / 4 - 9 * ε) ≤ 1 := hs₃.trans (by norm_num)
  refine exists_log_chamberTerminalDensity_twist_sum_mark_of_factor hρ μk hμ L hL k hk N sc hT
    cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 c hr hs₃' S h𝔓 V
    (fun θ _ t ↦ linkPhaseC q ((fun l ↦ ∑ i, t i * c i l) +
      ((fun l ↦ ((θ l.dir / (q * T) : ℝ) : ℂ)) + chamberSeamField T αχ)))
    (fun θ _ t ↦ chamberSitePhase L k q ((fun l ↦ ∑ i, t i * c i l) +
      ((fun l ↦ ((θ l.dir / (q * T) : ℝ) : ℂ)) + chamberSeamField T αχ))) ?_
  intro θ A hA
  obtain ⟨hVal, hV, hcP, hcε, hd, ht⟩ := hP θ A hA
  have key := fun (t : σ → ℂ) (htr : t ∈ Metric.ball (0 : σ → ℂ) r) ↦
    exists_chamberTerminalDensity_eq_mul_one_add_of_twist_seam_insertion hρ hρ1 μk hμ L hLo hL
      k hk N sc hT cube hq α αχ hαχ εv m Pol 𝔓 𝓔 h𝓔 θ (fun l ↦ A l + θ l.dir / (q * N))
      (fun l ↦ ∑ i, t i * c i l) (hMc t htr) h𝔦 h𝔦μ (hS₀ θ) hsm₀ hE (ht t htr).1 hm
      (ht t htr).2.1 (ht t htr).2.2 h𝒮 h2𝒮 hg₁ hεB0 hcP hcε hd hsmall he0 he1 hε0 hC₀ hCK hs₃
      hcfl hg hs₂ hεB hh hne hcκ0 hcκ hCb hwt
  refine ⟨hVal, hV, fun t htr ↦ (key t htr).2.1, fun t htr ↦ (key t htr).1, fun t htr ↦ ?_⟩
  obtain ⟨r₁, hy, hr₁⟩ := (key t htr).2.2
  exact ⟨r₁, hy, hr₁.trans_eq (by ring)⟩

end AbelianGauge
