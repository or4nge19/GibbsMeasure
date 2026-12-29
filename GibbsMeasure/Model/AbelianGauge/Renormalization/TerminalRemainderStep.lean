/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputTwistStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonCurve
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalStepReference
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerDensity
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerShift
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerComplement

/-!
# prop:term-remainder at the stop, composed from the step data

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971) in the form `∀ θ, ∀ A`, mean zero with
`‖dA‖ ≤ p`, `Y(θ, A) = c(θ) (1 + r)` with `‖r‖ ≤ ½ e^{1/4-9ε}`: the form of the premise `hrem` of
`exists_matterDefect_matterPartition_le_of_remainder_perStop` at `Y(θ, A) = towerFineDensity …
(A + θ/(q N))`, composed from the step-data reduction of lem:terminal-common-perturbation along
the photon segment
(`weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_photon`), the
antiperiodic normalisation bridge (`exists_chamberTerminalDensity_eq_mul_one_add_of_termStop`)
and the terminal input at the twist (`exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le`).
REDUCTIONS: the identification with the step density, the terminal vacuum and the twist
normalisation, the trajectory bounds, the field rows and the photon bound are premises.

* `AbelianGauge.chamberPhotonField_add_dirConst`: `H_k^ph (A + c) = H_k^ph A + η_k c` for a
  constant `c` (l.4357), in link variables.
* `AbelianGauge.exists_chamberTerminalDensity_eq_mul_one_add_of_photon`: the step density at one
  coarse datum against the twist, from the photon bound (REDUCTION).
* `AbelianGauge.exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity`: the composition
  (REDUCTION).

## References

* QED3.tex 31a47c5: l.4357, l.14140–14152, l.14734, l.14833–14837, l.14864–14877, l.14899–14953,
  l.14961–14995, l.17409–17413, l.17424–17427.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
  ExteriorAlgebra
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The photon field of a field plus a constant** (QED3.tex 31a47c5 l.4357: `H_k^ph` preserves
constants): in link variables `H_k (A + c ∘ dir) = H_k A + L^{-k} c ∘ dir`
(`lineLandauMinimizer_dirConst`). -/
theorem chamberPhotonField_add_dirConst (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ}
    [NeZero T] (hT : T = L ^ k * N) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (f : Fin 3 → ℝ) :
    chamberPhotonField L k N hT (A + fun l ↦ f l.dir) =
      chamberPhotonField L k N hT A + fun l ↦ ((((L : ℝ) ^ k)⁻¹ * f l.dir : ℝ) : ℂ) := by
  have h1 : lineLandauMinimizer L N k (A + fun l ↦ f l.dir) =
      lineLandauMinimizer L N k A + fun l ↦ ((L : ℝ) ^ k)⁻¹ * f l.dir := by
    rw [map_add, lineLandauMinimizer_dirConst (L := L) (N := N) k f]
  funext l
  obtain ⟨x, ν⟩ := l
  simp only [chamberPhotonField, h1, Pi.add_apply, linkTransport_apply, Complex.ofReal_add]

/-- **The step density at one coarse datum against the twist, from the photon bound** (QED3.tex
31a47c5 eq:term-density-remainder l.14965–14969 at one coarse datum, through the first line of
eq:term-terminal-interaction-bound l.14947–14953 and eq:term-terminal-Gaussian l.14988–14990):
REDUCTION, NOT the source statement. PREMISES, named first: the activity bound `‖𝓔‖ ≤ e^{1/4-7ε}`
with `(H_k^ph A, 0)` in its domain and `|m| ≤ e^{3/4-8ε}` (l.14901–14902); the field rows of both
substitutions at `B = H_k^ph A + A_χ` (eq:interacting-global-field-rows l.17424–17427, `C^F ≤ C₀`);
the terminal input at the twist `R_t` (eq:interacting-terminal-input l.17409–17413, unweighted);
the photon bound `|q 𝒜⁰| ≤ η_k ε_B`, `ε_B ≤ e^{1-ε}/2` (l.14876–14877), for the real split
`H_k^ph A + A_χ = 𝒜⁰ + R_t`. Weaker than the print, first: the premises; `C₀² ≥ 1328 𝒮²`, which
is `C_K' ≤ C₀²`; the print has `C₀² ≥ C_K = 226 𝒮²` (l.14900, l.17442, l.21036) and does not
give this; `0 ≤ ρ ≤ 1`; the first three stop conditions
(l.14833–14837) at the operator's `b_k`, `μ_k`; `ε ≤ 1/6`; `h ≥ e^{-1/4+ε}` on every leg, the cube
count and `|cubes| ≤ N³`; `C = 0`. Conclusion:
`y_k^x(A; 0) = e^{-ε^v N³ + ∑ 𝔓(0)} (det D_k(R_t) / det D_k(A_χ)) (1 + r)` with
`‖r‖ ≤ ½ e^{1/4-9ε}`. -/
theorem exists_chamberTerminalDensity_eq_mul_one_add_of_photon (ρ μk : ℝ) (L : ℕ) [NeZero L]
    (hL1 : 1 < L) (hLo : Odd L) (k : ℕ) (hk : 1 ≤ k) (N : ℕ) [NeZero N] {T : ℕ} [NeZero T]
    (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (A0 Rt : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hBB : B = chamberPhotonField L k N hT A + 0 + chamberSeamField T αχ)
    (hB : B = (fun l ↦ (A0 l : ℂ)) + fun l ↦ (Rt l : ℂ))
    {e ε C₀ cκ cfl : ℝ} {h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ} {κ : ℝ}
    {d : Finset Cb → ℝ}
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (hE : activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)))
    (hζ : (chamberPhotonField L k N hT A, 0) ∈ dom) (hm : ‖m‖ ≤ e ^ (3 / 4 - 8 * ε))
    (hH : ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q B) (chamberSitePhase L k q B))
      (chamberPairQuotient L k sc q α B) i j‖ ≤ C₀)
    (hHb : ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q B) (chamberSitePhase L k q B))
      (chamberPairQuotient L k sc q α (-B)) i j‖ ≤ C₀)
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
      (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (fun a ↦ torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q fun l ↦ (Rt l : ℂ))
        (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))⁻¹ : ℝ) ≤ 𝒮)
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hμ : 0 < μk) {εB : ℝ}
    (hA0 : ∀ l, |q * A0 l| ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB) (hεB : εB ≤ e ^ (1 - ε) / 2)
    (he0 : 0 < e) (he1 : e ≤ 1) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6) (hC₀ : 1 ≤ C₀)
    (hCK : 1328 * 𝒮 ^ 2 ≤ C₀ ^ 2) (hcκ0 : 0 ≤ cκ) (hcfl : 0 ≤ cfl)
    (hs₁ : 8 * C₀ ^ 2 * (N : ℝ) ^ 6 * ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + μk⁻¹) ≤ e ^ (-ε / 2))
    (hs₂ : 4 * (2 * C₀ + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε))
    (hs₃ : e ^ (1 / 4 - 9 * ε) ≤ 1 / 8)
    (hh : ∀ g, e ^ (-(1 / 4) + ε) ≤ h g) (hne : ∀ Z ∈ Pol, Z.Nonempty)
    (hcκ : ∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ)
    (hCb : (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3)
    {wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ} [Fact (∀ g, 0 < wt g)]
    (hwt : ∀ g, wt g = C₀⁻¹ * e ^ (-(1 / 4) + ε)) :
    ∃ r : ℂ, chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A 0 =
        Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q fun l ↦ (Rt l : ℂ))
              (chamberSitePhase L k q fun l ↦ (Rt l : ℂ))).det /
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))).det) * (1 + r) ∧
      ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  subst hBB
  have hF := (isUnit_det_chamberOperators_of_im_eq_zero isHermitian_chamberGamma
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ L hL1 k hk hT hμ q
    (fun l ↦ (Rt l : ℂ)) (fun l ↦ Complex.ofReal_im _)).1
  have hV :=
    weightedCoeffNorm_gaussianForm_sub_add_norm_reweight_chamberStepInteraction_le_of_photon
      ρ μk L hL1 hLo k hk N sc hT cube q α αχ m Pol 𝓔 (chamberPhotonField L k N hT A) 0 A0 Rt hB
      hE hζ hm hH hHb h𝒮 hS hρ hρ1 hμ hA0 hεB he0 he1 hε0 (by linarith) hC₀ hCK hcfl hs₂ hh hne
      hcκ0 hcκ hCb hwt
      ⟨chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔
        (chamberPhotonField L k N hT A) 0,
        chamberStepInteraction_mem_even ρ μk L k N sc hT cube q α αχ m Pol h𝓔 _ 0⟩ rfl
  rw [linkPhaseC_ofReal_eq_circle q Rt] at hV hF
  obtain ⟨r, hr, hr'⟩ := exists_chamberTerminalDensity_eq_mul_one_add_of_termStop hρ μk hμ L hL1
    k hk N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A 0
    (fun b ↦ Circle.exp (q * Rt (LatticeLink.equivCubicalCell.symm b)))
    (chamberSitePhase L k q fun l ↦ (Rt l : ℂ))
    (norm_chamberSitePhase_of_im_eq_zero L k q (fun l ↦ Complex.ofReal_im _)) hF he0 he1 hε0 hε
    hC₀ hcκ0 hcfl hs₁ hs₂ hs₃ hwt hV
  refine ⟨r, ?_, hr'⟩
  rw [hr, linkPhaseC_ofReal_eq_circle q Rt]

/-- Label RV133-ad. REDUCTION, NOT prop:term-remainder. QED3.tex 31a47c5 l.14961–14971. PREMISES:
(M1) Y(θ, A) = Λ(θ)·y_k^x(A^g + c_θ; 0) (l.14140–14148, the gauge clause l.14151–14152); (VAC)
Λ(θ)e^{−ε^vN³+Σ𝔓(0)}·det D_k(R_θ)/det D_k(A_χ) = c(θ), the print's e^{−ε_k^vℓ_*³}R_θ^tw (l.14734,
l.14988–14990); (M2) ‖𝓔‖ ≤ e^{1/4−7ε} with (H_k^ph(A^g + c_θ), 0) in its domain, and |m| ≤
e^{3/4−8ε} (l.14901–14902); (ROWS) the field rows of both substitutions at B(θ, A) with C^F ≤ C₀
(l.17424–17427); (PHOTON) |q H_k^ph A^g| ≤ η_k ε_B with ε_B ≤ e^{1−ε}/2 (l.14864–14877). Conclusion:
for every θ and every mean-zero A within the curl scale p, Y(θ, A) = c(θ)(1 + r), ‖r‖ ≤ ½e^{1/4−9ε}
= ε₁ (l.14856, l.14965–14969). NOT STATED: 'For a controlled real pair on R ∈ {R^*, LR^*}' (one
stop; abstract Y, Λ, c); 'The remainder is continuous in (θ, A)' (l.14971). RESTRICTION: the Wilson
parameter is ρ = 1/2 (the value of the continuum theorem, l.949–950; the RG sections have 0 < ρ < 1,
l.10244). HYPOTHESES: the first three stop conditions (l.14833–14837) at the operator's b_k and μ_k;
ε ≤ 1/6; C₀ ≥ 1; in the form with 1328, 1328𝒮² ≤ C₀², which is C_K′ ≤ C₀² and not the print's; in
the form with 226, 226𝒮² ≤ C₀², the print's C₀² ≥ C_K (l.14900, l.17442, l.21036); h ≥ e^{−1/4+ε} on
every leg; non-empty polymers, the cube count c_κ, |cubes| ≤ N³; the carrier's window with sc ≥
M₀L^k. BINDER ORDER: ∃ 𝒮 ≥ 1, ∃ M₀, before L and every other datum; then the data, the premises, the
hypotheses, θ, A. Discharged: the terminal input at the twist R_θ = η_k c_θ + A_χ, the invertibility
there, the curve to B, the bridge from A_χ to the twist; in the form with 226 also the smallness of
the segment and the first row.

**prop:term-remainder at the stop from the step data** (QED3.tex 31a47c5 l.14961–14995):
REDUCTION, NOT the source statement. PREMISES, named first, with their owners:
(M1, lanes C9 and C9-B) the identification `Y(θ, A) = Λ(θ) y_k^x(A^g + c_θ; 0)` of the density with
the integrated step density at the gauge representative `A^g` (eq:term-iterated-density
l.14140–14148 along the trajectory, and the gauge clause l.14151–14152);
(VAC, lane C9 for the terminal vacuum and the normaliser `Λ`, this lane for the twist ratio
`det D_k(R_θ) / det D_k(A_χ)` against the antiperiodic coarse ratio `R(θ)`):
`Λ(θ) e^{-ε^v N³ + ∑ 𝔓(0)} det D_k(R_θ) / det D_k(A_χ) = c(θ)` (the print's
`e^{-ε_k^v ℓ³} R_θ^tw`, `R_θ^tw = det D_k(c_θ)/det D_k(0)`, l.14734, l.14988–14990);
(M2, lane C9) the activity and mass bounds of the trajectory at the stop, `‖𝓔‖ ≤ e^{1/4-7ε}` with
`(H_k^ph(A^g + c_θ), 0)` in its domain and `|m| ≤ e^{3/4-8ε}` (l.14901–14902, by
prop:rgfl-continuation l.13602);
(ROWS, this lane) the field rows of both substitutions at `B(θ, A) = H_k^ph(A^g + c_θ) + A_χ`
(eq:interacting-global-field-rows l.17424–17427, `C^F ≤ C₀`);
(PHOTON, owner open) the photon bound `|q H_k^ph A^g| ≤ η_k ε_B` with `ε_B ≤ e^{1-ε}/2`
(l.14864–14877).
WEAKER than the print, first: the premises; one stop and an abstract density `Y` and normaliser
`c` (at `Y(θ, A) = towerFineDensity … (A + θ/(q N))` and `c(θ) = c_ap e^{-V} R(θ)` the conclusion is
the premise `hrem` of `exists_matterDefect_matterPartition_le_of_remainder_perStop`); no
continuity clause; `C₀² ≥ C_K' = 1328 𝒮²`; the print has
`C₀² ≥ C_K = 226 𝒮²` (l.14900, l.17442, l.21036) and does not give this, with
`𝒮` existential, chosen before `L`; the first three stop conditions (l.14833–14837) at the
operator's `b_k`, `μ_k`, the second also for the segment; `ε ≤ 1/6`; `h ≥ e^{-1/4+ε}` on every leg,
the cube count, `|cubes| ≤ N³`; the carrier's window for the terminal input with `sc ≥ M₀ L^k`.
Discharged: the terminal input at the twist `R_θ = η_k c_θ + A_χ` (the print's `c_θ`,
l.14871–14875, here with the seam), the invertibility of `F_k` there, the curve from the twist
to `B`, and the bridge from the reference `A_χ` to the twist.
SENTENCE TABLE against l.14961–14971. "For a controlled real pair on `R ∈ {R^*, LR^*}`": NOT
stated; the trajectory enters through M1, VAC and M2 at one stop. "every mean-zero real coarse
field `A` with `‖dA‖_∞ ≤ p_*` and every `θ ∈ ℝ³` satisfy `Y_*(A + c_θ) = e^{-ε_k^v ℓ_*³} R_θ^tw
(1 + r_*)`, `|r_*| ≤ ε_1`": the conclusion, with `A ∈ terminalSmall … p`, `dirMean A = 0`,
`Y(θ, A)` for `Y_*(A + c_θ)`, `c(θ)` for the prefactor through VAC, `ε_1 = ½ e^{1/4-9ε}`
(l.14855–14858). "The remainder is continuous in `(θ, A)` on this set": NOT stated. -/
theorem exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ,
      ∀ (μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (sc K' : ℕ)
        [NeZero K'] [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
        (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
        (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
        (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
        (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
            ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
        (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
        (Ag : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
        (Rt : (Fin 3 → ℝ) → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
        (Bf : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) →
          LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
        (Y : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → ℂ)
        (Λ : (Fin 3 → ℝ) → ℂ) (cR : (Fin 3 → ℝ) → ℝ) (e ε C₀ cκ cfl p εB κ : ℝ)
        (h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ) (d : Finset Cb → ℝ)
        (dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)))
        (wt : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℝ) [Fact (∀ g, 0 < wt g)],
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 →
        Y θ A = Λ θ * chamberTerminalDensity (1 / 2) μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
          (Ag A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ θ * (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6]
              (1 / 2) (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q fun l ↦ (Rt θ l : ℂ))
              (chamberSitePhase L k q fun l ↦ (Rt θ l : ℂ))).det /
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6]
              (1 / 2) (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q (chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberSeamField T αχ))).det)) = ((cR θ : ℝ) : ℂ)) →
      activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 →
        (chamberPhotonField L k N hT
          (Ag A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)), 0) ∈ dom) →
      ‖m‖ ≤ e ^ (3 / 4 - 8 * ε) →
      (∀ θ A, Bf θ A = chamberPhotonField L k N hT
          (Ag A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)) + 0 +
        chamberSeamField T αχ) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 → ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T)
          chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μk (linkPhaseC q (Bf θ A)) (chamberSitePhase L k q (Bf θ A)))
          (chamberPairQuotient L k sc q α (Bf θ A)) i j‖ ≤ C₀) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 → ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T)
          chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μk (linkPhaseC q (Bf θ A)) (chamberSitePhase L k q (Bf θ A)))
          (chamberPairQuotient L k sc q α (-Bf θ A)) i j‖ ≤ C₀) →
      (∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p), dirMean A = 0 →
        ∀ l, |q * linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k (Ag A))
          l| ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB) →
      εB ≤ e ^ (1 - ε) / 2 →
      (∀ θ l, Rt θ l = ((L : ℝ) ^ k)⁻¹ * (θ l.dir / (q * N)) +
        CubicalCochain.seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell l)) →
      1 < L → Odd L → 1 ≤ k → 0 < μk → μk ≤ 1 →
      sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) → 3 * sc + L ^ k ≤ L ^ k * N →
      4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      0 < e → e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 6 → 1 ≤ C₀ → 1328 * 𝒮 ^ 2 ≤ C₀ ^ 2 → 0 ≤ cκ → 0 ≤ cfl →
      8 * C₀ ^ 2 * (N : ℝ) ^ 6 * ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + μk⁻¹) ≤ e ^ (-ε / 2) →
      4 * (2 * C₀ + cκ + 5 * cfl + 6) * (N : ℝ) ^ 3 ≤ e ^ (-ε) →
      e ^ (1 / 4 - 9 * ε) ≤ 1 / 8 →
      (∀ g, e ^ (-(1 / 4) + ε) ≤ h g) → (∀ Z ∈ Pol, Z.Nonempty) →
      (∀ y, ∑ Z ∈ Pol with y ∈ Z, Real.exp (-κ * d Z) ≤ cκ) →
      (Fintype.card Cb : ℝ) ≤ (N : ℝ) ^ 3 →
      (∀ g, wt g = C₀⁻¹ * e ^ (-(1 / 4) + ε)) →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 → ∃ r : ℂ, Y θ A = ((cR θ : ℝ) : ℂ) * (1 + r) ∧
          ‖r‖ ≤ 1 / 2 * e ^ (1 / 4 - 9 * ε) := by
  obtain ⟨_ϑ, _hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, H1⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le (ρ := 1 / 2) (by norm_num)
  refine ⟨𝒮, h𝒮, M₀, ?_⟩
  intro μk L _ k N _ T _ sc K' _ _ _ Cb _ _ hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 Ag Rt Bf Y Λ cR e ε C₀
    cκ cfl p εB κ h d dom wt _ hM1 hvac hE hζ hm hBf hH hHb hph hεB hRt hL1 hLo hk hμ hμ1 hNK hdvd
    hodd hN3 h4 hM he0 he1 hε0 hε hC₀ hCK hcκ0 hcfl hs₁ hs₂ hs₃ hh hne hcκ hCb hwt θ A hA hmean
  have hS := (H1 L hLo hL1 k hk N hT μk hμ.le hμ1 sc K' hNK hdvd hodd hN3 h4 hM q
    (fun ν ↦ ((L : ℝ) ^ k)⁻¹ * (θ ν / (q * N))) αχ 0 (Rt θ)
    (fun l ↦ by rw [hRt θ l]; simp only [Pi.zero_apply, add_zero])
    (fun _ _ ↦ 0) 0 le_rfl (by rw [zero_mul]; exact hcδ.le) (fun j x ν _ ↦ by simp)).2.2
  have hB : Bf θ A = (fun l ↦ ((linkTransport ((towerSize_eq k).trans hT.symm)
      (lineLandauMinimizer L N k (Ag A)) l : ℝ) : ℂ)) + fun l ↦ (Rt θ l : ℂ) := by
    rw [hBf θ A, chamberPhotonField_add_dirConst L k N hT (Ag A) (fun ν ↦ θ ν / (q * N))]
    funext l
    simp only [Pi.add_apply, add_zero, chamberPhotonField, chamberSeamField, hRt θ l]
    push_cast
    ring
  obtain ⟨r, hr, hr'⟩ := exists_chamberTerminalDensity_eq_mul_one_add_of_photon (1 / 2) μk L hL1
    hLo k hk N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
    (Ag A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N))
    (linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k (Ag A))) (Rt θ)
    (Bf θ A) (hBf θ A) hB hE (hζ θ A hA hmean) hm (hH θ A hA hmean) (hHb θ A hA hmean) h𝒮 hS
    (by norm_num) (by norm_num) hμ (hph A hA hmean) hεB he0 he1 hε0 hε hC₀ hCK hcκ0 hcfl hs₁ hs₂
    hs₃ hh hne hcκ hCb hwt
  refine ⟨r, ?_, hr'⟩
  rw [hM1 θ A hA hmean, hr, ← hvac θ]
  ring

end AbelianGauge
