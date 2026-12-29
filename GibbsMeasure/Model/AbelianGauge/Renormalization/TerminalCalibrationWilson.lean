/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderCalibrated

/-!
# The terminal input reduction and the field rows at every Wilson parameter

QED3.tex 31a47c5 prop:term-remainder (l.14961–14971) through lem:terminal-common-perturbation
(l.14899–14958) at the step data, and the field rows of eq:interacting-global-field-rows
(l.17424–17431) at the connection of eq:terminal-common-gauge (l.14871–14875), with the Wilson
parameter `ρ` a binder: `0 < ρ ≤ 1` for the reduction and `0 < ρ` for the rows (the RG sections
have `0 < ρ < 1`, l.10244; the continuum theorem fixes `ρ = 1/2`, l.949–950). The statements at
`ρ = 1/2` instantiate their inputs at `ρ = 1/2` and use no other property of that value; these
are the same proofs at `ρ`. Both are REDUCTIONS or carry the hypotheses of the statements at
`ρ = 1/2`, unchanged.

* `AbelianGauge.exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity_wilson`.
* `AbelianGauge.exists_sum_norm_evalMatrix_chamberPhotonField_le_wilson`.

## References

* QED3.tex 31a47c5: l.949–950, l.10244, l.14871–14875, l.14899–14971, l.17424–17431.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity'` but the restriction `ρ = 1/2`
(one stop; an abstract density `Y`, normaliser `Λ` and `c`; no continuity clause; `𝒮`, `M₀`
existential, here chosen after `ρ` and before `L`; the first three stop conditions at the
operator's `b_k`, `μ_k`; `ε ≤ 1/6`; `h ≥ e^{-1/4+ε}` on every leg; the cube count; the carrier's
window with `sc ≥ M₀ L^k`).
**prop:term-remainder at the stop from the step data, at the printed `C₀² ≥ C_K`, at every Wilson
parameter `0 < ρ ≤ 1`** (QED3.tex 31a47c5 l.14961–14995; `C₀² ≥ C_K` l.14900, `C_K = 226 𝒮²`
l.17442; the RG sections have `0 < ρ < 1`, l.10244): REDUCTION, NOT the source statement, on the
premises of that statement at `ρ`, named first: (M1) the identification of `Y` with the
integrated step density at the gauge representative; (VAC) the vacuum normalisation with the
ratio of the coarse determinants; (M2) the activity and mass bounds at the stop; (ROWS) the field
rows of both substitutions at `B(θ, A)`; (PHOTON) the photon bound `|q H_k^ph A^g| ≤ η_k ε_B`
with `ε_B ≤ e^{1-ε}/2` (l.14864–14877). GENERALISATION: every `0 < ρ ≤ 1`, with `ρ = 1` included;
the proof is that of the statement at `ρ = 1/2` with
`exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le` and
`exists_chamberTerminalDensity_eq_mul_one_add_of_photon'` at `ρ`. BINDER ORDER: `ρ`; `∃ 𝒮 ≥ 1`,
`∃ M₀`; then as that statement. Conclusion: for every `θ` and every mean-zero `A` within the curl
scale, `Y(θ, A) = c(θ)(1 + r)` with `‖r‖ ≤ ½ e^{1/4-9ε}`. -/
theorem exists_forall_density_eq_mul_one_add_of_chamberTerminalDensity_wilson {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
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
        Y θ A = Λ θ * chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
          (Ag A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N)) 0) →
      (∀ θ : Fin 3 → ℝ, Λ θ * (Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0) *
          ((coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6]
              ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μk (linkPhaseC q fun l ↦ (Rt θ l : ℂ))
              (chamberSitePhase L k q fun l ↦ (Rt θ l : ℂ))).det /
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6]
              ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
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
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μk (linkPhaseC q (Bf θ A)) (chamberSitePhase L k q (Bf θ A)))
          (chamberPairQuotient L k sc q α (Bf θ A)) i j‖ ≤ C₀) →
      (∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) N (towerCurlScale L (Fin 3) k * p),
        dirMean A = 0 → ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T)
          chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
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
      0 < e → e ≤ 1 → 0 ≤ ε → ε ≤ 1 / 6 → 1 ≤ C₀ → 226 * 𝒮 ^ 2 ≤ C₀ ^ 2 → 0 ≤ cκ → 0 ≤ cfl →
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
    exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le (ρ := ρ) hρ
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
  obtain ⟨r, hr, hr'⟩ := exists_chamberTerminalDensity_eq_mul_one_add_of_photon' ρ μk L hL1
    hLo k hk N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
    (Ag A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (q * N))
    (linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k (Ag A))) (Rt θ)
    (Bf θ A) (hBf θ A) hB hE (hζ θ A hA hmean) hm (hH θ A hA hmean) (hHb θ A hA hmean) h𝒮 hS
    hρ.le hρ1 hμ (hph A hA hmean) hεB he0 he1 hε0 hε hC₀ hCK hcκ0 hcfl hs₁ hs₂
    hs₃ hh hne hcκ hCb hwt
  refine ⟨r, ?_, hr'⟩
  rw [hM1 θ A hA hmean, hr, ← hvac θ]
  ring

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_sum_norm_evalMatrix_chamberPhotonField_le` but the restriction `ρ = 1/2` (the Hölder
exponent `0 ≤ α < 1` fixed before the constants; `𝒮`, `M₀`, `c_δ` existential, here chosen after
`ρ` and `α`; the carrier's window; the smallness `ε_B ≤ c_δ` of the photon field in lattice units;
the constant `4 𝒮` for `C^F`).
**The field rows of both substitutions at `B(θ, A) = H_k^ph(A^g + c_θ) + A_χ`, at every Wilson
parameter `0 < ρ`** (QED3.tex 31a47c5 eq:interacting-global-field-rows l.17424–17431 at the
connection of eq:terminal-common-gauge l.14871–14875; the RG sections have `0 < ρ < 1`,
l.10244). GENERALISATION: every `ρ > 0`; the proof is that of the statement at `ρ = 1/2` with
`exists_sum_norm_evalMatrix_chamberPairQuotient_stepData_le` at `ρ`. At the photon field of a
real `A^g` with `|q H_k^ph A^g| ≤ L^{-k} ε_B` on every link the column sums of both substitution
matrices at `B` are at most `4 𝒮`. BINDER ORDER: `ρ`, `α`; `∃ 𝒮 ≥ 1, ∃ M₀, ∃ c_δ > 0`; then as
that statement. -/
theorem exists_sum_norm_evalMatrix_chamberPhotonField_le_wilson {ρ : ℝ} (hρ : 0 < ρ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) [NeZero N] {T : ℕ}
      [NeZero T] (hT : T = L ^ k * N), ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q : ℝ) (θ : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (Ag : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (εB : ℝ),
      (∀ l, |q * linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k Ag) l| ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * εB) → εB ≤ cδ →
      (∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N hT (Ag + fun l ↦ θ l.dir / (q * N)) + 0 +
          chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N hT (Ag + fun l ↦ θ l.dir / (q * N)) +
          0 + chamberSeamField T αχ)))
        (chamberPairQuotient L k sc q α (chamberPhotonField L k N hT
          (Ag + fun l ↦ θ l.dir / (q * N)) + 0 + chamberSeamField T αχ)) i j‖ ≤ 4 * 𝒮) ∧
      (∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N hT (Ag + fun l ↦ θ l.dir / (q * N)) + 0 +
          chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N hT (Ag + fun l ↦ θ l.dir / (q * N)) +
          0 + chamberSeamField T αχ)))
        (chamberPairQuotient L k sc q α (-(chamberPhotonField L k N hT
          (Ag + fun l ↦ θ l.dir / (q * N)) + 0 + chamberSeamField T αχ))) i j‖ ≤ 4 * 𝒮) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_sum_norm_evalMatrix_chamberPairQuotient_stepData_le (ρ := ρ) hρ hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL1 k hk N _ T _ hT μ hμ hμ1 sc K' _ hNK hdvd hodd hN3
    h4 hM q θ αχ Ag εB hph hεδ ↦ ?_⟩
  have hB : chamberPhotonField L k N hT (Ag + fun l ↦ θ l.dir / (q * N)) + 0 +
      chamberSeamField T αχ = fun l ↦ ((linkTransport ((towerSize_eq k).trans hT.symm)
        (lineLandauMinimizer L N k Ag) l + (((L : ℝ) ^ k)⁻¹ * (θ l.dir / (q * N)) +
          CubicalCochain.seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell l)) : ℝ) : ℂ) := by
    rw [chamberPhotonField_add_dirConst L k N hT Ag (fun ν ↦ θ ν / (q * N))]
    funext l
    simp only [Pi.add_apply, add_zero, chamberPhotonField, chamberSeamField]
    push_cast
    ring
  have hδ : 0 ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * εB := (abs_nonneg _).trans (hph ⟨0, 0⟩)
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hδℓ : ((L ^ k : ℕ) : ℝ)⁻¹ * εB * ((L ^ k : ℕ) : ℝ) ≤ cδ := by
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hLk.ne', one_mul]
    exact hεδ
  rw [hB]
  exact H L hL hL1 k hk N hT μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM q
    (fun ν ↦ ((L : ℝ) ^ k)⁻¹ * (θ ν / (q * N))) αχ
    (linkTransport ((towerSize_eq k).trans hT.symm) (lineLandauMinimizer L N k Ag)) _
    (fun l ↦ by ring) (fun _ _ ↦ 0) (((L ^ k : ℕ) : ℝ)⁻¹ * εB) hδ hδℓ
    (fun j x ν _ ↦ by simpa using hph ⟨x, ν⟩)

end AbelianGauge
