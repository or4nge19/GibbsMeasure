/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopLegMapDerivatives
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopTerminalInputDecay
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalInputTwistStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonCalibration
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalRemainderStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsHolderComplex

/-!
# The terminal input at the photon base of the stop

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17409–17413), `|S_*| ≤ C^F E`, at the base
`𝒜 = H_*^ph(A + c_θ) + A_χ` of the stop's field (eq:terminal-common-gauge l.14871–14875 with the
seam l.6428–6431): the photon field of a real block field `A` with `‖dA‖_∞ ≤ p` and a real
constant `c_θ`, in the weight `E = e^{-a d}` of the periodic SUP distance `d` of the unit blocks
(l.17406). The photon field of `A` is a gradient plus the photon field of the base-point gauge
`A^g = A - ∇λ₀` of its mean-free part plus a constant (`exists_lineLandauMinimizer_gradient_eq`,
`chamberPhotonField_add_dirConst`), and `|e_* H_* A^g| ≤ L^{-k} ε_B` with `ε_B ≤ e_*^{1-ε}/2`
under the fourth stop condition (`photonBound_terminalCalibConst`); the twist supply of the step
data (`exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le`) then bounds the inverse of the
fine block operator at the photon base. This is the premise of the enlargement at a real base
(`terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base`), and so of the invertibility along the
marks that the leg substitution's derivative premises need
(`referenceTail_hF_hF'_hG'_stopLegMap_of_det_ne_zero`).

* `AbelianGauge.exists_supWeight_inv_blockedOperatorC_stepTwist_le`: the twist supply in the sup
  weight at a rate `0 < a ≤ 1`.
* `AbelianGauge.exists_supWeight_inv_blockedOperatorC_chamberPhotonField_le`: the base bound at
  `H^ph(A + c) + A_χ` for every real `A` with `|curl A| ≤ t` and every constant `c`.
* `AbelianGauge.exists_terminalInput_expWeight_sum_mark_chamberPhotonField`: the enlarged inverse
  and the decays `|S_*| ≤ 2𝒮 E`, `|H_*| ≤ 3𝒮 E` along the marks on `𝔻(t_x^+)` at the photon base.
* `AbelianGauge.exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField`: `B_hF`, `B_hF'`,
  `B_hG'` of the reference frame at every field `x = (θ, A)` with `|curl A| ≤ P`.
* `AbelianGauge.exists_terminalInput_chamberPhotonField_witness`: the hypotheses together at a
  non-constant field and a nonzero probe field.
* `AbelianGauge.exists_chamberPhotonField_add_dirConst_eq_add_gradient`: the photon field of
  `A + c` is a small field plus a gradient plus a constant.
* `AbelianGauge.exists_blockMajorant_chamberPairQuotient_inv_chamberPhotonField_le`: the short-pair
  entry `|δ_{α,A} S_*| ≤ C E` at the photon base plus a complex field; `..._witness`.

## References

* QED3.tex 31a47c5: l.6428–6431, l.14838, l.14864–14877, l.17155–17158, l.17406–17422,
  l.17686–17699, l.17919–17935, l.18499–18508, l.21030–21041.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Matrix ExteriorAlgebra ChamberDirac AffineSignedPerm LatticeGauge
  LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

universe u

namespace AbelianGauge

/-- **eq:interacting-terminal-input at the twist of the step data in the sup weight** (QED3.tex
31a47c5 l.17409–17413 at `B_t = c_θ + C + A_χ`, l.14871–14875, l.14903; the weight `e^{a d}` of
the periodic SUP distance `d` of the unit blocks, the print's `E`, l.17406). WEAKER than the print,
first: as `exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le` (`a`, `𝒮`, `M₀`, `c_δ`
existential, chosen after `ρ` and before `L`; the entry `S_*` only; the carrier's window; `C` real
and within `δ ≤ c_δ L^{-k}` of a gradient on the cube neighbourhood of every cube). At the data of
that statement `F_k(B_t)` is invertible and `‖F_k(B_t)⁻¹‖_{e^{a d}} ≤ 𝒮` with `0 < a ≤ 1`.
Proof: that statement at its rate `ϑ`, the rate `a = min(ϑ/2, 1)`, and `d ≤ d₁` (the sup distance
is at most the `ℓ¹` distance), with the monotonicity of the weighted Schur norm in the weight. -/
theorem exists_supWeight_inv_blockedOperatorC_stepTwist_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ aF : ℝ, 0 < aF ∧ aF ≤ 1 ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) [NeZero N] {T : ℕ}
      [NeZero T] (hT : T = L ^ k * N), ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q : ℝ) (cθ : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (C Rt : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ),
      (∀ l, Rt l = cθ l.dir + C l +
        CubicalCochain.seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell l)) →
      ∀ (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        |q * C ⟨x, ν⟩ - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) →
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
          (chamberSitePhase L k q fun l ↦ (Rt l : ℂ))).det ∧
      (blockMajorantNorm (expWeight aF fun y y' : Fin 3 → ZMod N ↦
            (ZMod.torusSupDist y y' : ℝ))
          (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
          (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N (siteCast hT a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
            (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))⁻¹ : ℝ) ≤ 𝒮 := by
  obtain ⟨ϑ, hϑ, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_blockMajorantNorm_inv_blockedOperatorC_stepTwist_le hρ
  refine ⟨min (ϑ / 2) 1, lt_min (half_pos hϑ) one_pos, min_le_right _ _, 𝒮, h𝒮, M₀, cδ, hcδ,
    fun L _ hLo hL1 k hk N _ T _ hT μ hμ hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q cθ αχ C Rt hRt
      g δ hδ hδℓ hC ↦ ?_⟩
  have key := H L hLo hL1 k hk N hT μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM q cθ αχ C Rt hRt g δ
    hδ hδℓ hC
  refine ⟨key.1, le_trans ?_ key.2.1⟩
  have hw : ∀ y y' : Fin 3 → ZMod N, expWeight (min (ϑ / 2) 1)
      (fun y y' : Fin 3 → ZMod N ↦ (ZMod.torusSupDist y y' : ℝ)) y y' ≤
        expWeight (ϑ / 2) torusDist y y' := fun y y' ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight]
    refine Real.exp_le_exp.2 (mul_le_mul (min_le_left _ _) ?_ (Nat.cast_nonneg _)
      (half_pos hϑ).le)
    obtain ⟨ν, hν⟩ := ZMod.exists_eq_torusSupDist y y'
    rw [← hν, torusDist]
    exact Finset.single_le_sum (f := fun ν ↦ ((y ν - y' ν).valMinAbs.natAbs : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ ν)
  refine NNReal.coe_le_coe.2 ?_
  unfold blockMajorantNorm weightedSchurNorm
  exact max_le_max (weightedRowNorm_mono hw fun _ _ ↦ le_rfl)
    (weightedColNorm_mono hw fun _ _ ↦ le_rfl)

/-- **The photon field of a block field plus a constant is a small field plus a gradient plus a
constant** (QED3.tex 31a47c5 l.14864–14877: the base-point gauge `A^g = A - dλ`,
`|e_* H_k^ph A^g| ≤ η_k ε_B`, and `H_k^ph` preserves constants, l.4357). For photon constants with
the kernel clause, odd `L`, every `k`, `N`, every real block field `A` with `|curl A| ≤ t` (no mean
condition) and every constant `f`: the photon field of `A + f` is `C + ∇ψ + L^{-k} c` with a real
field `C`, `|q C| ≤ L^{-k} ε_B` on every link, `ε_B = 2 |q| C₀ N² t`, a real potential `ψ` and a
constant `c` (`c - f` the directional mean of `A`); and `ε_B ≤ e^{1-ε}/2` when `|q| t ≤ e p` and
`4 C₀ N² p ≤ e^{-ε}` (the fourth stop condition, l.14838). Proof: `A = A₀ + m` with `m` the
directional mean, `H_k A₀ = H_k A₀^g + ∇ψ` (`exists_lineLandauMinimizer_gradient_eq`),
`photonBound_terminalCalibConst` at `A₀`, `chamberPhotonField_add_dirConst`. -/
theorem exists_chamberPhotonField_add_dirConst_eq_add_gradient {CP γP : ℝ} (hCP : 0 ≤ CP)
    (hγP : 0 < γP)
    (hP : ∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
      ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
        |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
            LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
          CP * (n : ℝ)⁻¹ *
            Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    (CF γF : ℝ) {L : ℕ} [NeZero L] (hLo : Odd L) (k N : ℕ) [NeZero N] [NeZero (L ^ k * N)]
    (q t e ε p : ℝ) (ht : 0 ≤ t) (he0 : 0 < e) (hqt : |q| * t ≤ e * p)
    (hs₄ : 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * p ≤ e ^ (-ε)) (f : Fin 3 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (hA : A ∈ terminalSmall (Fin 3) N t) :
    ∃ (C : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ)
      (ψ : (Fin 3 → ZMod (L ^ k * N)) → ℝ) (c : Fin 3 → ℝ),
      chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) =
        (fun l ↦ ((C l + gradient (Pi.single · 1) ψ l + ((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) ∧
      (∀ l, |q * C l| ≤
        ((L ^ k : ℕ) : ℝ)⁻¹ * (2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * t)) ∧
      2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * t ≤ e ^ (1 - ε) / 2 := by
  obtain ⟨m, hm⟩ : ∃ m : Fin 3 → ℝ, m = dirMean A := ⟨_, rfl⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ,
      A₀ = A - fun l ↦ m l.dir := ⟨_, rfl⟩
  have hA₀s : A₀ ∈ terminalSmall (Fin 3) N t := fun pl ↦ by
    change |LatticeGauge.Abelian.curl (Pi.single · 1) A₀ pl| ≤ t
    rw [hA₀, map_sub, curl_dirConst, sub_zero]
    exact hA pl
  have hA₀m : dirMean A₀ = 0 := by
    rw [hA₀, dirMean_sub, dirMean_dirConst, ← hm, sub_self]
  obtain ⟨hph, hεB⟩ := photonBound_terminalCalibConst hCP hγP hP CF γF hLo k N
    (rfl : L ^ k * N = L ^ k * N) q t e ε p ht he0 hqt hs₄
  have hb := hph A₀ hA₀s hA₀m
  obtain ⟨ψ, hψ⟩ := exists_lineLandauMinimizer_gradient_eq (L := L) (N := N) (ι := Fin 3) k
    (basePointPotential A₀ 0)
  obtain ⟨Cg, hCg⟩ : ∃ Cg : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ,
      Cg = linkTransport ((towerSize_eq k).trans (rfl : L ^ k * N = L ^ k * N).symm)
        (lineLandauMinimizer L N k (A₀ - gradient (Pi.single · 1) (basePointPotential A₀ 0))) :=
    ⟨_, rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : (Fin 3 → ZMod (L ^ k * N)) → ℝ,
      ψ' = siteTransport ((towerSize_eq k).trans (rfl : L ^ k * N = L ^ k * N).symm) ψ :=
    ⟨_, rfl⟩
  have hH : lineLandauMinimizer L N k A₀ =
      lineLandauMinimizer L N k (A₀ - gradient (Pi.single · 1) (basePointPotential A₀ 0)) +
        gradient (Pi.single · 1) ψ := by
    rw [← hψ, ← map_add, sub_add_cancel]
  have hphot : chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) =
      fun l ↦ ((Cg l + gradient (Pi.single · 1) ψ' l +
        ((L : ℝ) ^ k)⁻¹ * (m l.dir + f l.dir) : ℝ) : ℂ) := by
    have e1 : A + (fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ f l.dir) =
        A₀ + fun l ↦ (m + f) l.dir := by
      rw [hA₀]
      funext l
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [e1, chamberPhotonField_add_dirConst]
    funext l
    simp only [chamberPhotonField, Pi.add_apply, hH, map_add, hCg, hψ', gradient_siteTransport]
    push_cast
    ring
  exact ⟨Cg, ψ', fun ν ↦ m ν + f ν, hphot, fun l ↦ by rw [hCg]; exact hb l, hεB⟩

/-- **eq:interacting-terminal-input at the photon base of the stop, in the sup weight** (QED3.tex
31a47c5 l.17409–17413 at the real base `H_*^ph(A + c) + A_χ` of `𝒲`, l.17416–17422; the gauge
and fields of eq:terminal-common-gauge l.14864–14877; the seam l.6428–6431). WEAKER than the
print, first: `a`, `𝒮`, `M₀`, `c_δ` existential as in
`exists_supWeight_inv_blockedOperatorC_stepTwist_le` (the entry `S_*` only; the carrier's window
`sc ≥ M₀ L^k`); the kernel clause of the photon constants `(C_P, γ_P)` is a hypothesis (met by
`exists_photonConstants`); the fourth stop condition `4 C₀ N² p ≤ e^{-ε}` (l.14838) with `≤`, at
`C₀ = terminalCalibConst C_P γ_P C^F γ^F` (l.21030–21041); the reading `e^{1-ε} ≤ 2 c_δ` of the
photon smallness in the carrier's window constant. GENERALISATION: every real block field `A` with
`|curl A| ≤ t` (no mean condition), every real constant `c` (the print's `c_θ = θ/(e_* ℓ_*)` and
the mean of `A`), every character `α_χ`, every charge `q` with `|q| t ≤ e p`. Conclusion: the fine
block operator at `H_k^ph(A + c) + A_χ` is invertible and the norm of its inverse in the weight
`e^{a d}` of the sup distance of the unit blocks is at most `𝒮`. Proof: `A = A₀ + m` with `m` the
directional mean; `H_k A₀ = H_k A₀^g + ∇ψ` at the base-point gauge `A₀^g = A₀ - ∇λ₀`
(`exists_lineLandauMinimizer_gradient_eq`), `|q H_k A₀^g| ≤ L^{-k} ε_B`
(`photonBound_terminalCalibConst`), so `q H^ph(A + c)` is within `L^{-k} ε_B` of the gradient of
`q ψ` on every link and the twist supply applies at `C = H_k A₀^g + ∇ψ`, `c_θ = L^{-k}(m + c)`. -/
theorem exists_supWeight_inv_blockedOperatorC_chamberPhotonField_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ aF : ℝ, 0 < aF ∧ aF ≤ 1 ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ (CF γF : ℝ) (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k →
      ∀ (N : ℕ) [NeZero N] [NeZero (L ^ k * N)], ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q t e ε p : ℝ), 0 ≤ t → 0 < e → |q| * t ≤ e * p →
      4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * p ≤ e ^ (-ε) →
      e ^ (1 - ε) ≤ 2 * cδ →
      ∀ (f : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
      ∀ A ∈ terminalSmall (Fin 3) N t,
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
            chamberSeamField (L ^ k * N) αχ))
          (chamberSitePhase L k q (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
            chamberSeamField (L ^ k * N) αχ))).det ∧
      (blockMajorantNorm (expWeight aF fun y y' : Fin 3 → ZMod N ↦
            (ZMod.torusSupDist y y' : ℝ))
          (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N (siteCast rfl a.1.1))
          (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N (siteCast rfl a.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
              chamberSeamField (L ^ k * N) αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
              chamberSeamField (L ^ k * N) αχ)))⁻¹ : ℝ) ≤ 𝒮 := by
  obtain ⟨aF, haF, haF1, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_supWeight_inv_blockedOperatorC_stepTwist_le hρ
  refine ⟨aF, haF, haF1, 𝒮, h𝒮, M₀, cδ, hcδ, fun {CP γP} hCP hγP hP CF γF L _ hLo hL1 k hk N _ _
    μ hμ hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q t e ε p ht he0 hqt hs₄ hecδ f αχ A hA ↦ ?_⟩
  obtain ⟨Cg, ψ', c, hphot, hb, hεB⟩ := exists_chamberPhotonField_add_dirConst_eq_add_gradient
    hCP hγP hP CF γF hLo k N q t e ε p ht he0 hqt hs₄ f A hA
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  obtain ⟨Rt, hRt⟩ : ∃ Rt : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ,
      Rt = fun l ↦ ((L : ℝ) ^ k)⁻¹ * c l.dir +
        (Cg + gradient (Pi.single · 1) ψ') l +
        CubicalCochain.seam (n := fun _ ↦ L ^ k * N) αχ (LatticeLink.equivCubicalCell l) :=
    ⟨_, rfl⟩
  have hδℓ : ((L ^ k : ℕ) : ℝ)⁻¹ *
      (2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * t) * ((L ^ k : ℕ) : ℝ) ≤ cδ := by
    have hεc : 2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * t ≤ cδ := by linarith
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hLk.ne', one_mul]
    exact hεc
  have hC : ∀ (x : Fin 3 → ZMod (L ^ k * N)) (ν : Fin 3),
      |q * (Cg + gradient (Pi.single · 1) ψ') ⟨x, ν⟩ -
        (q * ψ' (x + Pi.single ν 1) - q * ψ' x)| ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * (2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * t) := by
    intro x ν
    change |q * (Cg ⟨x, ν⟩ + (ψ' (x + Pi.single ν 1) - ψ' x)) -
        (q * ψ' (x + Pi.single ν 1) - q * ψ' x)| ≤ _
    rw [show q * (Cg ⟨x, ν⟩ + (ψ' (x + Pi.single ν 1) - ψ' x)) -
        (q * ψ' (x + Pi.single ν 1) - q * ψ' x) = q * Cg ⟨x, ν⟩ by ring]
    exact hb ⟨x, ν⟩
  have key := H L hLo hL1 k hk N rfl μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM q
    (fun ν ↦ ((L : ℝ) ^ k)⁻¹ * c ν) αχ (Cg + gradient (Pi.single · 1) ψ') Rt
    (fun l ↦ by rw [hRt]) (fun _ x ↦ q * ψ' x)
    (((L ^ k : ℕ) : ℝ)⁻¹ * (2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * t))
    ((abs_nonneg _).trans (hb ⟨0, 0⟩)) hδℓ (fun _ x ν _ ↦ hC x ν)
  have hR : (fun l ↦ ((Rt l : ℝ) : ℂ)) =
      chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) + chamberSeamField (L ^ k * N) αχ := by
    rw [hRt, hphot]
    funext l
    simp only [chamberSeamField, Pi.add_apply]
    push_cast
    ring
  rw [hR] at key
  exact key

/-- **The enlarged inverse and the decay of `S_*` and `H_*` along the marks at the photon base**
(QED3.tex 31a47c5 eq:interacting-enlarged-inverse l.17686–17699 at the real base
`A = H_*^ph(A' + c) + A_χ` of `𝒲`, l.17416–17422, eq:terminal-common-gauge l.14871–14875,
`A_1 = 𝒞(t) = ∑_c t_c ĉ_c`, l.17155–17158, on `𝔻(t_x^+)`, l.17919–17935; the inputs
`|S_*|, |H_*| ≤ C E` of prop:interacting-local-insertions, l.17467–17508). WEAKER than the print,
first: as `exists_supWeight_inv_blockedOperatorC_chamberPhotonField_le` (`a`, `𝒮`, `M₀`, `c_δ`
existential; the kernel clause of the photon constants a hypothesis; the fourth stop condition with
`≤`; the reading `e_*^{1-ε} ≤ 2 c_δ`; the carrier's window) and as
`terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base` (the decays at the rate `a` with the
constants `2𝒮` and `3𝒮`, not at `γ^F` with `C^F`; the stop clause a hypothesis). The charge of the
photon bound is the stop charge `e_*` in every phase (`|q| ≤ e_*`, l.14864–14877) and the curvature
bound of `A'` is `P`. For every real block field `A'` with `|curl A'| ≤ P`, every real constant
`c`, every character `α_χ` and every `t` with `|t_c| < t_x^+`: `F_k(𝒞(t) + 𝒜)` at
`𝒜 = H_k^ph(A' + c) + A_χ` is invertible, `‖F_k(𝒞(t) + 𝒜)⁻¹‖_a ≤ 2𝒮`,
`|S_*|(y, y') ≤ 2𝒮 e^{-a d(y, y')}` and `|H_*|(y, y') ≤ 3𝒮 e^{-a d(y, y')}`, `d` the sup
distance of the unit blocks. Proof: the base bound at `𝒜`
(`exists_supWeight_inv_blockedOperatorC_chamberPhotonField_le` at `t = p = P`, `e = e_*`) and the
enlargement at a real base (`terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base`). -/
theorem exists_terminalInput_expWeight_sum_mark_chamberPhotonField {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ∃ aF : ℝ, 0 < aF ∧ aF ≤ 1 ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ (CF γF : ℝ) (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k →
      ∀ (N : ℕ) [NeZero N] [NeZero (L ^ k * N)], ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q P : ℝ) (σ : Type u) [Fintype σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ) (e es h Cβ ε : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      0 ≤ P → 4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * P ≤ es ^ (-ε) →
      es ^ (1 - ε) ≤ 2 * cδ →
      ∀ (f : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
      ∀ A ∈ terminalSmall (Fin 3) N P,
      ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) + chamberSeamField (L ^ k * N) αχ)))
        (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
            chamberSeamField (L ^ k * N) αχ)))).det ∧
      (blockMajorantNorm (expWeight aF fun y y' : Fin 3 → ZMod N ↦
          (ZMod.torusSupDist y y' : ℝ))
        (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
              chamberSeamField (L ^ k * N) αχ)))
          (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
              chamberSeamField (L ^ k * N) αχ))))⁻¹ : ℝ) ≤ 2 * 𝒮 ∧
      (∀ y y', blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
              chamberSeamField (L ^ k * N) αχ)))
          (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
              chamberSeamField (L ^ k * N) αχ))))⁻¹ y y' ≤
        2 * 𝒮 * Real.exp (-(aF * (ZMod.torusSupDist y y' : ℝ)))) ∧
      ∀ y y', blockMajorant
        (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N (siteCast rfl a.1.1)) Prod.fst
        (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
              chamberSeamField (L ^ k * N) αχ)))
          (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
            (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
              chamberSeamField (L ^ k * N) αχ)))) y y' ≤
        3 * 𝒮 * Real.exp (-(aF * (ZMod.torusSupDist y y' : ℝ))) := by
  obtain ⟨aF, haF, haF1, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_supWeight_inv_blockedOperatorC_chamberPhotonField_le hρ
  refine ⟨aF, haF, haF1, 𝒮, h𝒮, M₀, cδ, hcδ, fun {CP γP} hCP hγP hP CF γF L _ hLo hL1 k hk N _ _
    μ μm hμm0 hμm hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q P σ _ ĉ e es h Cβ ε hes0 hes1 hh hCβ
    hesh hε hqe hĉ hcond hP0 hs₄ hecδ f αχ A hA t ht ↦ ?_⟩
  have hqt : |q| * P ≤ es * P := mul_le_mul_of_nonneg_right hqe hP0
  have hS := (H hCP hγP hP CF γF L hLo hL1 k hk N μ (hμm0.trans_le hμm).le hμ1 sc K' hNK hdvd
    hodd hN3 h4 hM q P es ε P hP0 hes0 hqt hs₄ hecδ f αχ A hA).2
  exact terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base hρ.le hρ1 L hLo hL1 k hk N hμm0
    hμm q _ (fun l ↦ by simp [chamberPhotonField, chamberSeamField]) ĉ hes0 hes1 hh hCβ hesh hε
    hqe hĉ haF.le haF1 h𝒮 hS hcond t ht

/-- WEAKER THAN THE PRINT, said first: as
`exists_terminalInput_expWeight_sum_mark_chamberPhotonField` (`𝒮`, `M₀`, `c_δ` existential; the
kernel clause of the photon constants a hypothesis; the fourth stop condition with `≤`; the
reading `e_*^{1-ε} ≤ 2 c_δ`; the carrier's window `sc' ≥ M₀ L^k`; the stop clause a hypothesis);
the derivative elements are given by an existence statement (`B_hF'`
ties them to the coefficientwise derivatives of the substitution).
**The derivative premises of the stop's leg substitution at every field of the stop** (QED3.tex
31a47c5 eq:interacting-tree-interaction l.18499–18508 at the base `𝒜 = H_*^ph(A + c_θ) + A_χ` of
eq:terminal-common-gauge l.14871–14875, analytic where the fine block operator is invertible,
l.17697–17699, which holds on `𝔻(t_x^+)` by eq:interacting-terminal-input and the enlarged inverse,
l.17409–17413, l.17686–17699): on the torus `(ℤ/L^k N')³`, for a set `Ω` of fields `x = (θ, A)`
with `|curl A| ≤ P` (at the reference frame `Ω_sf = [-π, π]³ × terminalSmall(p_t)`), every map
`c_θ` of the twist (at the frame `θ ↦ θ/(e_* N')`), mass `μ ≥ μ₋ > 0`, charge `q` with
`|q| ≤ e_*`, Hölder exponent `α`, character `α_χ` and window `sc`, for the substitution
`Hf x t = pairMap (ev(H_k(B), δ_{α, B})) (ev(H̄_k(B), δ_{α, -B}))` of the fine generators of the
activity legs at `B = H_k^ph(A + c_θ(θ)) + 𝒞(t) + A_χ`, under `t_x/2 < t_x^+ = e_*^{3ε}/(√h C_β)`:
there are `gF`, `GF` with the premises `B_hF`, `B_hF'`, `B_hG'` of
`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement` on `|t|_∞ ≤ t_x/2` at every
`x ∈ Ω`. Every trajectory datum (mass, charge, exponent, character, window, `e_*`, `ε`) is a
binder. Proof: `referenceTail_hF_hF'_hG'_stopLegMap_of_det_ne_zero` with its premise from the
first conjunct of `exists_terminalInput_expWeight_sum_mark_chamberPhotonField`. -/
theorem exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ (CF γF : ℝ) (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k →
      ∀ (N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T] (hT : T = L ^ k * N'),
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (sc' K' : ℕ) [NeZero K'], sc' * K' = L ^ k * N' → L ^ k ∣ sc' → Odd (sc' / L ^ k) →
      3 * sc' + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc' → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc' →
      ∀ (q α P : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (sc : ℕ)
        [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
        [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] (σ : Type u) [Fintype σ]
        [DecidableEq σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
        (e es h Cβ ε tx : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2 →
      0 ≤ P → 4 * terminalCalibConst CP γP CF γF * (N' : ℝ) ^ 2 * P ≤ es ^ (-ε) →
      es ^ (1 - ε) ≤ 2 * cδ → tx / 2 < es ^ (3 * ε) / (√h * Cβ) →
      ∀ (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
        (Ω : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ))),
      (∀ x ∈ Ω, x.2 ∈ terminalSmall (Fin 3) N' P) →
      ∀ (Hf : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → (σ → ℂ) →
          (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ (x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) (t : σ → ℂ),
        Hf x t = pairMap
        (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
          (chamberPairQuotient L k sc q α
            (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
          (chamberPairQuotient L k sc q α
            (-(chamberPhotonField L k N' hT
              (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
              ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))))) →
    ∃ (gF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ → (σ → ℂ) →
          (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
        (GF : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) → σ → σ → (σ → ℂ) →
          (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update (Function.update t c' w) c z)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          (t c)) ∧
      (∀ x ∈ Ω, ∀ c : σ, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update t c w)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i))
            j) (t c)) ∧
      ∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j,
        HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (GF x c c' t
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          (t c') := by
  obtain ⟨_aF, -, -, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_terminalInput_expWeight_sum_mark_chamberPhotonField.{u} hρ hρ1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun {CP γP} hCP hγP hP CF γF L _ hLo hL1 k hk N' _ T _ hT μ μm
    hμm0 hμm hμ1 sc' K' _ hNK hdvd hodd hN3 h4 hM q α P αχ sc _ _ σ _ _ ĉ e es h Cβ ε tx hes0 hes1
    hh hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ htxR cθ Ω hΩ Hf hHf ↦ ?_⟩
  refine referenceTail_hF_hF'_hG'_stopLegMap_of_det_ne_zero ρ μ q α L k hT αχ sc ĉ Ω
    (fun x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) ↦
      chamberPhotonField L k N' hT
        (x.2 + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir)) htxR
    (fun x hx t ht ↦ ?_) Hf hHf
  subst hT
  have key := (H hCP hγP hP CF γF L hLo hL1 k hk N' μ μm hμm0 hμm hμ1 sc' K' hNK hdvd hodd hN3 h4
    hM q P σ ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hP0 hs₄ hecδ (cθ x.1) αχ x.2
    (hΩ x hx) t ht).1.ne_zero
  have e : ∀ B : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ,
      B + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ =
        ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + (B + chamberSeamField (L ^ k * N') αχ) :=
    fun B ↦ by abel
  rw [e]
  exact key

/-- **Witness at a non-constant field and a nonzero probe field** for
`exists_terminalInput_expWeight_sum_mark_chamberPhotonField` (so also for
`exists_supWeight_inv_blockedOperatorC_chamberPhotonField_le`, whose hypotheses it instantiates,
and for `exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField`, whose hypotheses are those
of the first with `t_x/2 < t_x^+`): at `ρ = 1`, `L = 3`, `k = 1`, the window `sc = 3 W`, `K' = 4`
with the odd `W = 2 ⌈max(M₀, 5)⌉ + 1`, `N = 4 W`, `μ = μ₋ = 1`, the photon constants of
`exists_photonConstants`, `C^F = γ^F = 1`, one mark with the copy `ĉ = 1` on every link,
`e = h = 1`, `C_β = 3`, `ε = 1/2`, the stop charge `q = e_* = min(e₀, c_δ²)` (`e₀` of
`sum_mark_polydisc_hypotheses_witness`), the character `π/e_*`, the curvature bound `P = 0`, the
field `A = ∇χ` of the coordinate potential `χ(y) = val(y_0)` and the constant `c = 1`: every
hypothesis holds, `A` is not constant (`1` on the link `(0, e_0)`, `0` on `(0, e_1)`), and the fine
block operator at `𝒞(t) + H^ph(A + c) + A_χ` is invertible on the polydisc of radius
`t_x^+ = e_*^{3/2}/3`, with `t_x = e_*^{3/2}/4 > 0` and `t_x/2 < t_x^+`. LIMIT, said: the
curvature bound is `0` (a curl-free non-constant field). -/
theorem exists_terminalInput_chamberPhotonField_witness :
    ∃ (N : ℕ) (_ : NeZero N) (_ : NeZero (3 ^ 1 * N)) (q tx R : ℝ), q ≠ 0 ∧ 0 < tx ∧
      tx / 2 < R ∧ ∃ A ∈ terminalSmall (Fin 3) N 0, A ⟨0, 0⟩ ≠ A ⟨0, 1⟩ ∧
      ∀ t ∈ Set.univ.pi fun _ : Fin 1 ↦ Metric.ball (0 : ℂ) R,
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] 1 (fun x ↦ torusBlockIndex (3 ^ 1) N (siteCast rfl x))
        ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
        (linkPhaseC q (∑ c, t c •
            (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
          (chamberPhotonField 3 1 N rfl (A + fun _ ↦ (1 : ℝ)) +
            chamberSeamField (3 ^ 1 * N) fun _ ↦ Real.pi / q)))
        (chamberSitePhase 3 1 q (∑ c, t c •
            (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
          (chamberPhotonField 3 1 N rfl (A + fun _ ↦ (1 : ℝ)) +
            chamberSeamField (3 ^ 1 * N) fun _ ↦ Real.pi / q)))).det := by
  obtain ⟨_aF, -, -, 𝒮, h𝒮, M₀, cδ, hcδ, H⟩ :=
    exists_terminalInput_expWeight_sum_mark_chamberPhotonField.{0} (ρ := 1) one_pos le_rfl
  obtain ⟨CP, γP, hCP, hγP, -, hP, -⟩ := exists_photonConstants (ι := Fin 3) (θ := 0) le_rfl
    zero_lt_one 3 ⟨1, by norm_num⟩ (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3))
  have hCP0 : 0 ≤ CP := le_trans (by positivity) hCP
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈max M₀ 5⌉₊ := ⟨_, rfl⟩
  have hc5 : 5 ≤ c := by
    have h1 : (5 : ℝ) ≤ c := by rw [hc]; exact (le_max_right _ _).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hcM : M₀ ≤ c := by rw [hc]; exact (le_max_left _ _).trans (Nat.le_ceil _)
  have hN0 : NeZero ((2 * c + 1) * 4) := ⟨by omega⟩
  have hTN : NeZero (3 ^ 1 * ((2 * c + 1) * 4)) := ⟨by omega⟩
  have hK4 : NeZero (4 : ℕ) := ⟨by norm_num⟩
  have hF1 : Fact (1 < (2 * c + 1) * 4) := ⟨by omega⟩
  obtain ⟨e₀, he₀, he₀1, -, -, hcond₀, -, hĉ⟩ :=
    sum_mark_polydisc_hypotheses_witness 3 1 ((2 * c + 1) * 4) (by norm_num) (μm := 1) one_pos h𝒮
  obtain ⟨es, hes⟩ : ∃ es : ℝ, es = min e₀ (cδ ^ 2) := ⟨_, rfl⟩
  have hes0 : 0 < es := by rw [hes]; exact lt_min he₀ (pow_pos hcδ 2)
  have hes1 : es ≤ 1 := by rw [hes]; exact (min_le_left _ _).trans he₀1
  have hesh : es ≤ 1 * √1 := by rw [Real.sqrt_one, one_mul]; exact hes1
  have hqe : |es| ≤ es := (abs_of_pos hes0).le
  have hg : (0 : ℝ) ≤ 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (by norm_num)) (by positivity)
  have hcond : 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * 𝒮 ^ 2) *
      es ^ (2 * (1 / 2 : ℝ)) ≤ 1 / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hg) hcond₀
    exact Real.rpow_le_rpow hes0.le (by rw [hes]; exact min_le_left _ _) (by norm_num)
  have hs₄ : 4 * terminalCalibConst CP γP 1 1 * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 * 0 ≤
      es ^ (-(1 / 2 : ℝ)) := by
    rw [mul_zero]
    exact (Real.rpow_pos_of_pos hes0 _).le
  have hecδ : es ^ (1 - 1 / 2 : ℝ) ≤ 2 * cδ := by
    have h1 : es ^ (1 - 1 / 2 : ℝ) ≤ (cδ ^ 2) ^ (1 - 1 / 2 : ℝ) :=
      Real.rpow_le_rpow hes0.le (by rw [hes]; exact min_le_right _ _) (by norm_num)
    have h2 : (cδ ^ 2) ^ (1 - 1 / 2 : ℝ) = cδ := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hcδ.le]
    rw [h2] at h1
    linarith
  have hNK : 3 ^ 1 * (2 * c + 1) * 4 = 3 ^ 1 * ((2 * c + 1) * 4) := by ring
  have hdvd : 3 ^ 1 ∣ 3 ^ 1 * (2 * c + 1) := Dvd.intro _ rfl
  have hodd : Odd (3 ^ 1 * (2 * c + 1) / 3 ^ 1) := by
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact ⟨c, rfl⟩
  have hN3 : 3 * (3 ^ 1 * (2 * c + 1)) + 3 ^ 1 ≤ 3 ^ 1 * ((2 * c + 1) * 4) := by
    simp only [pow_one]
    omega
  have h4 : 4 * 3 ^ 1 < 3 ^ 1 * (2 * c + 1) := by
    simp only [pow_one]
    omega
  have hM : M₀ * ((3 ^ 1 : ℕ) : ℝ) ≤ ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) := by
    rw [show ((3 ^ 1 : ℕ) : ℝ) = 3 by norm_num,
      show ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) = 3 * (2 * c + 1) by push_cast; ring]
    linarith [hcM, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hCβ : (0 : ℝ) < ((3 ^ 1 : ℕ) : ℝ) := by positivity
  obtain ⟨χ, hχ⟩ : ∃ χ : (Fin 3 → ZMod ((2 * c + 1) * 4)) → ℝ, χ = fun y ↦ ((y 0).val : ℝ) :=
    ⟨_, rfl⟩
  have hA : gradient (Pi.single · 1) χ ∈ terminalSmall (Fin 3) ((2 * c + 1) * 4) 0 := fun pl ↦ by
    change |LatticeGauge.Abelian.curl (Pi.single · 1) (gradient (Pi.single · 1) χ) pl| ≤ 0
    rw [curl_gradient]
    simp
  have hne : gradient (Pi.single · 1) χ ⟨0, 0⟩ ≠ gradient (Pi.single · 1) χ ⟨0, 1⟩ := by
    simp only [gradient_apply, LatticeLink.target, hχ]
    simp [ZMod.val_one]
  have hpos : 0 < es ^ (3 * (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hes0 _
  refine ⟨(2 * c + 1) * 4, hN0, hTN, es, es ^ (3 * (1 / 2 : ℝ)) / 4,
    es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)), hes0.ne', by positivity, ?_,
    gradient (Pi.single · 1) χ, hA, hne, fun t ht ↦ ?_⟩
  · have h3 : ((3 ^ 1 : ℕ) : ℝ) = 3 := by norm_num
    rw [Real.sqrt_one, one_mul, h3]
    linarith
  · exact (H hCP0 hγP hP 1 1 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl ((2 * c + 1) * 4) 1 1
      one_pos le_rfl le_rfl (3 ^ 1 * (2 * c + 1)) 4 hNK hdvd hodd hN3 h4 hM es 0 (Fin 1)
      (fun _ _ ↦ 1) 1 es 1 ((3 ^ 1 : ℕ) : ℝ) (1 / 2) hes0 hes1 one_pos hCβ hesh (by norm_num) hqe
      hĉ hcond le_rfl hs₄ hecδ (fun _ ↦ 1) (fun _ ↦ Real.pi / es) _ hA t ht).1

/-- **eq:interacting-terminal-input, the short-pair entry `|δ_{α,A} S_*| ≤ C E`, at the photon base
of the stop plus a complex field** (QED3.tex 31a47c5 l.17394–17414, the pair bound for `d_X < 1`
localised with `E(y, y') = e^{-γ d(y, y')}`, l.17406–17407, at `B = H_*^ph(A + c) + A_χ + 𝒞`, a
point of `𝒲`, l.17416–17423, with the gauge and fields of eq:terminal-common-gauge,
l.14864–14877). WEAKER than the print, first: the Hölder exponent `0 ≤ α < 1` is fixed before the
constants; `𝒮`, `M₀`, `c_δ` and the rate `ϑ` existential (not the calibrated `C^F`, `γ^F`,
l.17382–17386); the decay constant is `𝒮 e^{3ϑ}`; the carrier's window `sc ≥ M₀ L^k`; the kernel
clause of the photon constants a hypothesis; the fourth stop condition with `≤`; the reading
`e^{1-ε} ≤ 2 c_δ`; the complex part with `|q| M L^k ≤ c_δ` (the print: `𝔦 < 1/16` on `𝒲`);
`0 ≤ μ ≤ 1`. For a Hermitian Clifford family `γ` (the barred map is the case `-γᵀ` at `-B`,
`barMeanFieldC_eq_meanFieldC`), `ρ > 0`, odd `L > 1`, `k ≥ 1`, every real block field `A` with
`|curl A| ≤ t`, every constant `f`, character `α_χ` and complex field `𝒞` with `‖𝒞‖ ≤ M`: on the
short Hölder pairs (sup distance at most `L^k`), grouped by the unit block of their first point,
against the unit blocks of the fine sites, the block majorant of `δ_{α,B} F_k(B)⁻¹` is at most
`𝒮 e^{3ϑ} e^{-ϑ d(y, y')}`, `d` the periodic sup distance of the unit blocks. Proof: the photon
field is a small field plus a gradient plus a constant
(`exists_chamberPhotonField_add_dirConst_eq_add_gradient`), so `B` is a step-data connection near a
gradient on every cube neighbourhood (`exists_abs_mul_stepTwist_sub_gradient_le`) plus `𝒞`; the
weighted rows of `exists_sum_norm_chamberPairQuotient_meanFieldC_window_add_le_and_inv`; blocking
contracts distances (`mul_torusDist_torusBlockIndex_le`) and the sup distance is at most the `ℓ¹`
distance (`blockMajorant_le_of_sum_mul_le`). -/
theorem exists_blockMajorant_chamberPairQuotient_inv_chamberPhotonField_le
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ρ : ℝ} (hρ : 0 < ρ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧ ∃ ϑ : ℝ, 0 < ϑ ∧
      ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ (CF γF : ℝ) (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k →
      ∀ (N : ℕ) [NeZero N] [NeZero (L ^ k * N)], ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q t e ε p : ℝ), 0 ≤ t → 0 < e → |q| * t ≤ e * p →
      4 * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * p ≤ e ^ (-ε) →
      e ^ (1 - ε) ≤ 2 * cδ →
      ∀ (f : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
      ∀ A ∈ terminalSmall (Fin 3) N t,
      ∀ (𝒞 : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) (M : ℝ), (∀ l, ‖𝒞 l‖ ≤ M) →
      |q| * M * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      ∀ y y' : Fin 3 → ZMod N, blockMajorant
        (fun x : {x : HolderPair (L ^ k * N) sc × (Fin 2 ⊕ Fin 2) //
          ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k} ↦ torusBlockIndex (L ^ k) N x.1.1.1.1.1)
        (fun a : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (L ^ k) N a.1.1)
        ((chamberPairQuotient L k sc q α
            (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
              chamberSeamField (L ^ k * N) αχ + 𝒞) *
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
              chamberSeamField (L ^ k * N) αχ + 𝒞))
            (chamberSitePhase L k q (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
              chamberSeamField (L ^ k * N) αχ + 𝒞)))⁻¹).submatrix Subtype.val id) y y' ≤
        𝒮 * Real.exp (3 * ϑ) * Real.exp (-(ϑ * (ZMod.torusSupDist y y' : ℝ))) := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, ϑ, hϑ, H⟩ :=
    exists_sum_norm_chamberPairQuotient_meanFieldC_window_add_le_and_inv hγ hγγ hρ hα0 hα1
  refine ⟨𝒮, h𝒮, M₀, cδ, hcδ, ϑ, hϑ, fun {CP γP} hCP hγP hP CF γF L _ hLo hL1 k hk N _ _ μ hμ
    hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q t e ε p ht he0 hqt hs₄ hecδ f αχ A hA 𝒞 M h𝒞 h𝔦 y
    y' ↦ ?_⟩
  obtain ⟨Cg, ψ, c, hphot, hb, hεB⟩ := exists_chamberPhotonField_add_dirConst_eq_add_gradient
    hCP hγP hP CF γF hLo k N q t e ε p ht he0 hqt hs₄ f A hA
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hK : 3 < K' := by
    by_contra hK
    have h1 : sc * K' ≤ sc * 3 := Nat.mul_le_mul le_rfl (not_lt.1 hK)
    have h2 : L ^ k * N ≤ sc * 3 := by rw [← hNK]; exact h1
    have h3 : 0 < L ^ k := pow_pos (NeZero.pos L) k
    omega
  obtain ⟨Rt, hRt⟩ : ∃ Rt : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ,
      Rt = fun l ↦ ((L : ℝ) ^ k)⁻¹ * c l.dir + (Cg + gradient (Pi.single · 1) ψ) l +
        CubicalCochain.seam (n := fun _ ↦ L ^ k * N) αχ (LatticeLink.equivCubicalCell l) :=
    ⟨_, rfl⟩
  have hC : ∀ (j : Fin 3 → ZMod K') (x : Fin 3 → ZMod (L ^ k * N)) (ν : Fin 3),
      x ∈ cubeSites sc K' (cubeNeighbours j) →
      |q * (Cg + gradient (Pi.single · 1) ψ) ⟨x, ν⟩ -
        (q * ψ (x + Pi.single ν 1) - q * ψ x)| ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * (2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * t) := by
    intro j x ν _
    change |q * (Cg ⟨x, ν⟩ + (ψ (x + Pi.single ν 1) - ψ x)) -
        (q * ψ (x + Pi.single ν 1) - q * ψ x)| ≤ _
    rw [show q * (Cg ⟨x, ν⟩ + (ψ (x + Pi.single ν 1) - ψ x)) -
        (q * ψ (x + Pi.single ν 1) - q * ψ x) = q * Cg ⟨x, ν⟩ by ring]
    exact hb ⟨x, ν⟩
  obtain ⟨g, hg⟩ := exists_abs_mul_stepTwist_sub_gradient_le hNK hK q
    (fun ν ↦ ((L : ℝ) ^ k)⁻¹ * c ν) αχ (Cg + gradient (Pi.single · 1) ψ) Rt
    (fun l ↦ by rw [hRt]) (fun _ x ↦ q * ψ x) hC
  have hδℓ : ((L ^ k : ℕ) : ℝ)⁻¹ *
      (2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * t) * ((L ^ k : ℕ) : ℝ) ≤ cδ := by
    have hεc : 2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * t ≤ cδ := by linarith
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hLk.ne', one_mul]
    exact hεc
  have hB : (fun l ↦ ((Rt l : ℝ) : ℂ) + 𝒞 l) =
      chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) + chamberSeamField (L ^ k * N) αχ +
        𝒞 := by
    rw [hRt, hphot]
    funext l
    simp only [chamberSeamField, Pi.add_apply]
    push_cast
    ring
  have hrow : ∀ x : {x : HolderPair (L ^ k * N) sc × (Fin 2 ⊕ Fin 2) //
      ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k},
      ∑ j, Real.exp (ϑ / ((L ^ k : ℕ) : ℝ) * torusDist x.1.1.1.1.1 j.1.1) *
        ‖(chamberPairQuotient L k sc q α
            (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
              chamberSeamField (L ^ k * N) αχ + 𝒞) *
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
              chamberSeamField (L ^ k * N) αχ + 𝒞))
            (chamberSitePhase L k q (chamberPhotonField L k N rfl (A + fun l ↦ f l.dir) +
              chamberSeamField (L ^ k * N) αχ + 𝒞)))⁻¹).submatrix Subtype.val id x j‖ ≤ 𝒮 :=
      fun x ↦ by
    have h := (H L hLo hL1 k hk N μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM q Rt g
      (((L ^ k : ℕ) : ℝ)⁻¹ * (2 * |q| * terminalCalibConst CP γP CF γF * (N : ℝ) ^ 2 * t))
      ((abs_nonneg _).trans (hb ⟨0, 0⟩)) hδℓ hg 𝒞 M h𝒞 h𝔦 x.1 x.2).2
    rw [hB] at h
    exact h
  refine (blockMajorant_le_of_sum_mul_le
    (w := fun (a : {x : HolderPair (L ^ k * N) sc × (Fin 2 ⊕ Fin 2) //
        ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k})
      (b : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ↦
        Real.exp (ϑ / ((L ^ k : ℕ) : ℝ) * torusDist a.1.1.1.1.1 b.1.1))
    (Real.exp_pos (ϑ * ((ZMod.torusSupDist y y' : ℝ) - 3))) (zero_le_one.trans h𝒮)
    (fun _ _ ↦ (Real.exp_pos _).le) (fun a b ha hb ↦ ?_) hrow).trans (le_of_eq ?_)
  · have h1 := mul_torusDist_torusBlockIndex_le (n := L ^ k) (N := N) a.1.1.1.1.1 b.1.1
    rw [ha, hb] at h1
    have h2 : (ZMod.torusSupDist y y' : ℝ) ≤ torusDist y y' := by
      obtain ⟨ν, hν⟩ := ZMod.exists_eq_torusSupDist y y'
      rw [← hν, torusDist]
      exact Finset.single_le_sum (f := fun ν ↦ ((y ν - y' ν).valMinAbs.natAbs : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ ν)
    have hc3 : ((Fintype.card (Fin 3) : ℕ) : ℝ) = 3 := by simp
    rw [hc3] at h1
    have h4 : ((L ^ k : ℕ) : ℝ) * ((ZMod.torusSupDist y y' : ℝ) - 3) ≤
        torusDist a.1.1.1.1.1 b.1.1 := by
      nlinarith [h1, h2, hLk]
    refine Real.exp_le_exp.2 ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hLk]
    calc ϑ * ((ZMod.torusSupDist y y' : ℝ) - 3) * ((L ^ k : ℕ) : ℝ)
        = ϑ * (((L ^ k : ℕ) : ℝ) * ((ZMod.torusSupDist y y' : ℝ) - 3)) := by ring
      _ ≤ ϑ * torusDist a.1.1.1.1.1 b.1.1 := mul_le_mul_of_nonneg_left h4 hϑ.le
  · rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-- **Witness at a non-constant field and a nonzero complex field** for
`exists_blockMajorant_chamberPairQuotient_inv_chamberPhotonField_le`: at the chamber family
`γ = chamberGamma`, `ρ = 1`, `α = 1/2`, `L = 3`, `k = 1`, the window `sc = 3 W`, `K' = 4` with the
odd `W = 2 ⌈max(M₀, 5)⌉ + 1`, `N = 4 W`, `μ = 1`, the photon constants of `exists_photonConstants`,
`C^F = γ^F = 1`, the charge `q = e = min(1, c_δ²)`, `ε = 1/2`, the curvature bound `t = p = 0`, the
field `A = ∇χ` of the coordinate potential `χ(y) = val(y_0)` (not constant), the constant `c = 1`,
the character `π/q` and the nonzero constant complex field `𝒞 = c_δ/(3 q)` (so `|q| M L^k = c_δ`):
every hypothesis holds and the localised short-pair bound holds there. LIMIT, said: the curvature
bound is `0` (a curl-free non-constant field). -/
theorem exists_blockMajorant_chamberPairQuotient_inv_chamberPhotonField_witness :
    ∃ (N : ℕ) (_ : NeZero N) (_ : NeZero (3 ^ 1 * N)) (sc : ℕ) (q : ℝ), q ≠ 0 ∧
      ∃ A ∈ terminalSmall (Fin 3) N 0, A ⟨0, 0⟩ ≠ A ⟨0, 1⟩ ∧
      ∃ 𝒞 : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) → ℂ, 𝒞 ≠ 0 ∧
      ∃ 𝒮 ϑ : ℝ, 0 < ϑ ∧ ∀ y y' : Fin 3 → ZMod N, blockMajorant
        (fun x : {x : HolderPair (3 ^ 1 * N) sc × (Fin 2 ⊕ Fin 2) //
          ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ 3 ^ 1} ↦ torusBlockIndex (3 ^ 1) N x.1.1.1.1.1)
        (fun a : ((Fin 3 → ZMod (3 ^ 1 * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          torusBlockIndex (3 ^ 1) N a.1.1)
        ((chamberPairQuotient 3 1 sc q (1 / 2)
            (chamberPhotonField 3 1 N rfl (A + fun _ ↦ (1 : ℝ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q) + 𝒞) *
          (blockedOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * N)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (torusBlockIndex (3 ^ 1) N) ((3 ^ 1 : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N rfl (A + fun _ ↦ (1 : ℝ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q) + 𝒞))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N rfl (A + fun _ ↦ (1 : ℝ)) +
              chamberSeamField (3 ^ 1 * N) (fun _ ↦ Real.pi / q) + 𝒞)))⁻¹).submatrix
          Subtype.val id) y y' ≤
        𝒮 * Real.exp (3 * ϑ) * Real.exp (-(ϑ * (ZMod.torusSupDist y y' : ℝ))) := by
  have hcl : ∀ μ ν, chamberGamma μ * chamberGamma ν + chamberGamma ν * chamberGamma μ =
      if μ = ν then 2 else 0 := fromBlocks_neg_anticomm pauli_mul_add_pauli_mul
  obtain ⟨𝒮, -, M₀, cδ, hcδ, ϑ, hϑ, H⟩ :=
    exists_blockMajorant_chamberPairQuotient_inv_chamberPhotonField_le isHermitian_chamberGamma
      hcl one_pos (α := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨CP, γP, hCP, hγP, -, hP, -⟩ := exists_photonConstants (ι := Fin 3) (θ := 0) le_rfl
    zero_lt_one 3 ⟨1, by norm_num⟩ (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3))
  have hCP0 : 0 ≤ CP := le_trans (by positivity) hCP
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈max M₀ 5⌉₊ := ⟨_, rfl⟩
  have hc5 : 5 ≤ c := by
    have h1 : (5 : ℝ) ≤ c := by rw [hc]; exact (le_max_right _ _).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hcM : M₀ ≤ c := by rw [hc]; exact (le_max_left _ _).trans (Nat.le_ceil _)
  have hN0 : NeZero ((2 * c + 1) * 4) := ⟨by omega⟩
  have hTN : NeZero (3 ^ 1 * ((2 * c + 1) * 4)) := ⟨by omega⟩
  have hK4 : NeZero (4 : ℕ) := ⟨by norm_num⟩
  have hF1 : Fact (1 < (2 * c + 1) * 4) := ⟨by omega⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min 1 (cδ ^ 2) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact lt_min one_pos (pow_pos hcδ 2)
  have hecδ : e ^ (1 - 1 / 2 : ℝ) ≤ 2 * cδ := by
    have h1 : e ^ (1 - 1 / 2 : ℝ) ≤ (cδ ^ 2) ^ (1 - 1 / 2 : ℝ) :=
      Real.rpow_le_rpow he0.le (by rw [he]; exact min_le_right _ _) (by norm_num)
    have h2 : (cδ ^ 2) ^ (1 - 1 / 2 : ℝ) = cδ := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hcδ.le]
    rw [h2] at h1
    linarith
  have hs₄ : 4 * terminalCalibConst CP γP 1 1 * (((2 * c + 1) * 4 : ℕ) : ℝ) ^ 2 * 0 ≤
      e ^ (-(1 / 2 : ℝ)) := by
    rw [mul_zero]
    exact (Real.rpow_pos_of_pos he0 _).le
  have hNK : 3 ^ 1 * (2 * c + 1) * 4 = 3 ^ 1 * ((2 * c + 1) * 4) := by ring
  have hdvd : 3 ^ 1 ∣ 3 ^ 1 * (2 * c + 1) := Dvd.intro _ rfl
  have hodd : Odd (3 ^ 1 * (2 * c + 1) / 3 ^ 1) := by
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact ⟨c, rfl⟩
  have hN3 : 3 * (3 ^ 1 * (2 * c + 1)) + 3 ^ 1 ≤ 3 ^ 1 * ((2 * c + 1) * 4) := by
    simp only [pow_one]
    omega
  have h4 : 4 * 3 ^ 1 < 3 ^ 1 * (2 * c + 1) := by
    simp only [pow_one]
    omega
  have hM : M₀ * ((3 ^ 1 : ℕ) : ℝ) ≤ ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) := by
    rw [show ((3 ^ 1 : ℕ) : ℝ) = 3 by norm_num,
      show ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) = 3 * (2 * c + 1) by push_cast; ring]
    linarith [hcM, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  obtain ⟨χ, hχ⟩ : ∃ χ : (Fin 3 → ZMod ((2 * c + 1) * 4)) → ℝ, χ = fun y ↦ ((y 0).val : ℝ) :=
    ⟨_, rfl⟩
  have hA : gradient (Pi.single · 1) χ ∈ terminalSmall (Fin 3) ((2 * c + 1) * 4) 0 := fun pl ↦ by
    change |LatticeGauge.Abelian.curl (Pi.single · 1) (gradient (Pi.single · 1) χ) pl| ≤ 0
    rw [curl_gradient]
    simp
  have hne : gradient (Pi.single · 1) χ ⟨0, 0⟩ ≠ gradient (Pi.single · 1) χ ⟨0, 1⟩ := by
    simp only [gradient_apply, LatticeLink.target, hχ]
    simp [ZMod.val_one]
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = cδ / (e * 3) := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hMd]; positivity
  have h𝒞 : ∀ l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * ((2 * c + 1) * 4))) (Fin 3),
      ‖(fun _ ↦ ((M : ℝ) : ℂ)) l‖ ≤ M := fun l ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg hMpos.le]
  have h𝔦 : |e| * M * ((3 ^ 1 : ℕ) : ℝ) ≤ cδ := by
    refine le_of_eq ?_
    have he' : e ≠ 0 := he0.ne'
    rw [abs_of_pos he0, hMd, show ((3 ^ 1 : ℕ) : ℝ) = 3 by norm_num]
    field_simp
  have h𝒞0 : (fun _ ↦ ((M : ℝ) : ℂ) :
      LatticeLink (Fin 3 → ZMod (3 ^ 1 * ((2 * c + 1) * 4))) (Fin 3) → ℂ) ≠ 0 := fun h ↦ by
    have h' := congrFun h ⟨0, 0⟩
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at h'
    exact hMpos.ne' h'
  exact ⟨(2 * c + 1) * 4, hN0, hTN, 3 ^ 1 * (2 * c + 1), e, he0.ne', gradient (Pi.single · 1) χ,
    hA, hne, fun _ ↦ ((M : ℝ) : ℂ), h𝒞0, 𝒮, ϑ, hϑ, fun y y' ↦ H hCP0 hγP hP 1 1 3 ⟨1, by norm_num⟩
      (by norm_num) 1 le_rfl ((2 * c + 1) * 4) 1 zero_le_one le_rfl (3 ^ 1 * (2 * c + 1)) 4 hNK
      hdvd hodd hN3 h4 hM e 0 e (1 / 2) 0 le_rfl he0 (by simp) hs₄ hecδ (fun _ ↦ 1)
      (fun _ ↦ Real.pi / e) _ hA (fun _ ↦ ((M : ℝ) : ℂ)) M h𝒞 h𝔦 y y'⟩

end AbelianGauge

/-- info:
'AbelianGauge.exists_supWeight_inv_blockedOperatorC_stepTwist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_supWeight_inv_blockedOperatorC_stepTwist_le

/-- info:
'AbelianGauge.exists_chamberPhotonField_add_dirConst_eq_add_gradient'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chamberPhotonField_add_dirConst_eq_add_gradient

/-- info:
'AbelianGauge.exists_supWeight_inv_blockedOperatorC_chamberPhotonField_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_supWeight_inv_blockedOperatorC_chamberPhotonField_le

/-- info:
'AbelianGauge.exists_terminalInput_expWeight_sum_mark_chamberPhotonField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_terminalInput_expWeight_sum_mark_chamberPhotonField

/-- info:
'AbelianGauge.exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField

/-- info:
'AbelianGauge.exists_terminalInput_chamberPhotonField_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_terminalInput_chamberPhotonField_witness

/-- info:
'AbelianGauge.exists_blockMajorant_chamberPairQuotient_inv_chamberPhotonField_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_blockMajorant_chamberPairQuotient_inv_chamberPhotonField_le

/-- info:
'AbelianGauge.exists_blockMajorant_chamberPairQuotient_inv_chamberPhotonField_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_blockMajorant_chamberPairQuotient_inv_chamberPhotonField_witness
