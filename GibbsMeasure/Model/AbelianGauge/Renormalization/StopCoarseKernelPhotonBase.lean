/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopCoarseKernelCommonPair
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopTerminalInputPhotonBase

/-!
# The coarse kernel of the stop at the photon base: one pair of constants

QED3.tex 31a47c5 l.17382–17384 (one pair `(C^F, γ^F)`), eq:interacting-terminal-input
l.17409–17413 at the base `𝒜 = H_*^ph(A + c) + A_χ` of every field of the stop (l.17416–17422,
eq:terminal-common-gauge l.14871–14875), eq:interacting-coarse-first and eq:interacting-coarse-mixed
l.17471–17488, the quadratic term l.18626–18628. The estimates of the coarse kernel of the stop are
the reductions on the base bound at a real base (`..._of_base` in `StopCoarseKernelRows`,
`StopCoarseKernelColumns`, `StopCoarseKernelQuadratic`, `StopCoarseKernelMixed`); at the photon base
the base bound is `exists_supWeight_inv_blockedOperatorC_chamberPhotonField_le` (rate `a`, constant
`𝒮`), and each statement is weaker at a smaller rate and a larger constant. So, with the photon
base's window constant `M₀` and photon smallness constant `c_δ` fixed first, for every large `C^F`
and then every small `γ^F > 0`, at ONE pair (`𝒮 = C^F (24/γ^F)³`): the terminal input, the
quadratic term in the frame's text, the kernel rows, columns
and mixed derivative at the photon base of every field `x = (θ, A)`, the frame's tree constants at
`(3𝒮, γ^F/2)`, and the derivative premises `B_hF`, `B_hF'`, `B_hG'` of
`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField`.

* `AbelianGauge.eventually_photonBase_stopCoarseKernel_treeConstants`: the merged statement.
* `AbelianGauge.eventually_photonBase_stopCoarseKernel_treeConstants_witness`: all its hypotheses
  together at a non-constant field, a nonzero probe field and one common pair.

## References

* QED3.tex 31a47c5: l.14871–14875, l.17382–17384, l.17409–17422, l.17431–17434, l.17471–17488,
  l.17686–17699, l.17919–17935, l.18499–18508, l.18626–18628.
-/

@[expose] public section

noncomputable section

open Finset Filter Matrix ExteriorAlgebra ChamberDirac AffineSignedPerm LatticeGauge
  LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Topology

universe u

namespace AbelianGauge

/-- **The terminal input at the photon base in the frame's order of the field, a REDUCTION on the
base bound** (QED3.tex 31a47c5 eq:interacting-enlarged-inverse l.17686–17699 at `B = H_k^ph(A + c)
+ 𝒞(t) + A_χ`, eq:terminal-common-gauge l.14871–14875, l.17416–17422). PREMISE, named first:
`‖F_k(𝒜)⁻¹‖_a ≤ 𝒮` at `𝒜 = H_k^ph(A + c) + A_χ` in the weight `e^{a d}`. The case `A₀ = 𝒜` of
`terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base`, the field written `H_k^ph(A + c) + 𝒞(t)
+ A_χ` as in `exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField`. WEAKER THAN THE PRINT
as that statement (the decays at the rate `a` with `2𝒮`, `3𝒮`). -/
theorem terminalInput_expWeight_photonBase_sum_mark_of_le {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ μm : ℝ} (hμm0 : 0 < μm)
    (hμm : μm ≤ μ) (q : ℝ) (A : LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) (f : Fin 3 → ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
    {e es h Cβ ε a 𝒮 : ℝ} (hes0 : 0 < es) (hes1 : es ≤ 1) (hh : 0 < h) (hCβ : 0 < Cβ)
    (hesh : es ≤ e * √h) (hε : 0 ≤ ε) (hqe : |q| ≤ es)
    (hĉ : ∀ (t : σ → ℂ) l,
      ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (expWeight a fun y y' : Fin 3 → ZMod N' ↦
        (ZMod.torusSupDist y y' : ℝ))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberPhotonField L k N' rfl
            (A + fun l ↦ f l.dir) +
          chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
          chamberSeamField (L ^ k * N') αχ)))⁻¹ : ℝ) ≤ 𝒮)
    (hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2)
    (t : σ → ℂ)
    (ht : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ))) :
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) + ∑ c, t c • (fun l ↦
          (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) + ∑ c, t c •
          (fun l ↦ (ĉ c l : ℂ)) +
        chamberSeamField (L ^ k * N') αχ))).det ∧
    (blockMajorantNorm (expWeight (a) fun y y' : Fin 3 → ZMod N' ↦
        (ZMod.torusSupDist y y' : ℝ))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) + ∑ c, t c • (fun l ↦
            (ĉ c l : ℂ)) +
          chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) + ∑ c, t c •
            (fun l ↦ (ĉ c l : ℂ)) +
          chamberSeamField (L ^ k * N') αχ)))⁻¹ : ℝ) ≤
      2 * 𝒮 ∧
    (∀ y y', blockMajorant
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) + ∑ c, t c • (fun l ↦
            (ĉ c l : ℂ)) +
          chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) + ∑ c, t c •
            (fun l ↦ (ĉ c l : ℂ)) +
          chamberSeamField (L ^ k * N') αχ)))⁻¹ y y' ≤
      2 * 𝒮 * Real.exp (-(a * (ZMod.torusSupDist y y' : ℝ)))) ∧
    ∀ y y', blockMajorant
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1)) Prod.fst
      (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) + ∑ c, t c • (fun l ↦
            (ĉ c l : ℂ)) +
          chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) + ∑ c, t c •
            (fun l ↦ (ĉ c l : ℂ)) +
          chamberSeamField (L ^ k * N') αχ))) y y' ≤
      3 * 𝒮 * Real.exp (-(a * (ZMod.torusSupDist y y' : ℝ))) := by
  have e : ∀ S : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ,
      chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) + S + chamberSeamField (L ^ k * N') αχ =
        S + (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
          chamberSeamField (L ^ k * N') αχ) := fun S ↦ by abel
  simp only [e]
  exact terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base
    hρ hρ1 L hLo hL k hk N' hμm0 hμm q
    _ (fun l ↦ by simp [chamberPhotonField, chamberSeamField])
    ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ ha ha1 h𝒮 hS hcond t ht

/-- **The premise `hQ` of the frame at the photon base, a REDUCTION on the base bound** (QED3.tex
31a47c5, the first line of eq:interacting-differentiated-norms, l.18626–18628, at `K(t) = D_*(B(t))
- D_*(𝒜)`, `B(t) = H_k^ph(A + c) + 𝒞(t) + A_χ`). PREMISE, named first: the base bound at `𝒜` as in
`terminalInput_expWeight_photonBase_sum_mark_of_le`. WEAKER THAN THE PRINT, said first: as
`treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le_of_base` (`C_K ≥ 1328 𝒮²`). In the frame's
text: for `t_x < t_x^+`, `h_G ≥ 0`, `0 ≤ ϑ₀ ≤ a`, `C_K ≥ 1328 𝒮²` and `2 ε_V ≤ 3ε`, at every `|t|_∞
≤ t_x`, `ρ_G(∑_{j, j'} K̂(t)(j, j') ι_j ι_{j'}; w_{ϑ₀}) ≤ 4 h_G² C_K e_*^{2 ε_V}` in the standard
basis of the coarse generators. -/
theorem treeRootNorm_barredRows_coarseOperatorC_photonBase_sum_mark_sub_le {ρ : ℝ}
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ μm : ℝ} (hμm0 : 0 < μm)
    (hμm : μm ≤ μ) (q : ℝ) (A : LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) (f : Fin 3 → ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
    {e es h Cβ ε a 𝒮 : ℝ} (hes0 : 0 < es) (hes1 : es ≤ 1) (hh : 0 < h) (hCβ : 0 < Cβ)
    (hesh : es ≤ e * √h) (hε : 0 ≤ ε) (hqe : |q| ≤ es)
    (hĉ : ∀ (t : σ → ℂ) l,
      ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (expWeight a fun y y' : Fin 3 → ZMod N' ↦
        (ZMod.torusSupDist y y' : ℝ))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberPhotonField L k N' rfl
            (A + fun l ↦ f l.dir) +
          chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
          chamberSeamField (L ^ k * N') αχ)))⁻¹ : ℝ) ≤ 𝒮)
    (hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2)
    (tx : ℝ) (htx : tx < es ^ (3 * ε) / (√h * Cβ)) {hG ϑ₀ CK εV : ℝ} (hhG : 0 ≤ hG)
    (hϑ : 0 ≤ ϑ₀) (hϑγ : ϑ₀ ≤ a) (hCK : 1328 * 𝒮 ^ 2 ≤ CK) (hεV : 2 * εV ≤ 3 * ε) :
    ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
      ExteriorAlgebra.treeRootNorm
        (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) hG
        (ExteriorAlgebra.diamWeight ϑ₀
          fun j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
            ZMod.torusSupDist (ofLex j).1.1 (ofLex j').1.1)
        (∑ j, ∑ j', (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
          (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) + ∑ c, t c •
                (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
                ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ)) -
          coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
                chamberSeamField (L ^ k * N') αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
                chamberSeamField (L ^ k * N') αχ)))
            (ofLex j).1 (ofLex j').1 else 0) •
          (ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
            ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (((Fin 3 →
                ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) ≤
      4 * hG ^ 2 * CK * es ^ (2 * εV) := by
  have e : ∀ S : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ,
      chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) + S + chamberSeamField (L ^ k * N') αχ =
        S + (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
          chamberSeamField (L ^ k * N') αχ) := fun S ↦ by abel
  intro t ht
  simp only [e]
  refine (treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le_of_base
    hρ hρ1 L hLo hL k hk N' hμm0 hμm q
    _ (fun l ↦ by simp [chamberPhotonField, chamberSeamField])
    ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ ha ha1 h𝒮 hS hcond t
    (Set.mem_univ_pi.2 fun b ↦ mem_ball_zero_iff.2 ((ht b).trans_lt htx)) _ _ hhG hϑ
    hϑγ).trans ?_
  have hCK0 : 0 ≤ CK := (by positivity : (0 : ℝ) ≤ 1328 * 𝒮 ^ 2).trans hCK
  exact mul_le_mul (mul_le_mul_of_nonneg_left hCK (by positivity))
    (Real.rpow_le_rpow_of_exponent_ge hes0 hes1 hεV) (Real.rpow_nonneg hes0.le _)
    (mul_nonneg (by positivity) hCK0)

/-- **The rows and the columns of the first coarse derivative at the photon base, a REDUCTION on
the base bounds** (QED3.tex 31a47c5 eq:interacting-coarse-first l.17471–17474 with l.17361–17364,
at `K(t) = D_*(B(t)) - D₀`, `B(t) = H_k^ph(A + c) + 𝒞(t) + A_χ`). PREMISES, named first: the base
bounds at `𝒜 = H_k^ph(A + c) + A_χ` and at the reversed base `H_k^ph(-A - c) + A_{-χ} = -𝒜`. The
case `A₀ = 𝒜`, `A₀' = -𝒜` of
`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le_of_base`, the field in the
frame's order; WEAKER THAN THE PRINT as that statement. -/
theorem exists_hasDerivAt_barredRows_coarseOperatorC_photonBase_sum_mark_and_rows_cols_le {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ μm : ℝ} (hμm0 : 0 < μm)
    (hμm : μm ≤ μ) (q : ℝ) (A : LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) (f : Fin 3 → ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
    {e es h Cβ ε a 𝒮 : ℝ} (hes0 : 0 < es) (hes1 : es ≤ 1) (hh : 0 < h) (hCβ : 0 < Cβ)
    (hesh : es ≤ e * √h) (hε : 0 ≤ ε) (hqe : |q| ≤ es)
    (hĉ : ∀ (t : σ → ℂ) l,
      ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (expWeight a fun y y' : Fin 3 → ZMod N' ↦
        (ZMod.torusSupDist y y' : ℝ))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberPhotonField L k N' rfl
            (A + fun l ↦ f l.dir) +
          chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
          chamberSeamField (L ^ k * N') αχ)))⁻¹ : ℝ) ≤ 𝒮)
    (hS' : (blockMajorantNorm (expWeight a fun y y' : Fin 3 → ZMod N' ↦
        (ZMod.torusSupDist y y' : ℝ))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberPhotonField L k N' rfl
            (-A + fun l ↦ (-f) l.dir) +
          chamberSeamField (L ^ k * N') (-αχ)))
        (chamberSitePhase L k q (chamberPhotonField L k N' rfl (-A + fun l ↦ (-f) l.dir) +
          chamberSeamField (L ^ k * N') (-αχ))))⁻¹ : ℝ) ≤ 𝒮)
    (hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2)
    (t : σ → ℂ)
    (ht : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)))
    (c : σ) (Mc : ℝ) (hMc : ∀ l, |ĉ c l| ≤ Mc) (P : Finset (Fin 3 → ZMod N'))
    (hP : ∀ l, ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P ∧
      torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P)
    (D₀ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ) :
      ∃ K₁ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
                  ∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) +
                      chamberSeamField (L ^ k * N') αχ))
              (chamberSitePhase L k q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
                  ∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) +
                chamberSeamField (L ^ k * N') αχ)) - D₀)
              (ofLex j).1 (ofLex j').1 else 0)
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0)
          (t c)) ∧
        (∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * 𝒮) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) * ∑ z ∈ P,
            Real.exp (-(a * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
              Real.exp (-(a * (ZMod.torusSupDist z y' : ℝ)))) ∧
        ∀ (j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y : Fin 3 → ZMod N'),
          ∑ j ∈ univ.filter
              (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * 𝒮) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) * ∑ z ∈ P,
            Real.exp (-(a * (ZMod.torusSupDist y z : ℝ))) *
              Real.exp (-(a * (ZMod.torusSupDist z (ofLex j').1.1 : ℝ))) := by
  have e : ∀ S : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ,
      chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) + S + chamberSeamField (L ^ k * N') αχ =
        S + (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
          chamberSeamField (L ^ k * N') αχ) := fun S ↦ by abel
  have e1 : (-A + fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ (-f) l.dir) =
      -(A + fun l ↦ f l.dir) := by
    funext l
    simp only [Pi.add_apply, Pi.neg_apply, neg_add]
  have hp : chamberPhotonField L k N' rfl (-A + fun l ↦ (-f) l.dir) =
      -chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) := by
    rw [e1]
    funext l
    simp only [chamberPhotonField, map_neg, Pi.neg_apply, Complex.ofReal_neg]
  have hs : chamberSeamField (L ^ k * N') (-αχ) = -chamberSeamField (L ^ k * N') αχ := by
    funext l
    simp only [chamberSeamField, map_neg, Pi.neg_apply, Complex.ofReal_neg]
  have hneg : chamberPhotonField L k N' rfl (-A + fun l ↦ (-f) l.dir) +
      chamberSeamField (L ^ k * N') (-αχ) =
      -(chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
        chamberSeamField (L ^ k * N') αχ) := by
    rw [hp, hs, neg_add]
  simp only [e]
  exact exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le_of_base hρ hρ1 L hLo
    hL k hk N' hμm0 hμm q
    _ (fun l ↦ by simp [chamberPhotonField, chamberSeamField])
    _ (fun l ↦ by simp [chamberPhotonField, chamberSeamField])
    (by rw [hneg, linkPhaseC_neg]) (by rw [hneg, chamberSitePhase_neg]) ĉ hes0 hes1 hh hCβ
    hesh hε hqe hĉ ha ha1 h𝒮 hS hS' hcond t ht c Mc hMc P hP D₀

/-- **The mixed coarse derivative at the photon base and its row chain, a REDUCTION on the base
bound** (QED3.tex 31a47c5 eq:interacting-coarse-mixed l.17479–17488, at `K(t) = D_*(B(t)) - D₀`,
`B(t) = H_k^ph(A + c) + 𝒞(t) + A_χ`). PREMISE, named first: the base bound at `𝒜 = H_k^ph(A + c) +
A_χ`. The case `A₀ = 𝒜` of
`exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base`, the field in the
frame's order; WEAKER THAN THE PRINT as that statement. -/
theorem exists_hasDerivAt_deriv_barredRows_coarseOperatorC_photonBase_sum_mark_and_rows_le {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ μm : ℝ} (hμm0 : 0 < μm)
    (hμm : μm ≤ μ) (q : ℝ) (A : LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) (f : Fin 3 → ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
    {e es h Cβ ε a 𝒮 : ℝ} (hes0 : 0 < es) (hes1 : es ≤ 1) (hh : 0 < h) (hCβ : 0 < Cβ)
    (hesh : es ≤ e * √h) (hε : 0 ≤ ε) (hqe : |q| ≤ es)
    (hĉ : ∀ (t : σ → ℂ) l,
      ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (expWeight a fun y y' : Fin 3 → ZMod N' ↦
        (ZMod.torusSupDist y y' : ℝ))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberPhotonField L k N' rfl
            (A + fun l ↦ f l.dir) +
          chamberSeamField (L ^ k * N') αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
          chamberSeamField (L ^ k * N') αχ)))⁻¹ : ℝ) ≤ 𝒮)
    (hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2)
    (t : σ → ℂ)
    (ht : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)))
    (c c' : σ) (hcc' : c ≠ c') (Mc Mc' : ℝ) (hMc : ∀ l, |ĉ c l| ≤ Mc)
    (hMc' : ∀ l, |ĉ c' l| ≤ Mc') (P P' : Finset (Fin 3 → ZMod N')) (hPP' : Disjoint P P')
    (hP : ∀ l, ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P ∧
      torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P)
    (hP' : ∀ l, ĉ c' l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P' ∧
      torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P')
    (M : ℝ) (hM : 1 ≤ M)
    (D₀ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ) :
      ∃ K₂ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          deriv (fun z ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
                  ∑ c'', Function.update (Function.update t c' w) c z c'' •
                  (fun l ↦ (ĉ c'' l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
              (chamberSitePhase L k q (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
                  ∑ c'', Function.update (Function.update t c' w) c z c'' •
                  (fun l ↦ (ĉ c'' l : ℂ)) + chamberSeamField (L ^ k * N') αχ)) -
              D₀) (ofLex j).1 (ofLex j').1 else 0) (t c))
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0)
          (t c')) ∧
        ∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          (203 * M * (3 * 𝒮) ^ 2) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) *
            ((L : ℝ) ^ k * |q| * Mc') * ∑ z ∈ P, ∑ z' ∈ P',
            (Real.exp (-(a * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
                Real.exp (-(a * (ZMod.torusSupDist z z' : ℝ))) *
                Real.exp (-(a * (ZMod.torusSupDist z' y' : ℝ))) +
              Real.exp (-(a * (ZMod.torusSupDist (ofLex j).1.1 z' : ℝ))) *
                Real.exp (-(a * (ZMod.torusSupDist z' z : ℝ))) *
                Real.exp (-(a * (ZMod.torusSupDist z y' : ℝ)))) := by
  have e : ∀ S : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ,
      chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) + S + chamberSeamField (L ^ k * N') αχ =
        S + (chamberPhotonField L k N' rfl (A + fun l ↦ f l.dir) +
          chamberSeamField (L ^ k * N') αχ) := fun S ↦ by abel
  simp only [e]
  exact exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base
    hρ hρ1 L hLo hL k hk N' hμm0 hμm q
    _ (fun l ↦ by simp [chamberPhotonField, chamberSeamField])
    ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ ha ha1 h𝒮 hS hcond
    t ht c c' hcc' Mc Mc' hMc hMc' P P' hPP' hP hP' M hM D₀

/-- WEAKER THAN THE PRINT, said first: as the four statements at a real base and
`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField` (the constants are not the
calibrated `C^F ≥ 608 e max(1, b) a'` of l.17382–17384; the decays `e^{-(γ^F/2) d}` with `2𝒮`,
`3𝒮`, `C_K' = 1328 𝒮²` and `C_H = 203 M (3𝒮)²`; `ε_c = L^k |q| M_c`; the sets `P_c` hypotheses on
the copies; the kernel clause of the photon constants a hypothesis; the fourth stop condition with
`≤`; the reading `e_*^{1-ε} ≤ 2 c_δ`; the carrier's window `sc ≥ M₀ L^k`).
**One pair `(C^F, γ^F)` for the terminal input and the coarse kernel of the stop at the photon base
of every field** (QED3.tex 31a47c5 l.17382–17384, l.17409–17422, l.17471–17488, l.18499–18508,
l.18626–18628, at `𝒜_x = H_k^ph(A + c_θ(θ)) + A_χ` for `x = (θ, A)`, eq:terminal-common-gauge
l.14871–14875): for `0 < ρ ≤ 1` there are `M₀` and `c_δ > 0` such that for every large enough `C^F`
and then every small enough `γ^F > 0`: `1 ≤ C^F`, `0 < γ^F ≤ 1`, `1 ≤ 𝒮 = C^F (24/γ^F)³` and, at
this one pair, on the torus `(ℤ/L^k N')³`, for every set `Ω` of fields with `|curl A| ≤ p_t`, every
map `c_θ`, character `α_χ` and radius `t_x < t_x^+`, with `B_x(t) = 𝒜_x + 𝒞(t)`, `𝒞(t) = ∑_c t_c
ĉ_c`: (I) at every `x ∈ Ω` and `t` with `|t_c| < t_x^+` the terminal input (`F_k(B_x(t))`
invertible, `‖F_k⁻¹‖_{γ^F/2} ≤ 2𝒮`, `|S_*| ≤ 2𝒮 E`, `|H_*| ≤ 3𝒮 E`, `E = e^{-(γ^F/2) d}`); (Q) the
premise `hQ` in the frame's text at every `x ∈ Ω` and `|t|_∞ ≤ t_x`, for `h_G ≥ 0`, `0 ≤ ϑ₀ ≤
γ^F/2`, `C_K ≥ 1328 𝒮²` and `2 ε_V ≤ 3ε`; (R) the rows and columns of the first coarse derivative
(`hK`, `hrow₁`, `hcol₁` at `C₁ = 226 (3𝒮)²`) and (M) the mixed derivative (`hdA₁`, `hrow₂` at `C_H
= 203 M (3𝒮)²`) of `D_*(B_x(t)) - D₀` at every `x ∈ Ω` and `|t_c| < t_x^+`; (V) at the frame's
reading `(C^F, γ^F) := (3𝒮, γ^F/2)` the comparison `1328 𝒮² ≤ C_K` and the conditions of
`treeConstants_conditions`; (VI) the premises `B_hF`, `B_hF'`, `B_hG'` of
`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField` with its smallness read at `𝒮` and
its window and photon constants `M₀`, `c_δ`. PROOF: the base bound at `𝒜_x` and at the reversed
base `-𝒜_x` (`exists_supWeight_inv_blockedOperatorC_chamberPhotonField_le` at `A, c, α_χ` and at
`-A, -c, -α_χ`) in the weight `e^{a d}`, weakened to `e^{(γ^F/2) d}` for `γ^F ≤ 2a` and to the
constant `𝒮` for `C^F` at least its constant; the reductions at a real base
(`terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base`,
`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_cols_le_of_base`,
`treeRootNorm_barredRows_coarseOperatorC_sum_mark_sub_le_of_base`,
`exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base`); (V) from
`eventually_seamTerminalInput_stopCoarseKernel_treeConstants`; (VI) from
`exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField` by monotonicity in its constants
(`M₀` the larger window constant, `c_δ` the smaller). REGIME-DEPENDENT HYPOTHESES (ruling 454):
the carrier's window (`sc K' = L^k N'`, `L^k ∣ sc`, `sc/L^k` odd, `3 sc + L^k ≤ L^k N'`,
`4 L^k < sc`, `M₀ L^k ≤ sc`: `stopCoarseWindow_of_le` at `sc = L^k L^m`, `K' = L s`, and
`eventually_le_natCast_pow`); the stop mass window `0 < μ_m ≤ μ ≤ 1` (`stopMass_le_one`,
`inv_pow_three_le_stopMass` of QED-REF r23); the charge ceilings `2 g (1328 𝒮²) e_*^{2ε} ≤ 1/2`
and `e_*^{1-ε} ≤ 2 c_δ` (`eventually_stopCharge_ceilings`) and `|q| ≤ e_* ≤ e √h`
(`stopCharge_le_mul_sqrt` of QED-REF r23); the fourth stop condition `4 C₀ N'² p_t ≤ e_*^{-ε}`
(TerminalStopConditions, at the frame's identification `N = N'` and a choice of `(C_c, γ_c)`, owed
to the join); `t_x < t_x^+` (`markRadius_lt_markRadiusPlus`); the probe bound `L^k |𝒞| ≤ |t| C_β/e`
(ProbeComplexMarks); the hypothesis `Disjoint P P'` of (M) at `P = Q_c`, `P' = Q_c'`
(`disjoint_of_le_torusSupDist` under the frame's `B_hsepQ` with `6M + 8 ≤ d_sep`); the kernel
clause of the photon constants (`exists_photonConstants`). The corollaries are in
StopCoarseKernelPhotonBaseRegime. -/
theorem eventually_photonBase_stopCoarseKernel_treeConstants {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ∃ M₀ cδ : ℝ, 0 < cδ ∧
    ∀ᶠ CF in (Filter.atTop : Filter ℝ), ∀ᶠ γF in 𝓝[>] (0 : ℝ),
      1 ≤ CF ∧ 0 < γF ∧ γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      (∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ (Cc γc : ℝ) (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k →
      ∀ (N' : ℕ) [NeZero N'] {T : ℕ} [NeZero T] (hT : T = L ^ k * N'),
      ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q pt : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (σ : Type u) [Fintype σ]
        [DecidableEq σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) (e es h Cβ ε tx : ℝ),
      0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) *
        es ^ (2 * ε) ≤ 1 / 2 →
      0 ≤ pt → 4 * terminalCalibConst CP γP Cc γc * (N' : ℝ) ^ 2 * pt ≤ es ^ (-ε) →
      es ^ (1 - ε) ≤ 2 * cδ → tx < es ^ (3 * ε) / (√h * Cβ) →
      ∀ (cθ : (Fin 3 → ℝ) → Fin 3 → ℝ)
        (Ω : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ))),
      (∀ x ∈ Ω, x.2 ∈ terminalSmall (Fin 3) N' pt) →
      (∀ x ∈ Ω, ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
        IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC q (chamberPhotonField L k N' hT (x.2 + fun l : LatticeLink (Fin 3 →
          ZMod N') (Fin 3) ↦ cθ x.1 l.dir) + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
        chamberSeamField T αχ))
      (chamberSitePhase L k q (chamberPhotonField L k N' hT (x.2 + fun l : LatticeLink (Fin 3 →
          ZMod N') (Fin 3) ↦ cθ x.1 l.dir) + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
        chamberSeamField T αχ))).det ∧
    (blockMajorantNorm (expWeight (γF / 2) fun y y' : Fin 3 → ZMod N' ↦
        (ZMod.torusSupDist y y' : ℝ))
      (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast hT a.1.1))
      (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast hT a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N' hT (x.2 + fun l : LatticeLink (Fin 3 →
            ZMod N') (Fin 3) ↦ cθ x.1 l.dir) + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N' hT (x.2 + fun l : LatticeLink (Fin 3 →
            ZMod N') (Fin 3) ↦ cθ x.1 l.dir) + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          chamberSeamField T αχ)))⁻¹ : ℝ) ≤
      2 * responseScaleConst CF γF ∧
    (∀ y y', blockMajorant
      (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast hT a.1.1))
      (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast hT a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N' hT (x.2 + fun l : LatticeLink (Fin 3 →
            ZMod N') (Fin 3) ↦ cθ x.1 l.dir) + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N' hT (x.2 + fun l : LatticeLink (Fin 3 →
            ZMod N') (Fin 3) ↦ cθ x.1 l.dir) + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          chamberSeamField T αχ)))⁻¹ y y' ≤
      2 * responseScaleConst CF γF * Real.exp (-(γF / 2 * (ZMod.torusSupDist y y' : ℝ)))) ∧
    ∀ y y', blockMajorant
      (fun a : ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast hT a.1.1)) Prod.fst
      (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberPhotonField L k N' hT (x.2 + fun l : LatticeLink (Fin 3 →
            ZMod N') (Fin 3) ↦ cθ x.1 l.dir) + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N' hT (x.2 + fun l : LatticeLink (Fin 3 →
            ZMod N') (Fin 3) ↦ cθ x.1 l.dir) + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          chamberSeamField T αχ))) y y' ≤
      3 * responseScaleConst CF γF * Real.exp (-(γF / 2 * (ZMod.torusSupDist y y' : ℝ)))) ∧
      (∀ [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] (hG ϑ₀ CK εV : ℝ),
        0 ≤ hG → 0 ≤ ϑ₀ → ϑ₀ ≤ γF / 2 → 1328 * responseScaleConst CF γF ^ 2 ≤ CK →
        2 * εV ≤ 3 * ε → ∀ x ∈ Ω, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
      ExteriorAlgebra.treeRootNorm
        (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) hG
        (ExteriorAlgebra.diamWeight ϑ₀
          fun j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
            ZMod.torusSupDist (ofLex j).1.1 (ofLex j').1.1)
        (∑ j, ∑ j', (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
          (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' hT (x.2 + fun l : LatticeLink (Fin 3 →
                ZMod N') (Fin 3) ↦ cθ x.1 l.dir) + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
                    chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' hT (x.2 +
                fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) + ∑ c, t c •
                    (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)) -
          coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' hT (x.2 + fun l : LatticeLink (Fin 3 →
                ZMod N') (Fin 3) ↦ cθ x.1 l.dir) + chamberSeamField T αχ))
            (chamberSitePhase L k q (chamberPhotonField L k N' hT (x.2 +
                fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                    chamberSeamField T αχ)))
            (ofLex j).1 (ofLex j').1 else 0) •
          (ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
            ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (((Fin 3 →
                ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) ≤
      4 * hG ^ 2 * CK * es ^ (2 * εV)) ∧
      (∀ x ∈ Ω, ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
        ∀ (c : σ) (Mc : ℝ), (∀ l, |ĉ c l| ≤ Mc) → ∀ P : Finset (Fin 3 → ZMod N'),
        (∀ l, ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast hT l.site) ∈ P ∧
          torusBlockIndex (L ^ k) N' (siteCast hT (l.site + Pi.single l.dir 1)) ∈ P) →
        ∀ D₀ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2))
          ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
      ∃ K₁ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (chamberPhotonField L k N' hT (x.2 + fun l : LatticeLink (Fin 3 →
                  ZMod N') (Fin 3) ↦ cθ x.1 l.dir) + ∑ c', Function.update t c w c' • (fun l ↦
                      (ĉ c' l : ℂ)) + chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberPhotonField L k N' hT (x.2 +
                  fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                      ∑ c', Function.update t c w c' • (fun l ↦ (ĉ c' l : ℂ)) +
                chamberSeamField T αχ)) - D₀)
              (ofLex j).1 (ofLex j').1 else 0)
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0)
          (t c)) ∧
        (∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * responseScaleConst CF γF) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) * ∑ z ∈ P,
            Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
              Real.exp (-(γF / 2 * (ZMod.torusSupDist z y' : ℝ)))) ∧
        ∀ (j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y : Fin 3 → ZMod N'),
          ∑ j ∈ univ.filter
              (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₁ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          226 * (3 * responseScaleConst CF γF) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) * ∑ z ∈ P,
            Real.exp (-(γF / 2 * (ZMod.torusSupDist y z : ℝ))) *
              Real.exp (-(γF / 2 * (ZMod.torusSupDist z (ofLex j').1.1 : ℝ)))) ∧
      (∀ x ∈ Ω, ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
        ∀ (c c' : σ), c ≠ c' → ∀ (Mc Mc' : ℝ), (∀ l, |ĉ c l| ≤ Mc) → (∀ l, |ĉ c' l| ≤ Mc') →
        ∀ P P' : Finset (Fin 3 → ZMod N'), Disjoint P P' →
        (∀ l, ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast hT l.site) ∈ P ∧
          torusBlockIndex (L ^ k) N' (siteCast hT (l.site + Pi.single l.dir 1)) ∈ P) →
        (∀ l, ĉ c' l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast hT l.site) ∈ P' ∧
          torusBlockIndex (L ^ k) N' (siteCast hT (l.site + Pi.single l.dir 1)) ∈ P') →
        ∀ M : ℝ, 1 ≤ M →
        ∀ D₀ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2))
          ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
      ∃ K₂ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          deriv (fun z ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (chamberPhotonField L k N' hT (x.2 + fun l : LatticeLink (Fin 3 →
                  ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                      ∑ c'', Function.update (Function.update t c' w) c z c'' •
                  (fun l ↦ (ĉ c'' l : ℂ)) + chamberSeamField T αχ))
              (chamberSitePhase L k q (chamberPhotonField L k N' hT (x.2 +
                  fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ cθ x.1 l.dir) +
                      ∑ c'', Function.update (Function.update t c' w) c z c'' •
                  (fun l ↦ (ĉ c'' l : ℂ)) + chamberSeamField T αχ)) -
              D₀) (ofLex j).1 (ofLex j').1 else 0) (t c))
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0)
          (t c')) ∧
        ∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          (203 * M * (3 * responseScaleConst CF γF) ^ 2) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) *
            ((L : ℝ) ^ k * |q| * Mc') * ∑ z ∈ P, ∑ z' ∈ P',
            (Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z z' : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z' y' : ℝ))) +
              Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z' : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z' z : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z y' : ℝ)))))) ∧
      (∀ {L : ℕ}, 1 < L → ∀ {m : ℕ}, 1 ≤ m →
        let CF' : ℝ := 3 * responseScaleConst CF γF
        let γF' : ℝ := γF / 2
        let M : ℝ := ((L ^ m : ℕ) : ℝ)
        let sF : ℝ := (24 / γF') ^ 3
        let hLc : ℝ := 6 * responseScaleConst CF' γF'
        let CH : ℝ := legDerivConst M CF'
        let CK : ℝ := 226 * responseScaleConst CF' γF' ^ 2
        let C₁ : ℝ := 226 * CF' ^ 2
        let bm : ℝ := 1 - (L : ℝ)⁻¹
        let μm : ℝ := (L : ℝ)⁻¹ ^ 3
        let hG : ℝ := 1 + √(bm⁻¹ + μm⁻¹)
        let θCT : ℝ := μm / (12 * Real.exp 1)
        let ϑ₀ : ℝ := min (θCT / 2) (min (γF' / 8) (1 / M))
        let αG : ℝ := 2 * bm⁻¹ + 4 * Real.exp 1 * μm⁻¹ * (24 / θCT) ^ 3
        1328 * responseScaleConst CF γF ^ 2 ≤ CK ∧ 0 ≤ αG ∧ 0 < ϑ₀ ∧ 0 ≤ insertionConst CH γF' ∧
          ϑ₀ * M ≤ 2 ∧ 1 ≤ hLc ∧ 1 ≤ hG ∧ 1 ≤ Polymer.count₀ ∧ ϑ₀ ≤ γF' / 8 ∧ ϑ₀ * M ≤ 1 ∧
          0 ≤ CK ∧ CK ≤ CH * sF ^ 2 ∧ 2 ≤ CH ∧ 0 ≤ C₁ ∧ C₁ * sF ^ 2 ≤ CK) ∧
      (∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
      ∀ (Cc γc : ℝ) (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k →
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
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) * es ^ (2 *
          ε) ≤ 1 / 2 →
      0 ≤ P → 4 * terminalCalibConst CP γP Cc γc * (N' : ℝ) ^ 2 * P ≤ es ^ (-ε) →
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
          (t c')) := by
  obtain ⟨aF, haF, -, 𝒮₁, -, M₁, c₁, hc₁, H₁⟩ :=
    exists_supWeight_inv_blockedOperatorC_chamberPhotonField_le hρ
  obtain ⟨𝒮₂, h𝒮₂, M₂, c₂, hc₂, H₂⟩ :=
    exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField.{u} hρ hρ1
  refine ⟨max M₁ M₂, min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [eventually_seamTerminalInput_stopCoarseKernel_treeConstants.{u} hρ hρ1,
    Filter.eventually_ge_atTop (max 𝒮₁ 𝒮₂)] with CF hseam hCF
  filter_upwards [hseam, Ioc_mem_nhdsGT (lt_min (mul_pos two_pos haF) one_pos)] with γF hs hγ
  obtain ⟨h1, hγ0, hγ1, hres, -, -, -, -, hv⟩ := hs
  have hγa : γF / 2 ≤ aF := by
    have h := (le_min_iff.1 hγ.2).1
    linarith
  have hresp : CF ≤ responseScaleConst CF γF := by
    unfold responseScaleConst
    exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ ((one_le_div hγ0).2 (by linarith)))
  have hS₁ : 𝒮₁ ≤ responseScaleConst CF γF := ((le_max_left _ _).trans hCF).trans hresp
  have hS₂ : 𝒮₂ ≤ responseScaleConst CF γF := ((le_max_right _ _).trans hCF).trans hresp
  have hS₂0 : 0 ≤ 𝒮₂ := zero_le_one.trans h𝒮₂
  have hsmall : ∀ {L : ℕ} {μm es ε S₀ : ℝ}, 1 < L → 0 < μm → 0 < es →
      S₀ ≤ responseScaleConst CF γF → 0 ≤ S₀ →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) *
        es ^ (2 * ε) ≤ 1 / 2 →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * S₀ ^ 2) * es ^ (2 * ε) ≤ 1 / 2 := by
    intro L μm es ε S₀ hL hμm hes hS₀S hS₀ h
    refine le_trans ?_ h
    have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
    have hb : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
    have hA : 0 ≤ 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) :=
      mul_nonneg (by norm_num) (add_nonneg (inv_pos.2 hb).le (div_pos (by norm_num) hμm).le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hS₀ hS₀S 2) (by norm_num)) hA) (Real.rpow_nonneg hes.le _)
  refine ⟨h1, hγ0, hγ1, hres, ?_, hv, ?_⟩
  · intro CP γP hCP hγP hKer Cc γc L _ hLo hL k hk N' _ T _ hT μ μm hμm0 hμm hμ1 sc K' _ hNK hdvd
      hodd hN3 h4 hM q pt αχ σ _ _ ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ hcond hpt hs₄
      hecδ htx cθ Ω hΩ
    subst hT
    have hqt : |q| * pt ≤ es * pt := mul_le_mul_of_nonneg_right hqe hpt
    have hMw : M₁ * ((L ^ k : ℕ) : ℝ) ≤ sc :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)).trans hM
    have hc1 : es ^ (1 - ε) ≤ 2 * c₁ :=
      hecδ.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
    have hw : ∀ y y' : Fin 3 → ZMod N',
        expWeight (γF / 2) (fun y y' : Fin 3 → ZMod N' ↦ (ZMod.torusSupDist y y' : ℝ)) y y' ≤
          expWeight aF (fun y y' : Fin 3 → ZMod N' ↦ (ZMod.torusSupDist y y' : ℝ)) y y' :=
      fun y y' ↦ by
        rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight]
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hγa (Nat.cast_nonneg _))
    have hmono : ∀ Mx : Matrix
        (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
        (((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ,
        (blockMajorantNorm (expWeight (γF / 2)
          fun y y' : Fin 3 → ZMod N' ↦ (ZMod.torusSupDist y y' : ℝ))
          (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
          (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1)) Mx : ℝ) ≤
        blockMajorantNorm (expWeight aF fun y y' : Fin 3 → ZMod N' ↦ (ZMod.torusSupDist y y' : ℝ))
          (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
          (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1)) Mx := fun Mx ↦ by
      refine NNReal.coe_le_coe.2 ?_
      unfold blockMajorantNorm weightedSchurNorm
      exact max_le_max (weightedRowNorm_mono hw fun _ _ ↦ le_rfl)
        (weightedColNorm_mono hw fun _ _ ↦ le_rfl)
    have hS : ∀ x ∈ Ω, (blockMajorantNorm (expWeight (γF / 2)
          fun y y' : Fin 3 → ZMod N' ↦ (ZMod.torusSupDist y y' : ℝ))
          (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
          (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast rfl y))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' rfl (x.2 + fun l ↦ cθ x.1 l.dir) +
              chamberSeamField (L ^ k * N') αχ))
            (chamberSitePhase L k q
              (chamberPhotonField L k N' rfl (x.2 + fun l ↦ cθ x.1 l.dir) +
               chamberSeamField (L ^ k * N') αχ)))⁻¹ : ℝ) ≤
          responseScaleConst CF γF := fun x hx ↦
      (hmono _).trans ((H₁ hCP hγP hKer Cc γc L hLo hL k hk N' μ (hμm0.trans_le hμm).le hμ1 sc K'
        hNK hdvd hodd hN3 h4 hMw q pt es ε pt hpt hes0 hqt hs₄ hc1 (cθ x.1) αχ x.2
        (hΩ x hx)).2.trans hS₁)
    have hS' : ∀ x ∈ Ω, (blockMajorantNorm (expWeight (γF / 2)
          fun y y' : Fin 3 → ZMod N' ↦ (ZMod.torusSupDist y y' : ℝ))
          (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
          (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
            torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
          (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast rfl y))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberPhotonField L k N' rfl (-x.2 + fun l ↦ (-cθ x.1) l.dir) +
              chamberSeamField (L ^ k * N') (-αχ)))
            (chamberSitePhase L k q
              (chamberPhotonField L k N' rfl (-x.2 + fun l ↦ (-cθ x.1) l.dir) +
               chamberSeamField (L ^ k * N') (-αχ))))⁻¹ : ℝ) ≤
          responseScaleConst CF γF := fun x hx ↦ by
      have hA' : -x.2 ∈ terminalSmall (Fin 3) N' pt := fun p ↦ by
        change |LatticeGauge.Abelian.curl (Pi.single · 1) (-x.2) p| ≤ pt
        rw [map_neg, Pi.neg_apply, abs_neg]
        exact hΩ x hx p
      exact (hmono _).trans ((H₁ hCP hγP hKer Cc γc L hLo hL k hk N' μ (hμm0.trans_le hμm).le hμ1
        sc K' hNK hdvd hodd hN3 h4 hMw q pt es ε pt hpt hes0 hqt hs₄ hc1 (-cθ x.1) (-αχ) (-x.2)
        hA').2.trans hS₁)
    have ha : 0 ≤ γF / 2 := (half_pos hγ0).le
    have ha1 : γF / 2 ≤ 1 := by linarith
    refine ⟨fun x hx t ht ↦ ?_, fun hG ϑ₀ CK εV hhG hϑ hϑγ hCK hεV x hx ↦ ?_,
      fun x hx t ht c Mc hMc P hP D₀ ↦ ?_,
      fun x hx t ht c c' hcc' Mc Mc' hMc hMc' P P' hPP' hP hP' M hM D₀ ↦ ?_⟩
    · exact terminalInput_expWeight_photonBase_sum_mark_of_le hρ.le hρ1 L hLo hL k hk N' hμm0 hμm
        q x.2 (cθ x.1) αχ ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ ha ha1 hres (hS x hx) hcond t ht
    · exact treeRootNorm_barredRows_coarseOperatorC_photonBase_sum_mark_sub_le hρ.le hρ1 L hLo hL k
        hk N' hμm0 hμm q x.2 (cθ x.1) αχ ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ ha ha1 hres (hS x hx)
        hcond tx htx hhG hϑ hϑγ hCK hεV
    · exact exists_hasDerivAt_barredRows_coarseOperatorC_photonBase_sum_mark_and_rows_cols_le hρ.le
        hρ1 L hLo hL k hk N' hμm0 hμm q x.2 (cθ x.1) αχ ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ ha ha1
        hres (hS x hx) (hS' x hx) hcond t ht c Mc hMc P hP D₀
    · exact exists_hasDerivAt_deriv_barredRows_coarseOperatorC_photonBase_sum_mark_and_rows_le hρ.le
        hρ1 L hLo hL k hk N' hμm0 hμm q x.2 (cθ x.1) αχ ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ ha ha1
        hres (hS x hx) hcond t ht c c' hcc' Mc Mc' hMc hMc' P P' hPP' hP hP' M hM D₀
  · intro CP γP hCP hγP hKer Cc γc L _ hLo hL1 k hk N' _ T _ hT μ μm hμm0 hμm hμ1 sc' K' _ hNK hdvd
      hodd hN3 h4 hM q α P αχ sc _ _ σ _ _ ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ hcond
      hP0 hs₄ hecδ htxR cθ Ω hΩ Hf hHf
    exact H₂ hCP hγP hKer Cc γc L hLo hL1 k hk N' hT μ μm hμm0 hμm hμ1 sc' K' hNK hdvd hodd hN3 h4
      ((mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)).trans hM) q α P αχ sc σ
      ĉ e es h Cβ ε tx hes0 hes1 hh hCβ hesh hε hqe hĉ (hsmall hL1 hμm0 hes0 hS₂ hS₂0 hcond)
      hP0 hs₄ (hecδ.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))) htxR cθ Ω
      hΩ Hf hHf

/-- **Witness at a non-constant curl-free field, one mark and one common pair** for
`eventually_photonBase_stopCoarseKernel_treeConstants` (corrected by ruling 468: ONE mark, so the
inner hypotheses `c ≠ c'`, `Disjoint P P'` of (R) and (M) are not exercised; the curvature bound
`p_t = 0`, so the fourth stop condition holds because its left side is `0`; the base `∇χ` is a
gradient, gauge-trivial; block (VI) is not instantiated; the witness at a positive curvature
bound and two marks with disjoint supports is
`eventually_photonBase_stopCoarseKernel_treeConstants_witness_two_marks`, and the hypotheses of
block (VI)'s source are instantiated by `exists_terminalInput_chamberPhotonField_witness`): at
`ρ = 1` there is ONE pair `(C^F, γ^F)` of the eventual statement at
which, at `L = 3`, `k = 1`, the window `sc = 3 W`, `K' = 4` with the odd `W = 2 ⌈max(M₀, 5)⌉ + 1`,
`N = 4 W`, `μ = μ₋ = 1`, the photon constants of `exists_photonConstants`, `C_c = γ_c = 1`, one
mark with the copy `ĉ = 1` on every link, `e = h = 1`, `C_β = 3`, `ε = 1/2`, the stop charge `q =
e_* = min(e₀, c_δ²)` (`e₀` of `sum_mark_polydisc_hypotheses_witness` at `𝒮 = C^F (24/γ^F)³`), the
character `π/e_*`, the curvature bound `0`, the radius `t_x = e_*^{3/2}/4 < t_x^+`, the map `c_θ =
1`, `Ω = {(0, ∇χ)}` for the coordinate potential `χ(y) = val(y_0)`, `h_G = 1`, `ϑ₀ = 0`, `C_K =
1328 𝒮²` and `ε_V = 1/2`, every hypothesis of the merged statement and of its quadratic row holds,
the field `∇χ` is not constant, and the quadratic row `hQ` holds at every `|t|_∞ ≤ t_x` for every
order of the coarse generators. The base bounds of the four reductions at the photon base are
supplied inside the merged statement at this instance. LIMIT, said: the curvature bound is `0` (a
curl-free non-constant field). -/
theorem eventually_photonBase_stopCoarseKernel_treeConstants_witness :
    ∃ (CF γF : ℝ) (N : ℕ) (_ : NeZero N) (_ : NeZero (3 ^ 1 * N)) (q tx : ℝ), q ≠ 0 ∧ 0 < tx ∧
      ∃ A ∈ terminalSmall (Fin 3) N 0, A ⟨0, 0⟩ ≠ A ⟨0, 1⟩ ∧
      ∀ [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))],
      ∀ t : Fin 1 → ℂ, (∀ b, ‖t b‖ ≤ tx) →
      ExteriorAlgebra.treeRootNorm
        (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1
        (ExteriorAlgebra.diamWeight 0
          fun j j' : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
            ZMod.torusSupDist (ofLex j).1.1 (ofLex j').1.1)
        (∑ j, ∑ j', (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
          (coarseOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * N)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun x ↦ torusBlockIndex (3 ^ 1) N (siteCast rfl x))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N rfl (A + fun _ ↦ (1 : ℝ)) + ∑ c, t c •
                (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ ((1 : ℝ) : ℂ)) +
                    chamberSeamField (3 ^ 1 * N) fun _ ↦ Real.pi / q))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N rfl (A + fun _ ↦ (1 : ℝ)) +
                ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦
                    ((1 : ℝ) : ℂ)) + chamberSeamField (3 ^ 1 * N) fun _ ↦ Real.pi / q)) -
          coarseOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * N)) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] 1 (fun x ↦ torusBlockIndex (3 ^ 1) N (siteCast rfl x))
            ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
            (linkPhaseC q (chamberPhotonField 3 1 N rfl (A + fun _ ↦ (1 : ℝ)) +
                chamberSeamField (3 ^ 1 * N) fun _ ↦ Real.pi / q))
            (chamberSitePhase 3 1 q (chamberPhotonField 3 1 N rfl (A + fun _ ↦ (1 : ℝ)) +
                chamberSeamField (3 ^ 1 * N) fun _ ↦ Real.pi / q)))
            (ofLex j).1 (ofLex j').1 else 0) •
          (ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j) *
            ExteriorAlgebra.ι ℂ (Pi.basisFun ℂ (((Fin 3 →
                ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) j'))) ≤
      4 * 1 ^ 2 * (1328 * responseScaleConst CF γF ^ 2) * q ^ (2 * (1 / 2 : ℝ)) := by
  obtain ⟨M₀, cδ, hcδ, H⟩ :=
    eventually_photonBase_stopCoarseKernel_treeConstants.{0} (ρ := 1) one_pos le_rfl
  obtain ⟨CF, H⟩ := H.exists
  obtain ⟨γF, H⟩ := H.exists
  obtain ⟨-, hγ0, -, hres, HP, -, -⟩ := H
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
    sum_mark_polydisc_hypotheses_witness 3 1 ((2 * c + 1) * 4) (by norm_num) (μm := 1) one_pos hres
  obtain ⟨es, hes⟩ : ∃ es : ℝ, es = min e₀ (cδ ^ 2) := ⟨_, rfl⟩
  have hes0 : 0 < es := by rw [hes]; exact lt_min he₀ (pow_pos hcδ 2)
  have hes1 : es ≤ 1 := by rw [hes]; exact (min_le_left _ _).trans he₀1
  have hesh : es ≤ 1 * √1 := by rw [Real.sqrt_one, one_mul]; exact hes1
  have hqe : |es| ≤ es := (abs_of_pos hes0).le
  have hg : (0 : ℝ) ≤ 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) *
      (1328 * responseScaleConst CF γF ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (by norm_num)) (by positivity)
  have hcond : 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * responseScaleConst CF γF ^ 2) *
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
  have htx : es ^ (3 * (1 / 2 : ℝ)) / 4 < es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)) := by
    have h3 : ((3 ^ 1 : ℕ) : ℝ) = 3 := by norm_num
    rw [Real.sqrt_one, one_mul, h3]
    exact div_lt_div_of_pos_left hpos (by norm_num) (by norm_num)
  refine ⟨CF, γF, (2 * c + 1) * 4, hN0, hTN, es, es ^ (3 * (1 / 2 : ℝ)) / 4, hes0.ne',
    by positivity, gradient (Pi.single · 1) χ, hA, hne, fun t ht ↦ ?_⟩
  exact (HP hCP0 hγP hP 1 1 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl ((2 * c + 1) * 4) rfl 1 1
    one_pos le_rfl le_rfl (3 ^ 1 * (2 * c + 1)) 4 hNK hdvd hodd hN3 h4 hM es 0
    (fun _ ↦ Real.pi / es) (Fin 1) (fun _ _ ↦ 1) 1 es 1 ((3 ^ 1 : ℕ) : ℝ) (1 / 2)
    (es ^ (3 * (1 / 2 : ℝ)) / 4) hes0 hes1 one_pos hCβ hesh (by norm_num) hqe hĉ hcond le_rfl hs₄
    hecδ htx (fun _ _ ↦ 1) {((0 : Fin 3 → ℝ), gradient (Pi.single · 1) χ)}
    (fun x hx ↦ by rw [Set.mem_singleton_iff.1 hx]; exact hA)).2.1 1 0
    (1328 * responseScaleConst CF γF ^ 2) (1 / 2) zero_le_one le_rfl (half_pos hγ0).le le_rfl
    (by norm_num) ((0 : Fin 3 → ℝ), gradient (Pi.single · 1) χ) (Set.mem_singleton _) t ht

end AbelianGauge

/-- info:
'AbelianGauge.terminalInput_expWeight_photonBase_sum_mark_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.terminalInput_expWeight_photonBase_sum_mark_of_le

/-- info:
'AbelianGauge.treeRootNorm_barredRows_coarseOperatorC_photonBase_sum_mark_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.treeRootNorm_barredRows_coarseOperatorC_photonBase_sum_mark_sub_le

/-- info:
'AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_photonBase_sum_mark_and_rows_cols_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_hasDerivAt_barredRows_coarseOperatorC_photonBase_sum_mark_and_rows_cols_le

/-- info:
'AbelianGauge.exists_hasDerivAt_deriv_barredRows_coarseOperatorC_photonBase_sum_mark_and_rows_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_hasDerivAt_deriv_barredRows_coarseOperatorC_photonBase_sum_mark_and_rows_le

/-- info:
'AbelianGauge.eventually_photonBase_stopCoarseKernel_treeConstants'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_photonBase_stopCoarseKernel_treeConstants

/-- info:
'AbelianGauge.eventually_photonBase_stopCoarseKernel_treeConstants_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_photonBase_stopCoarseKernel_treeConstants_witness
