/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverse

/-!
# The determinant normalization of the step

QED3.tex 31a47c5 prop:rg-step-determinant-normalization (l.10515–10547):
`det D_{k+1}(B') = b^{4 n_{k+1}} det 𝒟_k(B) / δZ_k(B)`, and with `c_k = b^{-4 n_{k+1}}`,
`c_k / det D_k(0) = 1 / (det D_{k+1}(0) δZ_k(0))` (eq:rg-step-zero-normalization). The step data
have `b = 1` (`b_L = 1/L`, `L b_L = b`), so `c_k = 1`; the normalising `D_k(0)` of the density is
the coarse operator at the boundary character `A_χ` (`chamberInputDensity`), and `δZ_k = det K_k`,
`K_k = D_k + b_L 𝒜♯𝒜` (prop:fine-coarse-resolvents l.7695–7697).

* `det_coarseOperatorC_succ_eq_div`: at every connection `B` of the level-`k` torus where `F_∞` and
  `K_k` are invertible, `det D_{k+1}(B) = det D_k(B) / det K_k(B)` (Sylvester's identity on the
  terminal coarse operator, `ChamberDirac.det_terminalCoarseMaps`, with the two-level identity
  `terminalCoarseMaps_coarseOperatorC_chamber`).
* `inv_det_coarseOperatorC_seam_eq` (eq:rg-step-zero-normalization, REDUCTION on `hF`, `hK` at
  `A_χ`): `(det D_k(A_χ))⁻¹ = (det D_{k+1}(A'_χ) δZ_k(A_χ))⁻¹`, `D_{k+1}` the normalising operator
  of the OUTPUT density (charge `L^{1/2} q`, character `L^{-1/2} α_χ`, mass `L μ`).
* `exists_chargeCeiling_inv_det_coarseOperatorC_seam` (CLOSED): the same below a charge ceiling,
  for every cube side `M` of the step and mass `μ ∈ [0, 1]`, with `hF`, `hK` at `A_χ` from INV-k
  (`A_χ ∈ G̃_k`: the step connection at `A' = 0`, `𝒞' = 0`, `ζ = 0`).

## References

* QED3.tex 31a47c5: prop:rg-step-determinant-normalization l.10515–10547, the step's use
  l.10872–10875; prop:fine-coarse-resolvents l.7684–7697.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory Filter Topology

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

section Normalization

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- **The determinant normalization at a connection** (QED3.tex 31a47c5
eq:rg-step-determinant-normalization l.10517–10522 at `b = 1`, its proof l.10528–10541): on the
level-`k` torus `T = L^k (L N)`, at every connection `B` where `F_∞(B)` and `K_k(B)` are invertible
(the invertibility domain l.10341–10345), the level-`(k+1)` coarse operator of the same connection
(mesh `η_{k+1}`, penalty `b_{k+1}`, mass `L μ`) has `det D_{k+1}(B) = det D_k(B) / det K_k(B)`:
`det (b_L 𝒟_k ⋯) = b_L^{|κ|} det D_k / det K_k` (Sylvester, `ChamberDirac.det_terminalCoarseMaps`)
and the terminal coarse operator is `L⁻¹ D_{k+1}` (`terminalCoarseMaps_coarseOperatorC_chamber`). -/
theorem det_coarseOperatorC_succ_eq_div {T : ℕ} [NeZero T] (hL : 1 < L) (hk : 1 ≤ k)
    (hT : T = L ^ k * (L * N)) (h : T = L ^ (k + 1) * N) (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ μ q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2) (ZMod.torusCast T) γ
      w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
      (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (1 / (L : ℝ))).det) :
    (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (k + 1)) (L * μ) (linkPhaseC q B)
        (chamberSitePhase L (k + 1) q B)).det =
      (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)).det /
      (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2) (ZMod.torusCast T) γ
        w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
        (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
        (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
        (1 / (L : ℝ))).det := by
  have hd := ChamberDirac.det_terminalCoarseMaps hK
  rw [terminalCoarseMaps_coarseOperatorC_chamber L k N hL hk hT h γ w ρ μ q B hF hK,
    Matrix.det_smul, mul_div_assoc,
    show (((1 / (L : ℝ) : ℝ)) : ℂ) = ((L : ℝ) : ℂ)⁻¹ by rw [one_div, Complex.ofReal_inv]] at hd
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero
    (Complex.ofReal_ne_zero.2 (Nat.cast_ne_zero.2 (NeZero.ne L))))) hd

/-- **eq:rg-step-zero-normalization at the step data** (QED3.tex 31a47c5 l.10524–10526, used at
l.10872–10875; `c_k = 1` since `b = 1`): where `F_∞` and `K_k` are invertible at the boundary
character `A_χ`, `(det D_k(A_χ))⁻¹ = (det D_{k+1}(A'_χ) δZ_k(A_χ))⁻¹`, `D_k(A_χ)` the normalising
operator of the input density, `D_{k+1}(A'_χ)` that of the OUTPUT density (torus `L L^k N`, charge
`L^{1/2} q`, character `L^{-1/2} α_χ`, mass `L μ`; `coarseOperatorC_step_seam`) and
`δZ_k = det K_k`. REDUCTION on `hF`, `hK` at `A_χ` (closed by
`exists_chargeCeiling_inv_det_coarseOperatorC_seam`). -/
theorem inv_det_coarseOperatorC_seam_eq (hL : 1 < L) (hk : 1 ≤ k)
    (hT' : L * L ^ k * N = L ^ (k + 1) * N) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (e : L * L ^ k * N = L ^ k * (L * N)) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
      (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
      (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ)))
      (blockAverageUnits (s := s) (torusBlockIndex L N)
        (chamberBlockPhase L k N q (chamberSeamField (L ^ k * (L * N)) αχ)))
      (blockLiftUnits (s := s) (torusBlockIndex L N)
        (chamberBlockPhase L k N q (chamberSeamField (L ^ k * (L * N)) αχ)))
      (1 / (L : ℝ))).det) :
    ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
        (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))).det)⁻¹ =
      ((coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ k * N)) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast hT' x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L (k + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
          (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det *
        (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ)))
          (blockAverageUnits (s := s) (torusBlockIndex L N)
            (chamberBlockPhase L k N q (chamberSeamField (L ^ k * (L * N)) αχ)))
          (blockLiftUnits (s := s) (torusBlockIndex L N)
            (chamberBlockPhase L k N q (chamberSeamField (L ^ k * (L * N)) αχ)))
          (1 / (L : ℝ))).det)⁻¹ := by
  rw [coarseOperatorC_step_seam L k N (k + 1) h e γ w ρ _ _ _ q αχ,
    det_coarseOperatorC_succ_eq_div L k N hL hk rfl h γ w ρ μ q _ hF hK,
    div_mul_cancel₀ _ hK.ne_zero]

end Normalization

section Closed

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **eq:rg-step-zero-normalization at the step data, CLOSED** (QED3.tex 31a47c5 l.10524–10526,
l.10872–10875): for a Hermitian Clifford family `γ`, balanced positive weights `w`, `ρ > 0`, odd
`L` with `L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis `b` there are a charge
ceiling `ē₀ > 0` and a cube threshold `M₀` such that for every charge `0 < q ≤ ē₀`, level `k ≥ 1`,
cube side `M ≥ 9` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`, character `α_χ` and mass
`μ ∈ [0, 1]`, `(det D_k(A_χ))⁻¹ = (det D_{k+1}(A'_χ) δZ_k(A_χ))⁻¹` on the tori of the step
(`N = M K'`). The boundary character lies in `G̃_k` (the step connection
`exists_chargeCeiling_isLocallyGaugeBounded_chamberStepConnection` at `A' = 0`, `𝒞' = 0`,
`ζ = 0`), so INV-k gives `hF`, `hK` of `inv_det_coarseOperatorC_seam_eq`. -/
theorem exists_chargeCeiling_inv_det_coarseOperatorC_seam {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hw0 : ∀ i, 0 < w i) {ρ : ℝ} (hρ : 0 < ρ)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ), 0 ≤ μ → μ ≤ 1 →
      ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det)⁻¹ =
        ((coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ k * (M * K'))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ (k + 1)) (M * K')
              (siteCast (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) x))
            ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ)
            (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
            (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det *
          (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
            (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
            (blockAverageUnits (s := s) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
            (blockLiftUnits (s := s) (torusBlockIndex L (M * K'))
              (chamberBlockPhase L k (M * K') q (chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
            (1 / (L : ℝ))).det)⁻¹ := by
  have h1L : 1 < L := by
    have := three_le_of_odd_of_le_rpow hL hL38
    omega
  obtain ⟨ē₁, hē₁, hG⟩ :=
    exists_chargeCeiling_isLocallyGaugeBounded_chamberStepConnection L hL hL38 hε hε' hα0 hα1 bE
  obtain ⟨ē₂, hē₂, M₀, H⟩ :=
    exists_chargeCeiling_isUnit_det_chamberTwoLevel hγ hγγ hw hw0 hρ L hL h1L hε
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4 hM₀ αχ μ
    hμ0 hμ1 ↦ ?_⟩
  have hLq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  have h0 : (0 : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) ∈
      Set.univ.pi fun _ ↦ Set.Icc (-0) 0 := fun _ _ ↦ ⟨by norm_num, le_rfl⟩
  have hB := hG q hq (hqē.trans (min_le_left _ _)) M k K' hM hK' 0 (Real.rpow_nonneg hq.le _) 0
    (zero_mem_chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M hLq ε α) 0
    (zero_mem_differenceDomain_chamber hLq) αχ 0 h0
  have hA0 : chamberPhotonField L (k + 1) (M * K')
      (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) 0 = 0 := by
    funext l
    simp [chamberPhotonField]
  have hC0 : (connectionScale L (L ^ k) (M * K')
      ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ), 0)).1 = 0 := by
    funext l
    simp [connectionScale]
  simp only [hA0, chamberPhotonField_chamberBlockFluctuation_zero, hC0, smul_zero,
    zero_add] at hB
  have hFK := H q hq (hqē.trans (min_le_right _ _)) k M K' hk hLM hodd h4 hM₀ hK' μ hμ0 hμ1 _ hB
  exact inv_det_coarseOperatorC_seam_eq L k (M * K') h1L hk (by ring) (by ring) (by ring) γ w ρ μ
    q αχ hFK.1 hFK.2

end Closed

end AbelianGauge
