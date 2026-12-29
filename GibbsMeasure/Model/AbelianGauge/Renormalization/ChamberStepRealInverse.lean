/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepDeterminant
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalCovariance

/-!
# The reference determinants of the step do not vanish

The non-degeneracy of the two identities of `thm:rgnl-current-step` (RV106 F6, coordinator ruling
17 item 7): the input density `𝓕_k^x` carries `(det D_k(A_χ))⁻¹` and the output density
`𝓕_{k+1}^x` carries `(det D_{k+1}(A'_χ))⁻¹` (QED3.tex 31a47c5 eq:rg-step-input-density
l.10650–10658); if either determinant vanished, (EX) would read `0 = 0`. The print's
prop:rg-step-real-inverses (l.10297–10302: "Let `B` be real and `μ > 0`. The operators `𝒟_k(B)`
and `K_k(B)` are invertible at every level. In particular `det D_k(0)` and `δZ_k(0)` are
nonzero") gives both.

* `isUnit_fineOperatorC_linkPhaseC_ofReal`: the fine operator `R(B) = η⁻¹ ∑ᵢ Δᵢ(B) + μ` at a
  real connection is invertible for `μ > 0` (every level, every real `B`; the first step of the
  print's proof, `G = D_B + μ`).
* `exists_chargeCeiling_isUnit_det_coarseOperatorC_seam`: `det D_k(A_χ)` and `det D_{k+1}(A'_χ)`
  are nonzero at the data of the step, below the charge ceiling of route step A3c: `D_k` is the
  Schur complement of the invertible `F_∞(A_χ)` (INV-k at the boundary character) with the
  invertible `R(A_χ)`, and route step A6 transfers it to `D_{k+1}(A'_χ)`. This is WEAKER than the
  print's proposition (a charge ceiling, `k ≥ 1`, the reference connections only; the print has
  every real connection and every level by positivity).

## References

* QED3.tex 31a47c5: prop:rg-step-real-inverses l.10297–10302; eq:rg-step-input-density
  l.10650–10658; eq:rg-step-zero-normalization l.10522–10526.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

section Fine

/-- **The fine operator at a real connection is invertible** (QED3.tex 31a47c5
prop:rg-step-real-inverses l.10297–10302, first step: `G = D_B + μ` with `B` real and `μ > 0`):
for a Hermitian spin family, nonnegative balanced weights, `ρ ≥ 0`, `η > 0`, `μ > 0`, every charge
`q` and every real link field `r`, the fine operator `η⁻¹ ∑ᵢ Δᵢ(z) + μ` at the link phases
`z = e^{i q r}` is invertible (`z` is a `U(1)` connection:
`isUnit_and_l2_opNorm_inv_fineOperatorC_le` at `u = z`). -/
theorem isUnit_fineOperatorC_linkPhaseC_ofReal {n : ℕ} {X : Type*} [AddCommGroup X]
    [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s] [Fintype s]
    (p : (Fin (n + 1) → ℤ) →+ X) {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    {w : Fin (n + 2) → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {ρ η μ : ℝ} (hρ : 0 ≤ ρ) (hη : 0 < η) (hμ : 0 < μ) (q : ℝ)
    (r : LatticeLink X (Fin (n + 1)) → ℝ) :
    IsUnit ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (linkPhaseC q fun l ↦ (r l : ℂ)) i +
      (μ : ℂ) • 1) := by
  have hu : linkPhaseC q (fun l ↦ (r l : ℂ)) = fun b ↦
      ((Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b)) : Circle) : ℂ) := by
    funext b
    simp only [linkPhaseC, Circle.coe_exp]
    congr 1
    push_cast
    ring
  refine (isUnit_and_l2_opNorm_inv_fineOperatorC_le p γ w ρ η μ hγ hρ hw0 hwb hη hμ
    (linkPhaseC q fun l ↦ (r l : ℂ))
    (fun b ↦ Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b))) ?_).1
  rw [hu, sub_self, norm_zero]
  exact (half_pos hμ).le

end Fine

section Step

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The reference determinants of the step are nonzero** (QED3.tex 31a47c5
prop:rg-step-real-inverses l.10297–10302 at the reference connections of the step; RV106 F6): for
a Hermitian Clifford family `γ`, balanced positive weights `w`, `ρ > 0`, odd `L` with
`L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis there are a charge ceiling
`ē₀ > 0` and a cube threshold `M₀` such that for every charge `0 < q ≤ ē₀`, level `k ≥ 1`, cube side
`M ≥ 9` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`, real character `α_χ` and mass
`0 < μ ≤ 1`, the normalising determinants `det D_k(A_χ)` of the input density and
`det D_{k+1}(A'_χ)` of the output density (torus `L L^k (M K')`, charge `L^{1/2} q`, character
`L^{-1/2} α_χ`, mass `L μ`) are units. `D_k(A_χ)` is the Schur complement of `F_∞(A_χ)`
(invertible by INV-k, `exists_chargeCeiling_isUnit_det_chamberStep` at `A' = 0`, `𝒞' = 0`) with
the fine operator `R(A_χ)` (invertible at the real seam, `isUnit_fineOperatorC_linkPhaseC_ofReal`);
the zero normalization of route step A6 (`exists_chargeCeiling_inv_det_coarseOperatorC_seam`)
transfers it to `D_{k+1}(A'_χ)`. WEAKER than the print: a charge ceiling and `k ≥ 1`, at the
reference connections only. The hypotheses are those of the box frame (witness of the frame in the
printed regime: `exists_chamberStepIntegrableOn_data`). -/
theorem exists_chargeCeiling_isUnit_det_coarseOperatorC_seam {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hw0 : ∀ i, 0 < w i) {ρ : ℝ} (hρ : 0 < ρ)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (μ : ℝ), 0 < μ → μ ≤ 1 →
      IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det ∧
        IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ k * (M * K'))) γ w ρ
            (fun x ↦ torusBlockIndex (L ^ (k + 1)) (M * K')
              (siteCast (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) x))
            ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ)
            (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
            (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
              (chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det := by
  have h1L : 1 < L := by
    have := three_le_of_odd_of_le_rpow hL hL38
    omega
  obtain ⟨ē₁, hē₁, M₁, H₁⟩ :=
    exists_chargeCeiling_isUnit_det_chamberStep hγ hγγ hw hw0 hρ L hL hL38 hε hε' hα0 hα1 bE
  obtain ⟨ē₂, hē₂, M₂, H₂⟩ :=
    exists_chargeCeiling_inv_det_coarseOperatorC_seam hγ hγγ hw hw0 hρ L hL hL38 hε hε' hα0 hα1
      bE
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, max M₁ M₂, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4 hM₀
    αχ μ hμ0 hμ1 ↦ ?_⟩
  have hLq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  obtain ⟨hF, -⟩ := H₁ q hq (hqē.trans (min_le_left _ _)) M k K' hk hM hK' hLM hodd h4
    ((le_max_left _ _).trans hM₀) 0
    (zero_mem_chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M hLq ε α) 0
    (zero_mem_differenceDomain_chamber hLq) αχ μ hμ0.le hμ1
  have hA0 : chamberPhotonField L (k + 1) (M * K')
      (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) 0 = 0 := by
    funext l
    simp [chamberPhotonField]
  have hC0 : (connectionScale L (L ^ k) (M * K')
      ((0 : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ), 0)).1 = 0 := by
    funext l
    simp [connectionScale]
  simp only [hA0, hC0, smul_zero, zero_add] at hF
  have hb : blockPenaltyCoeff (L : ℝ) k ≠ 0 := by
    have hLr : (1 : ℝ) < L := by exact_mod_cast h1L
    exact (lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hLr))
      (sub_le_blockPenaltyCoeff hLr hk)).ne'
  have hR := isUnit_fineOperatorC_linkPhaseC_ofReal (ZMod.torusCast (L ^ k * (L * (M * K')))) hγ
    (fun i ↦ (hw0 i).le) hw (η := ((L ^ k : ℕ) : ℝ)⁻¹) hρ.le
    (inv_pos.2 (Nat.cast_pos.2 (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) k))) hμ0 q
    (fun l ↦ CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
      (LatticeLink.equivCubicalCell l))
  have hD := (Matrix.isUnit_iff_isUnit_det _).1
    ((ChamberDirac.isUnit_terminalCoarseMaps_iff hb hF).2 hR)
  have hinv := H₂ q hq (hqē.trans (min_le_right _ _)) M k K' hk hM hK' hLM hodd h4
    ((le_max_right _ _).trans hM₀) αχ μ hμ0.le hμ1
  have key : ∀ {a b c : ℂ}, a ≠ 0 → a⁻¹ = (b * c)⁻¹ → b ≠ 0 := fun {a b c} ha h hb0 ↦ by
    rw [hb0, zero_mul, _root_.inv_zero, inv_eq_zero] at h
    exact ha h
  exact ⟨hD, isUnit_iff_ne_zero.2 (key hD.ne_zero hinv)⟩

end Step

end AbelianGauge
