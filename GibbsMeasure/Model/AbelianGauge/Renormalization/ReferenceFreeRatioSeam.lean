/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellFreeRatioPlaced
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionScaling

/-!
# The free ratio of the reference coefficients in the seam form

QED3.tex 31a47c5 eq:response-free-ratio (l.15886–15890): the free ratio
`N_0(t) = det(D^ch[B_t] + m̄η) / det(D^ch[0] + m̄η)` of the reference coefficients, with the
antiperiodic fermions of l.948–949. The reference coefficients `referenceFreeCoeff` read it as
`chamberFreeRatio` on the cubic torus with the boundary background `cubicBackground … 1`; the
one-cell analysis of prop:interacting-one-cell (l.18003–18007, l.18235–18238) reads it as the
ratio of the determinants of `∑ᵢ Δᵢ + m` at the seam connection `A_χ` (`chamberSeamField`),
whose phase `e^{i q A_χ}` is the background when the character is antiperiodic,
`e^{i q α_χ} = -1` (l.6428–6431, l.12927–12929).

* `coe_cubicBackground_one_eq_linkPhaseC`: the antiperiodic background is the phase of the seam.
* `chamberFreeRatio_cubicBackground_eq_div`: the free ratio is the ratio of the determinants of
  `∑ᵢ Δᵢ + m` at the probe phases times the seam phases and at the seam phases.
* `periodizedSource_equivCubicalCell_congr_siteCast`: a source read through the identification
  of two tori of the same side is the source.
* `mul_rpow_div_two_eq_of_succ`: `q_{j+1} = L^{1/2} q_j` below `k` gives
  `q_j L^{(k-j)/2} = q_k`.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian CubicalCochain

namespace AbelianGauge

open AffineSignedPerm Extraction

/-- **The antiperiodic background is the phase of the seam connection** (QED3.tex 31a47c5
l.948–949, l.6428–6431): on the links of `(ℤ/T)³`, if `e^{i q α_χ(I)} = -1` for every
direction `I`, the boundary background `cubicBackground … 1` (`-1` on the links `-1 → 0`) is the
phase `e^{i q A_χ}` of the seam connection `A_χ = chamberSeamField T α_χ`. -/
theorem coe_cubicBackground_one_eq_linkPhaseC {T : ℕ} {q : ℝ}
    {α : Set.powersetCard (Fin 3) 1 → ℝ} (hα : ∀ I, Complex.exp (Complex.I * q * α I) = -1)
    (b : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1) :
    ((cubicBackground (fun _ : Fin 3 ↦ T) 1 b : Circle) : ℂ) =
      linkPhaseC q (chamberSeamField T α) b := by
  simp only [cubicBackground, linkPhaseC, chamberSeamField, Equiv.apply_symm_apply,
    CubicalCochain.seam_apply]
  split_ifs <;> simp [hα]

/-- **The free ratio of the reference coefficients in the seam form** (QED3.tex 31a47c5
eq:response-free-ratio l.15886–15890, with the antiperiodic fermions of l.948–949 carried by
the seam connection, l.6428–6431; the form `∑ᵢ Δᵢ + m` of the one-cell ratio,
l.18003–18007, l.18235–18238): on `(ℤ/T)³` with the chamber spins `γ_μ = diag(σ_μ, -σ_μ)`,
balanced weights `W`, Wilson parameter `ρ`, mass `m` and a real bond function `B`, if
`e^{i q α(I)} = -1` for every direction, then for every complex `t`,
`N_0(t) = det(∑ᵢ Δᵢ[e^{itB} e^{iqA_χ}] + m) / det(∑ᵢ Δᵢ[e^{iqA_χ}] + m)`,
`A_χ = chamberSeamField T α`. -/
theorem chamberFreeRatio_cubicBackground_eq_div {T : ℕ} [NeZero T] {W : Fin 4 → ℝ}
    (hW : ∀ r : SignedPerm (Fin 3), ∑ i, W i • bondDirection r i = 0) (ρ m : ℝ) {q : ℝ}
    {α : Set.powersetCard (Fin 3) 1 → ℝ} (hα : ∀ I, Complex.exp (Complex.I * q * α I) = -1)
    (B : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℝ) (t : ℂ) :
    chamberFreeRatio (cubicProjHom fun _ : Fin 3 ↦ T)
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) W ρ (m + ρ / 2 * ∑ i, W i)
        (cubicBackground (fun _ : Fin 3 ↦ T) 1) B t =
      (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma W ρ
          (fun b ↦ Complex.exp (Complex.I * (t * (B b : ℂ))) *
            linkPhaseC q (chamberSeamField T α) b) i + (m : ℂ) • 1).det /
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma W ρ
          (linkPhaseC q (chamberSeamField T α)) i + (m : ℂ) • 1).det := by
  have hp : (cubicProjHom fun _ : Fin 3 ↦ T) = ZMod.torusCast T :=
    AddMonoidHom.ext fun _ ↦ funext fun _ ↦ rfl
  have hden : (fun b ↦ ((cubicBackground (fun _ : Fin 3 ↦ T) 1 b : Circle) : ℂ)) =
      linkPhaseC q (chamberSeamField T α) :=
    funext (coe_cubicBackground_one_eq_linkPhaseC hα)
  have hnum : probeLink (cubicBackground (fun _ : Fin 3 ↦ T) 1) B t =
      fun b ↦ Complex.exp (Complex.I * (t * (B b : ℂ))) *
        linkPhaseC q (chamberSeamField T α) b := by
    funext b
    simp only [probeLink, coe_cubicBackground_one_eq_linkPhaseC hα b]
    rw [mul_comm (linkPhaseC q (chamberSeamField T α) b)]
    congr 2
    ring
  rw [chamberFreeRatio, ← chamberDiracC_coe, hnum, hden, add_comm m, hp,
    chamberDiracC_eq_sum_bondDifferenceC_add_mass _ _ _ _ _ _ hW,
    chamberDiracC_eq_sum_bondDifferenceC_add_mass _ _ _ _ _ _ hW]
  all_goals rfl

/-- **A source read through the identification of two tori of the same side is the source**:
for `T = T'`, the periodized source on `(ℤ/T')³` read on the links of `(ℤ/T)³` through
`siteCast` is the periodized source on `(ℤ/T)³`. -/
theorem periodizedSource_equivCubicalCell_congr_siteCast {T T' : ℕ} (h : T = T') (η : ℝ)
    (g : Fin 3 → Fin 3 → ProbeSpace → ℝ) (b : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1) :
    periodizedSource (fun _ ↦ T') η g (LatticeLink.equivCubicalCell
        (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3))
          (LatticeLink.equivCubicalCell.symm b))) =
      periodizedSource (fun _ ↦ T) η g b := by
  subst h
  rw [linkCongr_siteCast_rfl, Equiv.apply_symm_apply]

/-- **The charges of the flow in the stop relation** (QED3.tex 31a47c5 l.17939–17940,
`e_j L^{(k-j)/2} = e_*`): if `q_{j+1} = L^{1/2} q_j` for every `j < k`, then
`q_j L^{(k-j)/2} = q_k` for every `j ≤ k`. -/
theorem mul_rpow_div_two_eq_of_succ {L : ℝ} (hL : 0 < L) {q : ℕ → ℝ} {k : ℕ}
    (hq : ∀ j, j < k → q (j + 1) = L ^ (1 / 2 : ℝ) * q j) {j : ℕ} (hj : j ≤ k) :
    q j * L ^ (((k - j : ℕ) : ℝ) / 2) = q k := by
  have key : ∀ d i, i + d ≤ k → q i * L ^ ((d : ℝ) / 2) = q (i + d) := by
    intro d
    induction d with
    | zero => intro i _; simp
    | succ d ih =>
      intro i hi
      have h1 := ih (i + 1) (by omega)
      have e : L ^ (((d + 1 : ℕ) : ℝ) / 2) = L ^ (1 / 2 : ℝ) * L ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_add hL]
        congr 1
        push_cast
        ring
      rw [e, show i + (d + 1) = i + 1 + d by omega, ← h1, hq i (by omega)]
      ring
  have h := key (k - j) j (by omega)
  rwa [Nat.add_sub_of_le hj] at h

end AbelianGauge
