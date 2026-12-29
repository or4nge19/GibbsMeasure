/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellGain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeLevelFamily

/-!
# The probe gain of the one-cell free logarithm at the cell probe

QED3.tex 31a47c5 eq:interacting-P-probe-gain (l.18204–18206), the second display of
prop:interacting-one-cell: `|∑_X 𝔓_*(X, t ĉ_c)| ≤ C_fr e_*^{-2ε} |t|² + B_wr`, stated in the
print at the stop field `t ĉ_c` alone. The carrier's form at a cell copy,
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_referenceCellForm`, binds a
family `A` of the flow with `A_k = t ĉ` as a hypothesis; here the family is the rescaled stop
field (`exists_levelFamily_eq_rpow_mul`), so the bound holds at `t ĉ` with no family.

* `AbelianGauge.exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_referenceCellForm`:
  eq:interacting-P-probe-gain at the cell copy, in the printed form.

## References

* QED3.tex 31a47c5: l.17110, l.17143–17152, l.17920–17923, l.18176–18181, l.18200–18206,
  l.18240–18339.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- **eq:interacting-P-probe-gain at the cell probe, in the printed form** (QED3.tex 31a47c5
prop:interacting-one-cell l.18204–18206 with its proof l.18240–18339; the cell copies
l.17143–17152), a THEOREM: no premise is another statement's conclusion. At the stop probe
`ĉ = e⁻¹ L^{-k/2} â_c` of the copy in the cell `c` and every `t` of the open disc
`|t| √h C_β < e_*^{3ε}` (`t_x^+`, l.17923):
`‖∑_{X ∈ 𝒫_k} 𝔓_k(X, t ĉ)‖ ≤ C_fr e_*^{-2ε} |t|² + B_wr` with the printed `C_fr` and `B_wr`
(l.18176–18179: 2592, 16, `K_pol = count₀`, `r_* = L K'_k`, `D` for `D_β^buf`). The family of the
flow below `k` that the stop form binds is the rescaled stop field `A_j = L^{(k-j)/2} t ĉ`
(eq:interacting-connection-rescaling l.17110, `exists_levelFamily_eq_rpow_mul`), so no family
occurs here. WEAKER than the print, said first: everything said first in
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_referenceCellForm` (each cell
copy separately with one mark; the separation `2 (r + 5η/2) < n η` of the periodic copies a
hypothesis; one bound `B` of the first and second partials of `β`; real characters; per-level
masses `0 ≤ m_j ≤ L^{-j}`; the existential `a`, `ē₀`, not identified with the print's frame;
`e_* ≤ 1`, `ε ≤ 1/2`; the placement `v` and the cell side `p η / 2` free). THE CONSTANTS: `a`
before the rate `κ`, `ē₀` after `κ` and before every datum — the cell, the placement and the cell
side included (the binder order of that statement). -/
theorem exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_referenceCellForm
    {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      k ≤ K → m + 1 ≤ T + (K - k) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → 0 ≤ r →
      0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (v : ProbeSpace) (c : Fin 3 → ℕ),
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℝ) (aj : ℕ → ℝ) (as es h Cβ D e : ℝ), 0 < h → 0 < e →
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      η * ((L ^ k : ℕ) : ℝ) = as → (as = h / L ∨ as = h / L ^ 2) → es = e * √as → es ≤ 1 →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 * η ≤ D →
      (∀ j < k, 0 < aj j ∧ aj j * (L : ℝ) ^ (k - j) = as ∧
        ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      ∀ t : ℂ, ‖t‖ * (√h * Cβ) < es ^ (3 * ε) →
      ‖∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
          accumulatedDeterminant
            (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
            (A := fun j ↦ LatticeLink
              (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
            (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
            (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
              (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
              else ∅)
            (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
              (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                  c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
              (ej j) (αχ j))
            k X (fun l ↦ t * (ĉ l : ℂ))‖ ≤
        2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
          8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (-2 * ε) * ‖t‖ ^ 2 +
        16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) := by
  obtain ⟨a, ha, H⟩ :=
    exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_referenceCellForm hρ hρ1 L
      hL hL5 hε hε2 hαh0 hαh1
  refine ⟨a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev mj ej αχ hdata
    Cd hCd β z η r B hη hr hB hβ hβz hB₁ hB₂ hsep p v c ĉ aj as es h Cβ D e hh he hĉ has hash
    hes hes1 hCβ hD hlevj hrs t ht ↦ ?_⟩
  obtain ⟨A, hA, hAeq⟩ := exists_levelFamily_eq_rpow_mul L m T K k hlev (fun l ↦ t * (ĉ l : ℂ))
  have hAk : A k = fun l ↦ t * (ĉ l : ℂ) := by
    funext l
    rw [hAeq k rfl l, sub_self, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul]
    obtain ⟨x, μ'⟩ := l
    simp only [LatticeLink.congr_apply, siteCast_rfl, Equiv.refl_apply]
  have key := (H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev mj ej αχ hdata Cd hCd
    β z η r B hη hr hB hβ hβz hB₁ hB₂ hsep p v c ĉ aj as es h Cβ D e hh he hĉ has hash hes hes1
    hCβ hD hlevj hrs t ht A hA hAk).1
  rw [hAk] at key
  exact key

end AbelianGauge
