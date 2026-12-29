/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeComplexMarks
public import GibbsMeasure.Mathlib.Algebra.BigOperators.PowersetComponents

/-!
# The per-cell decomposition of the accumulated determinant at the marked field

The print works with the marked field `𝒞(t) = ∑_c t_c ĉ_c` (eq:interacting-marked-connections,
QED3.tex 31a47c5 l.17154–17158) cell by cell: the normalized logarithm is decomposed into its
variable-set components (l.18949–18963), whose singleton components carry the one-cell objects
(l.19329–19333: "its singleton components are `ℓ_0(t_c) + w_c(t_c)`"), while the components of at
least two cells are small by the separation of the marked supports (l.18997–19007, with
`d_sep` of l.17271–17284). For the accumulated determinant part `∑_X 𝔓_*(X, 𝒞(t))`
(l.18991–18993) the singleton component of the cell `c` is `∑_X 𝔓_*(X, t_c ĉ_c)`, bounded by the
one-cell probe gain with the constants of ONE probe (`D_β^buf`, `p_β`), and not by the torus side.

* `exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_sum_cells_add_components`: at the
  marked field of a finite family of cell copies with independent complex marks in the polydisc,
  `‖∑_X 𝔓_k(X, 𝒞(t))‖` is at most the sum over the cells of the one-cell probe gain at `t_c ĉ_c`
  plus the norms of the components with at least two cells.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section MarkedComponents

/-- **The accumulated determinant at the marked field: one-cell probe gains plus the components
of at least two cells** (QED3.tex 31a47c5: the components l.18949–18963 of
`t ↦ ∑_X 𝔓_*(X, 𝒞(t))`, l.18991–18993, at the marked connection l.17154–17158 with independent
complex marks on the polydisc l.17926–17928; each singleton component is the one-cell left side
of eq:interacting-P-probe-gain, l.18200–18206, as at l.19329–19333), a THEOREM. NOT a printed
statement: the print decomposes the normalized logarithm `𝒢`, not the determinant part alone.
WEAKER than the print, said first: the components with at least two cells are NOT bounded here
(the print bounds the determinant part of each by `2^{|S|} 2e⁴ C_d M³ K_pol p_β e^{-ϑ_0 d_sep}`
through eq:interacting-P-bound, locality and `d_sep`, l.18997–19007); then as
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_referenceCellForm` at every
cell: the two clauses separately; real characters (the rate `κ` before the ceiling `ē₀` is the
print's order, l.20877–20880, l.21146–21148); the
existential `a` and `ē₀` (that the print's frame implies them is not shown); `e_* ≤ 1`,
`ε ≤ 1/2`; one bound `B` of the first and second partials, `C_β = 2 √h (1 + h + 3h²) B`; `η ≤ 1`
a hypothesis (the print's `η = L^{-N}`). The periodic separation is derived from the admitted
placement (`separations_of_admittedPlacement`) and every cell carries `D_β^buf = 2r + 4` and
`p_β = (D_β^buf/a_* + 2M + 4)³`: the constants of one probe replace the torus side of
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_markedField`. The cells `F`
are any finite set (the decomposition does not use their separation). At
`G(C) = ∑_X 𝔓_k(X, ∑_{c ∈ C} t_c ĉ_c)`, `ĉ_c = e⁻¹ L^{-k/2} S_c`, `G(F)` is the left side at the
marked field and `∑_{C ⊆ S} (-1)^{|S \ C|} G(C)` its component with variable set `S`
(`G(C) = f(t^C)`). BINDER ORDER: `ρ, L, ε, α_h`; `∃ a`; `∀ κ`; `∃ ē₀`; `∀ C^F C_P^ph γ_w`;
`∀ m T K k` with the side data; `∀ m_j e_j α_χ`; `C_d`; `∀ β z η r B`; `∀ p v` with `n = L p`
and the placement; `∀ F a_j a_* e_* h C_β e`; `∀ t`; `∀ G`: `a` and `ē₀` are uniform in the
cells, the marks, the placement, the torus and the levels. -/
theorem exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_sum_cells_add_components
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
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ (F : Finset (Fin 3 → ℕ)) (aj : ℕ → ℝ) (as es h Cβ e : ℝ), 0 < h → 0 < e →
      η * ((L ^ k : ℕ) : ℝ) = as → (as = h / L ∨ as = h / L ^ 2) → es = e * √as → es ≤ 1 →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
      (∀ j < k, 0 < aj j ∧ aj j * (L : ℝ) ^ (k - j) = as ∧
        ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      ∀ t : (Fin 3 → ℕ) → ℂ, (∀ c ∈ F, ‖t c‖ * (√h * Cβ) < es ^ (3 * ε)) →
      ∀ G : Finset (Fin 3 → ℕ) → ℂ,
      (∀ C, G C = ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
            k X (fun l ↦ ∑ c ∈ C, t c * ((e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
              periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
                (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))) →
      ‖G F‖ ≤ ∑ c ∈ F, (2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 *
          (2 * r + 4) ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) *
          es ^ (-2 * ε) * ‖t c‖ ^ 2 +
        16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          ((2 * r + 4) / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ))) +
        ∑ S ∈ F.powerset with 2 ≤ #S, ‖∑ C ∈ S.powerset, (-1 : ℤ) ^ #(S \ C) • G C‖ := by
  obtain ⟨a, ha, H⟩ :=
    exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_referenceCellForm hρ hρ1
      L hL hL5 hε hε2 hαh0 hαh1
  refine ⟨a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev mj ej αχ hdata
    Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm F aj as es h Cβ e hh he has hash
    hese hes1 hCβ hlevj hrs t ht G hG ↦ ?_⟩
  have hsep := (separations_of_admittedPlacement hp (NeZero.pos L) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hadm)).1
  have h0 : G ∅ = 0 := by
    rw [hG ∅]
    refine Finset.sum_eq_zero fun X _ ↦ ?_
    simp only [Finset.sum_empty]
    apply Extraction.accumulatedDeterminant_apply_zero
    intro j
    by_cases hj : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1)
    · simp only [dite_eq_left hj]
      funext l
      simp only [connectionScale, Pi.zero_apply, mul_zero]
    · simp only [dite_eq_right hj]
  have hb : ∀ c ∈ F, ‖G {c}‖ ≤ 2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 *
          (2 * r + 4) ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) *
          es ^ (-2 * ε) * ‖t c‖ ^ 2 +
        16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          ((2 * r + 4) / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) := by
    intro c hc
    rw [hG {c}]
    simp only [Finset.sum_singleton]
    obtain ⟨A, hA, hAeq⟩ := exists_levelFamily_eq_rpow_mul L m T K k hlev
      (fun l ↦ t c * ((e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    have hAk : A k = fun l ↦ t c * ((e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) := by
      funext l
      rw [hAeq k rfl l, sub_self, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul]
      obtain ⟨x, μ⟩ := l
      simp only [LatticeLink.congr_apply, siteCast_rfl, Equiv.refl_apply]
    have key := (H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev mj ej αχ hdata Cd
      hCd β z η r B hη hr hB hβ hβz hB₁ hB₂ hsep p v c _ aj as es h Cβ (2 * r + 4) e hh he
      (fun l ↦ rfl) has hash hese hes1 hCβ (by linarith) hlevj hrs (t c) (ht c hc) A hA hAk).1
    rw [hAk] at key
    exact key
  exact Finset.norm_le_sum_add_sum_norm_sum_powerset_neg_one_pow_card_sdiff_zsmul G F h0 _ hb

end MarkedComponents

end AbelianGauge
