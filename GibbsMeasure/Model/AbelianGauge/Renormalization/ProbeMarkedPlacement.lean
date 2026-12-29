/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedField

/-!
# The separations of the cell copies from the admitted placement

The admitted placement of QED3.tex 31a47c5 eq:interacting-admitted-placement (l.17133–17138):
"a placement `v ∈ ηℤ³` is admitted if, in physical coordinates, `v + Q_β ⊂ [ℓ_c/8, 7ℓ_c/8]³`,
`ℓ_c = R^*/(2L)`", where `Q_β = z_β + [-D_β^buf/2, D_β^buf/2]³` contains `supp β + [-2, 2]³`
and `D_β^buf = D_β + 4` (l.16140–16146, l.17128–17132). At the carrier objects `β` vanishes off
the sup-norm cube `‖y - z‖ ≤ r` (so `D_β = 2r`), `Q_β = z + [-(r + 2), r + 2]³`, the cells have
side `ℓ_c = p η / 2` on `(ℤ/n)³` with `n = L p` (l.17137, l.17146), and the admitted placement is
`‖y - (z + v)‖ ≤ r + 2 → y ∈ [ℓ_c/8, 7ℓ_c/8]³`.

With the mesh `η ≤ 1` (`η = L^{-N}`, l.17097; `0 < η' ≤ 1`, l.17181) the admitted placement gives
both separations that `ProbeMarkedField` takes as hypotheses: the separation `2 (r + 5η/2) < n η`
of the periodic copies of every cell copy (the print's "distinct periodic copies of that cube
have distance at least `ℓ_* - 3ℓ_*/(8L)`", l.17232–17234, in physical units) and the margin
`s = r + 2` with `2 (r + 3η/2) + η < ℓ_c/4 + 2s` (the separation `ℓ_c/4` of distinct cells,
l.17245–17248). No printed condition is missing: the half-integer cell width (`p` odd,
`ℓ_c = p η / 2`) does not enter, since the circular separation is a statement about real
coordinates (`le_abs_sub_sub_of_cells`).

WEAKER than the print, said first: the placement `v` is any vector (the print: `v ∈ ηℤ³`), which
is more general; the mesh bound `η ≤ 1` is a hypothesis (the print's `η = L^{-N}`); `Q_β` is
centred at the centre `z` of the support cube (any cube containing `supp β + [-2, 2]³` with
centre `z_β` and half-side `D_β^buf / 2` gives such a `z = z_β` and `r = D_β^buf / 2 - 2`).

* `add_le_and_le_sub_of_admittedPlacement`: the coordinate form of the admitted placement.
* `separations_of_admittedPlacement`: the two separations.
* `eq_of_periodizedSource_referenceCellForm_ne_zero_of_admittedPlacement`: distinct cell copies
  have separated supporting bonds at every admitted placement.
* `exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_admittedPlacement`: the
  probe gain at the stop at the marked field restated with the admitted placement in place of
  the two separations.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section AdmittedPlacement

/-- **The coordinate form of the admitted placement** (QED3.tex 31a47c5 l.17135–17138 with
`Q_β = z + [-(r + 2), r + 2]³`, l.16142–16146): if the closed sup-norm ball of radius `r + 2`
about the placed centre `w` lies in `[ℓ/8, 7ℓ/8]³`, then
`ℓ/8 + (r + 2) ≤ w_μ ≤ 7ℓ/8 - (r + 2)` for every `μ`. -/
theorem add_le_and_le_sub_of_admittedPlacement {ℓ r : ℝ} (hr : 0 ≤ r) {w : ProbeSpace}
    (hadm : ∀ y : ProbeSpace, ‖y - w‖ ≤ r + 2 → ∀ μ, ℓ / 8 ≤ y μ ∧ y μ ≤ 7 * ℓ / 8)
    (μ : Fin 3) : ℓ / 8 + (r + 2) ≤ w μ ∧ w μ ≤ 7 * ℓ / 8 - (r + 2) := by
  have hn : ‖(r + 2) • unitVec μ‖ = r + 2 := by
    rw [norm_smul, norm_unitVec, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_one]
  have h1 := (hadm (w - (r + 2) • unitVec μ) (by rw [sub_sub_cancel_left, norm_neg, hn]) μ).1
  have h2 := (hadm (w + (r + 2) • unitVec μ) (by rw [add_sub_cancel_left, hn]) μ).2
  have e1 : (w - (r + 2) • unitVec μ) μ = w μ - (r + 2) := by
    simp [unitVec]
  have e2 : (w + (r + 2) • unitVec μ) μ = w μ + (r + 2) := by
    simp [unitVec]
  rw [e1] at h1
  rw [e2] at h2
  constructor <;> linarith

/-- **The two separations from the admitted placement** (QED3.tex 31a47c5 l.17135–17138,
l.17232–17234, l.17245–17248): at mesh `η ≤ 1`, cells of side `ℓ_c = p η / 2` with `n = L p`,
`L ≥ 1`, and a placed centre `w` at the margin `ℓ_c/8 + (r + 2)` from the walls of the first
cell, the periodic copies of a cube of radius `r + 5η/2` do not meet, `2 (r + 3η/2 + η) < n η`,
and `2 (r + 3η/2) + η < ℓ_c/4 + 2 (r + 2)` (the hypothesis of the separation of distinct cell
copies at the margin `s = r + 2`). -/
theorem separations_of_admittedPlacement {n L p : ℕ} (hnp : n = L * p) (hL : 0 < L) {η r : ℝ}
    (hη1 : η ≤ 1) (hr : 0 ≤ r) {w : ProbeSpace}
    (hadm : ∀ μ, (p : ℝ) * (η / 2) / 8 + (r + 2) ≤ w μ ∧
      w μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8 - (r + 2)) :
    2 * (r + 3 * η / 2 + η) < n * η ∧
      2 * (r + 3 * η / 2) + η < (p : ℝ) * (η / 2) / 4 + 2 * (r + 2) := by
  have h0 := hadm 0
  have hℓ : 16 / 3 ≤ (p : ℝ) * (η / 2) := by linarith [h0.1, h0.2]
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLℓ : (p : ℝ) * (η / 2) ≤ L * ((p : ℝ) * (η / 2)) :=
    le_mul_of_one_le_left (by linarith) hL1
  have hn : (n : ℝ) * η = 2 * (L * ((p : ℝ) * (η / 2))) := by
    rw [hnp]
    push_cast
    ring
  refine ⟨?_, by linarith⟩
  rw [hn]
  linarith [h0.1, h0.2]

/-- **Distinct cell copies have separated supporting bonds at every admitted placement**
(QED3.tex 31a47c5 l.17135–17138 with l.17242–17251): the separation of distinct copies with
its margin `s = r + 2` derived. WEAKER than the print, said first: the separation of one fine
step, as `eq_of_periodizedSource_referenceCellForm_ne_zero`; the mesh bound `η ≤ 1` a hypothesis
(the print's `η = L^{-N}`). -/
theorem eq_of_periodizedSource_referenceCellForm_ne_zero_of_admittedPlacement {n L p : ℕ}
    (hnp : n = L * p) {η r : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hr : 0 ≤ r)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    {c c' : Fin 3 → ℕ} (hc : ∀ μ, c μ < 2 * L) (hc' : ∀ μ, c' μ < 2 * L)
    {x x' : Fin 3 → ZMod n} {μ μ' : Fin 3} (δ : Fin 3 → ℤ) (hδ : ∀ i, |δ i| ≤ 1)
    (hx : ∀ i, x' i = x i + ((δ i : ℤ) : ZMod n))
    (h : periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
      (LatticeLink.equivCubicalCell ⟨x, μ⟩) ≠ 0)
    (h' : periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c')
      (LatticeLink.equivCubicalCell ⟨x', μ'⟩) ≠ 0) : c = c' := by
  have hadm' := add_le_and_le_sub_of_admittedPlacement hr hadm
  have hL : 0 < L := by
    have := hc 0
    omega
  exact eq_of_periodizedSource_referenceCellForm_ne_zero hnp hη hβz v hadm'
    (separations_of_admittedPlacement hnp hL hη1 hr hadm').2 hc hc' δ hδ hx h h'

/-- Label RV133-d. NO PRINTED SENTENCE. The print states the probe gain at one cell (QED3.tex
31a47c5 l.18204–18206) and has no gain at the marked field 𝒞(t) = Σ_c t_c ĉ_c of several cells; its
chain consumes the gain at one cell with one complex mark (l.18240, l.18339) and bounds the
components of two or more cells by eq:interacting-P-bound and the separation (l.18997–19007). This
statement is the stop form at a real probe Σ_{c∈F} u_c ĉ_c, |u_c| ≤ 1, times one complex mark t,
with the whole torus as support box: D ≥ nη = R^* stands in C_fr and B_wr where the one-cell
statement has D_β^buf and p_β. It is not counted toward eq:interacting-P-probe-gain and is not on
the route. What it shows of the print: the two clauses of eq:interacting-external-probe-bound for
the marked sum with the constants of one copy (l.17251–17255, sup and first differences only), from
the separation of distinct copies (l.17242–17251), which the admitted-placement form derives from
l.17135–17138 and η ≤ 1. Binder order and the other hypotheses as the one-cell statement.

**eq:interacting-P-probe-gain at the stop at the marked field of several cells, at every
admitted placement** (QED3.tex 31a47c5 l.18200–18206 with its proof l.18240–18339, at the marked
connection of l.17154–17158 with eq:interacting-external-probe-bound l.17242–17255, the admitted
placement eq:interacting-admitted-placement l.17133–17138), a THEOREM:
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_markedField` with its two
separation hypotheses removed: they are derived from the admitted placement and `η ≤ 1`
(`separations_of_admittedPlacement`). WEAKER than the print, said first: as that statement, except
the separations: the print states the probe gain at ONE cell only; at the marked sum `D ≥ n η`
(the torus side) in `C_fr` and `B_wr`; the marks `t u_c` (one complex `t`, real `|u_c| ≤ 1`); the
two clauses separately; real characters; the existential
`a`, `ē₀`; `e_* ≤ 1`, `ε ≤ 1/2`. NOT THE PRINT'S, named: one bound `B > 0` of the first and second
partials of `β`; `D ≥ n η`; the equation of the stop probe; `η ≤ 1` (the print's `η = L^{-N}`,
l.17097). The admitted placement is the print's with `Q_β = z + [-(r + 2), r + 2]³` (`D_β = 2r`,
`D_β^buf = D_β + 4`, l.17132) and the cell side `ℓ_c = p η / 2`, `n = L p` (l.17137, l.17146).
BINDER ORDER: `ρ, L, ε, α_h`; `∃ a`; `∀ κ`; `∃ ē₀`; `∀ C^F C_P^ph γ_w`; `∀ m T K k` with the side
data; `∀ m_j e_j α_χ`; `C_d`; `∀ β z η r B` (the source, `η ≤ 1`); `∀ p v` (cell side, admitted
placement); `∀ F u` (cells, marks); `∀ ĉ a_j a_* e_* h C_β D e`; `∀ t`; `∀ A`: `a` and `ē₀` are
uniform in the cells, the marks, the placement, the torus and the levels. -/
theorem exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_admittedPlacement
    {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      k ≤ K → m + 1 ≤ T + (K - k) →
      ∀ hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)),
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → 0 ≤ r →
      0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) → η ≤ 1 →
      ∀ (p : ℕ) (v : ProbeSpace), L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ (F : Finset (Fin 3 → ℕ)) (u : (Fin 3 → ℕ) → ℝ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      (∀ c ∈ F, |u c| ≤ 1) →
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℝ) (aj : ℕ → ℝ) (as es h Cβ D e : ℝ), 0 < h → 0 < e →
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ * ∑ c ∈ F, u c *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      η * ((L ^ k : ℕ) : ℝ) = as → (as = h / L ∨ as = h / L ^ 2) → es = e * √as → es ≤ 1 →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
      ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ) * η ≤ D →
      (∀ j < k, 0 < aj j ∧ aj j * (L : ℝ) ^ (k - j) = as ∧
        ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      ∀ t : ℂ, ‖t‖ * (√h * Cβ) < es ^ (3 * ε) →
      ∀ A : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
        (Fin 3) → ℂ,
      (∀ j (hj : j < k), A j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
        ((fun l : LatticeLink
            (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
          A (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
            (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
          0)).1) →
      A k = (fun l ↦ t * (ĉ l : ℂ)) →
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
            k X (A k)‖ ≤
        2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
          8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (-2 * ε) * ‖t‖ ^ 2 +
        16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) ∧
      ‖∑ j ∈ range k, ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K j),
          externalDeterminant
            (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j)
              (αχ j)) X (A j)‖ ≤
        2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
          8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (-2 * ε) * ‖t‖ ^ 2 +
        16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) := by
  obtain ⟨a, ha, H⟩ :=
    exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_markedField hρ hρ1 L hL hL5
      hε hε2 hαh0 hαh1
  refine ⟨a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev mj ej αχ hdata
    Cd hCd β z η r B hη hr hB hβ hβz hB₁ hB₂ hη1 p v hp hadm ↦ ?_⟩
  have hadm' := add_le_and_le_sub_of_admittedPlacement hr hadm
  obtain ⟨hsep, hs⟩ := separations_of_admittedPlacement hp (NeZero.pos L) hη1 hr hadm'
  exact H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev mj ej αχ hdata Cd hCd β z η r
    B hη hr hB hβ hβz hB₁ hB₂ hsep p v (r + 2) hp hadm' hs

end AdmittedPlacement

end AbelianGauge
