/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeStopComposition
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellCopies

/-!
# The probe gain at the stop at every cell copy, and the level-zero phase connection

eq:interacting-P-probe-gain (QED3.tex 31a47c5 l.18204–18206) is stated in the print at `t ĉ_c`
for EVERY cell `c` of `𝒞_* = {0, …, 2L - 1}³` (the sentence "independent of `c` and of the
admitted placement", l.18200–18202, is said of `ℓ₀`), for the cell copies of l.17143–17152.
At the carrier objects
the copy is the periodized source of `referenceCellForm p η v β c` (the wall maps applied to the
placed probe `τ_v β`), and its stop probe is `ĉ_c = e⁻¹ L^{-k/2} â_c`. The identification of the
stop probe with the cell copy at the fine level (l.18003–18007: "its connection argument is
`q a(t) = √η ∑_c t_c â_c`; for a single cell this is precisely the phase connection `B_t`") is
the level-zero member of the level family: `e_0 A_0 = t √η â_c`.

WEAKER than the print, said first: each cell separately, one mark `t` (the marked field
`a(t) = e⁻¹ ∑_c t_c â_c` and the multi-cell bound of l.17242–17255 are not formed); otherwise as
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_source` (the two clauses
separately, the separation of the periodic copies of each cell copy a hypothesis, the rate before
the ceiling, real characters, the existential constants).

* `exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_referenceCellForm`: the
  probe gain at the stop at every cell copy, one tuple of constants for every cell, placement and
  cell side.
* `ofReal_mul_levelFamily_zero_eq`: the level-zero member of the level family of `t ĉ`, times the
  level-zero charge `e_0`, is `t √η S` (the phase connection of the free ratio for one cell).
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section CellGain

/-- Label RV133-c. eq:interacting-P-probe-gain AT ONE CELL COPY, THE 𝔓 SUM ONLY. QED3.tex 31a47c5
l.18204–18206 on the open disc |t|·√h·C_β < e_*^{3ε} (t_x^+, l.17923): ‖Σ_X 𝔓_*(X, tĉ_c)‖ ≤ C_fr
e_*^{−2ε}|t|² + B_wr with C_fr, B_wr of l.18176–18179 at D ≥ 2r + 4η for D_β^buf (D_β = 2r,
l.15869–15870, l.16140–16142; the print's value 2r + 4 is admitted at η ≤ 1), p_β = (D/a_* + 2M +
4)³, K_pol = count₀, r_* = L·K′_k; and the same bound for the level sum of l.17999. NOT STATED of
prop:interacting-one-cell: ℓ₀ = Σ𝔓 + g_D^0 and N₀ = e^{ℓ₀} (l.18197–18198); analyticity (l.18200);
that ℓ₀ does not depend on c and on the placement, is even, and is real on the real axis
(l.18200–18202) — here only the constants are the same for every cell, placement and cell side;
g_D^0, B₁, B₀ (l.18207); w_c (l.18210–18215). WEAKER: the two clauses of
eq:interacting-external-probe-bound are proved separately, without the Hölder term and with 6 for 2
in the first-difference clause (the sum bound of l.17254 is not compiled); real characters.
HYPOTHESES THAT ARE NOT THE PRINT'S: the periodic separation 2(r + 5η/2) < nη (it follows from an
admitted placement and η ≤ 1 by separations_of_admittedPlacement, not applied here); the placement
v, the cell side pη/2 and the cell c are free; e_* ≤ 1; ε ≤ 1/2. GENERALISATION: one bound B of the
first and second partials (the print's |β|_{C³} is one); per-level masses 0 ≤ m_j ≤ L^{−j} (the
flow's is the constant bare mass). NOT IDENTIFIED: the existential a and ē₀ with the print's frame.
BINDER ORDER: ρ, L, ε, α_h; ∃ a; ∀ κ with κ ≤ L(κ − κ₀ − 1); ∃ ē₀; ∀ C^F, C_P^ph, γ_w; ∀ m, T, K, k
and the level data; ∀ m_j, e_j, α_χ; C_d; ∀ β, z, η, r, B; ∀ p, v, c; ∀ ĉ and the stop letters; ∀ t;
∀ A. κ before ē₀ is the print's order (l.20877–20880, l.21146–21148).

**eq:interacting-P-probe-gain at the stop at every cell copy** (QED3.tex 31a47c5
l.18204–18206 with its proof l.18240–18339; the cell copies l.17143–17152), a THEOREM: no premise
is another statement's conclusion. The constants are the same for every cell, placement and cell
side; the print's "independent of `c` and of the admitted placement" (l.18200–18202) is said of
`ℓ₀`, which is not stated here. WEAKER than the print, said first: each cell copy separately
(one mark, no marked
sum); the two clauses separately; the separation `2 (r + 5η/2) < n η` of the periodic copies of
the cell copy a hypothesis (the print: the admitted placement l.17135–17138 with l.17232–17234
and l.17242–17253); real characters; the existential
`a`, `ē₀` (that the print's frame implies them is not shown); `e_* ≤ 1`, `ε ≤ 1/2`. NOT THE
PRINT'S, named: as `exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_source`
(the separation, one bound `B` of the first and second partials of `β`, `D ≥ 2r + 4η`, the
equation of the stop probe); the placement `v` and the cell side `p η / 2` are free (the print:
an admitted placement and `ℓ_c = R^*/(2L)`). BINDER ORDER: as that statement, with the source
`β z η r B` and then the cell data `p v c` before the stop probe: `a` and `ē₀` are uniform in the
cell, the placement and the cell side. Proof: that statement at the copy
`referenceCellForm p η v β c`, smooth with the same `B`
(`contDiff_abs_partialDeriv_le_referenceCellForm`) and supported about `W_c (z + v)`
(`referenceCellForm_support`). At `c = 0`, `v = 0` the copy is `β` (`referenceCellForm_zero_zero`),
where `exists_probeGain_stop_source_witness` applies; that
reduction is not compiled, and a nonzero copy at a cell `c ≠ 0` is not exhibited. -/
theorem exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_referenceCellForm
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
    exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_source hρ hρ1 L hL hL5 hε
      hε2 hαh0 hαh1
  refine ⟨a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev mj ej αχ hdata
    Cd hCd β z η r B hη hr hB hβ hβz hB₁ hB₂ hsep p v c ↦ ?_⟩
  obtain ⟨hg, hg₁, hg₂⟩ := contDiff_abs_partialDeriv_le_referenceCellForm hβ hB₁ hB₂ p η v c
  exact H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev mj ej αχ hdata Cd hCd
    (referenceCellForm p η v β c) (wallCentre p (η / 2) c (z + v)) η r B hη hr hB hg
    (referenceCellForm_support hβz p η v c) hg₁ hg₂ hsep

/-- **The level-zero member of the level family of a cell probe is the phase connection of the
free ratio** (QED3.tex 31a47c5 l.18003–18007: "its connection argument is
`q a(t) = √η ∑_c t_c â_c`. For a single cell this is precisely the phase connection `B_t`";
`q = e √η`, l.17106; eq:interacting-connection-rescaling l.17111; eq:interacting-marked-connections
l.17150–17152). WEAKER than the print, said first: ONE cell and one mark `t` (the sum over the
cells is not formed); `S` is any real bond function on the stop torus, the cell copy `â_c` being
the instance `periodizedSource … (referenceCellForm p η v β c)`; the level-zero frame of the
consumer (its torus side, characters and masses) is not identified here. For a family `A` of the
flow with `A_j = (A_{j+1})_L` below `k` and `A_k = t ĉ`, the stop probe
`ĉ(l) = e⁻¹ L^{-k/2} S(l)`, `a_* = η L^k`, `e_* = e √a_*` and a level-zero charge `e_0` with
`e_0 L^{k/2} = e_*` (the relation `e_j L^{(k-j)/2} = e_*` of the stop form at `j = 0`):
`e_0 A_0(l) = t √η S(l)` at every link of the level-zero torus, read on the stop torus. -/
theorem ofReal_mul_levelFamily_zero_eq (L m T K : ℕ) [NeZero L] (k : ℕ)
    (A : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
      (Fin 3) → ℂ)
    (hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)))
    (hA : ∀ j (hj : j < k), A j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
      ((fun l : LatticeLink
          (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
        A (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
          (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
        0)).1)
    (t : ℂ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
      ℝ)
    (hAk : A k = fun l ↦ t * (ĉ l : ℂ))
    (S : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) 1 →
      ℝ)
    {η e as es e₀ : ℝ} (hη : 0 < η) (he : 0 < e)
    (hĉ : ∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ * S (LatticeLink.equivCubicalCell l))
    (has : η * ((L ^ k : ℕ) : ℝ) = as) (hes : es = e * √as)
    (he₀ : e₀ * (L : ℝ) ^ ((k : ℝ) / 2) = es)
    (h : L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) =
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))
    (l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))) (Fin 3)) :
    (e₀ : ℂ) * A 0 l = t * ((√η * S (LatticeLink.equivCubicalCell
      (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3)) l)) : ℝ) : ℂ) := by
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hsN : √((L ^ k : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hLk).ne'
  have he0 : e ≠ 0 := he.ne'
  have key : e₀ * ((L : ℝ) ^ (((k : ℝ) - ((0 : ℕ) : ℝ)) / 2) *
      ĉ (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3)) l)) =
      √η * S (LatticeLink.equivCubicalCell
        (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3)) l)) := by
    rw [Nat.cast_zero, sub_zero, ← mul_assoc, he₀, hĉ, hes, ← has, Real.sqrt_mul hη.le]
    field_simp
  rw [levelFamily_apply_eq_mul_rescaledProbe L m T K k A hlev hA t ĉ hAk 0 (Nat.zero_le k) h l,
    ← key]
  push_cast
  ring

end CellGain

end AbelianGauge
