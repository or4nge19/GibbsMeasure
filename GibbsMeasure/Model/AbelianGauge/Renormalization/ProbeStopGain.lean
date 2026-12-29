/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeStopClauses
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeFarPolymers

/-!
# The probe gain at the stop level

eq:interacting-P-probe-gain (QED3.tex 31a47c5 l.18200–18206, proof l.18240–18339) with its
left side `∑_X 𝔓_*(X, t ĉ)` and the level probes `B_j = e^{-1} â_c^{[j]}` (l.18245) wired to the
stop probe: the premises of `exists_fermionThreshold_norm_sum_range_sum_externalDeterminant_le`
at the levels `j < k` become premises at the stop level only, except the determinant input.

WEAKER than the print, said first: a REDUCTION on eq:interacting-determinant-input on the ball at
every level `j < k` (l.17951–17955; P-a) and on the two stop clauses of
eq:interacting-external-probe-bound (l.17253–17255: `L^k |ĉ| ≤ C_β / e`, `L^{2k} G ≤ C_β / e` for a
bound `G` of the first differences) and the box of the stop probe (l.17214–17216, l.17230–17231,
l.18252–18258, forward form); the stop probe `ĉ` is a real link field (its identification with the
cell copy of the placed probe is not used); `e_* ≤ 1` and `ε ≤ 1/2` stand for the print's
`6 L e_*^ε ≤ 1` and `ε < 1/3`; two existential constants (one fermion threshold, one charge
ceiling), the standing frame of the print (the ceiling of the inventory, the admissible `M`) — that
the print's frame implies them is not shown; the polymers are `connectedPolymers (L K'_j)` at every
level. The witnesses (`exists_probeGain_stop_witness`) cover the hypotheses other than P-a; the
statement is satisfied trivially at the zero stop probe. P-a is a theorem,
`exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball` (real characters, the rate before the
ceiling); the stop form with it discharged is
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_calib`, with the witness
`exists_probeGain_stop_calib_witness` at a nonzero probe and mark.

* `sum_accumulatedDeterminant_flow_eq_sum_range`: eq:interacting-P-telescope (l.17998–18000) at
  the level family of the flow, `∑_{X ∈ 𝒫_k} 𝔓_k(X, a_k) = ∑_{j<k} ∑_{X ∈ 𝒫_j} E_j^det(X, a_j)`
  with the class maps and scalings of the flow telescope
  (`exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero`).
* `exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop`:
  eq:interacting-P-probe-gain at the stop level, both on `∑_X 𝔓_*(X, t ĉ)` and on the range form
  (the premise (P2) of `exists_seamConst_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero`
  at `a_k = t ĉ`).
* `probeGain_flowSide_data_of_two_le`, `exists_two_le_le_pow`, `exists_probeGain_stop_data`,
  `exists_probeGain_stop_witness`: the hypotheses other than P-a are jointly satisfiable.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section StopGain

/-- **eq:interacting-P-telescope at the level family of the flow** (QED3.tex 31a47c5
l.17998–18000, proof l.18021–18023): on the sides `K'_j = chamberFlowSide L m T K j` below `k`,
for every family `a` with `a_j = (a_{j+1})_L` below `k`, the accumulated determinant activity of
the stop level summed over the polymers `𝒫_k = connectedPolymers (L K'_k)` is the level sum
`∑_{j<k} ∑_{X ∈ 𝒫_j} E_j^det(X, a_j)`, with the classes `X̄^L/L` read through `siteCast`, the
scalings `C ↦ C_L` and `E_j^d = chamberDeterminantTerm` (the data of
`exists_chargeCeiling_eq_exp_sum_accumulatedDeterminant_mul_of_levelZero`). -/
theorem sum_accumulatedDeterminant_flow_eq_sum_range {ρ : ℝ} (L m T K : ℕ) [NeZero L]
    (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ)
    (hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)))
    (a : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
      (Fin 3) → ℂ)
    (ha : ∀ j (hj : j < k), a j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
      ((fun l : LatticeLink
          (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
        a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
          (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
        0)).1) :
    ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          (fun j ↦
            chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j))
          k X (a k) =
      ∑ j ∈ range k, ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K j),
        externalDeterminant
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j))
          X (a j) := by
  have hside : ∀ j, j < k → chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) :=
    fun j hj ↦ chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2
  refine Extraction.sum_accumulatedDeterminant_of_lt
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
    (fun j ↦
      chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j))
    a k ?_ ?_
  · intro j hj X hX
    simp only [dite_eq_left (hside j hj)]
    rw [mem_connectedPolymers_map_siteCast]
    exact image_connectedPolymers_subset L _ (Finset.mem_image_of_mem _ hX)
  · intro j hj
    simp only [dite_eq_left (hside j hj)]
    exact (ha j hj).symm

/-- **eq:interacting-P-probe-gain at the stop level** (QED3.tex 31a47c5 l.18200–18206 with its proof
l.18240–18339), REDUCTION. Label RV127-a: "eq:interacting-P-probe-gain at the stop level, a
REDUCTION on (P-a) eq:interacting-determinant-input on the sup ball `L^j|A| < e_j^{-1+ε}` at
`chamberDeterminantTerm`, every level j < k (the ball lies in the print's G̃_j, l.7215–7219, so the
printed input implies it); on the two stop clauses of eq:interacting-external-probe-bound taken
separately (each implied by the printed sum of three norms); and on the forward box of the stop
probe. Conclusion: the printed `C_fr e_*^{-2ε}|t|² + B_wr` with 2592 and 16, `K_pol = count₀`,
`r_* = L K'_k`, `D` for `D_β^buf`, both on `|Σ_X 𝔓_k(X, tĉ)|` and on the level sum; nothing in the
conclusion is weaker than the printed bound. Frame: two existential constants (threshold constant
`a`, ceiling `ē₀`) after (ρ, L, ε, α_h) and before (m, T, K, k); α_h does not occur after the
constants. Data hypotheses not named in the docstring: `L(κ−κ₀−1) ≥ κ` (l.17977), `C_d ≥ 0`, the
level masses, charges and real characters, the side data, `a_* ∈ {h/L, h/L²}`. Not witnessed: P-a;
the witness has K = k, an indicator probe and `C_β := e L^{2k}`; no instance with k ≥ 1 is known to
meet all hypotheses." PREMISES, named first: (P-a) eq:interacting-determinant-input on the ball at
every level `j < k` (l.17951–17955); the two stop clauses of eq:interacting-external-probe-bound
(l.17253–17255), `L^k |ĉ| ≤ C_β / e` and `L^{2k} G ≤ C_β / e` for a bound `G > 0` of the first
differences of `ĉ`; the box of the stop probe (l.17214–17216, l.17230–17231, l.18252–18258, forward
form `(x_ν - z_ν).val ≤ w` with `w / (L^k M) ≤ D / (M a_*)`; at the carrier's source:
`forall_val_sub_le_of_mul_periodizedSource`). WEAKER than the print, said first: `ĉ` is a real link
field on the stop torus (not identified with the cell copy of the placed probe); `e_* = e √a_*`,
`e_* ≤ e √h`, `e_* ≤ 1`, `ε ≤ 1/2` (for the print's `6 L e_*^ε ≤ 1`, `ε < 1/3`); the polydisc is
`|t| √h C_β < e_*^{3ε}`; two existential constants (one fermion threshold `a`, one charge ceiling
`ē₀`), the standing frame of the print (the ceiling of the inventory, the admissible `M`) — that the
print's frame implies them is not shown. Then for every family `a` of the flow with
`a_j = (a_{j+1})_L` below `k` and `a_k = t ĉ`, both `|∑_{X ∈ 𝒫_k} 𝔓_k(X, t ĉ)|` and the level sum
`|∑_{j<k} ∑_{X ∈ 𝒫_j} E_j^det(X, a_j)|` are at most `C_fr e_*^{-2ε} |t|² + B_wr` with the printed
`C_fr` and `B_wr`: 648 and `2e⁶` are the print's own per-level constants (l.18323, l.18330); the
printed `C_fr` and `B_wr` carry `2592 = 4·648` and `16 = 8·2`. The level probes are
`B_j = L^{(k-j)/2} ĉ` (`levelFamily_apply_eq_mul_rescaledProbe`); their premises are P-b
(`forall_val_sub_siteCast_symm_le`, `cast_div_pow_mul_le_of_mul_pow_eq`), P-c
(`abs_mul_linkCongr_siteCast_sub_le_and_mul_le`) and P-d (`norm_mul_lt_rpow_and_level`). The witness
`exists_probeGain_stop_witness` covers the hypotheses other than P-a; the statement is satisfied
trivially at the zero stop probe. P-a is a theorem,
`exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball` (real characters, the rate before the
ceiling); the stop form with it discharged is
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_calib`, with the witness
`exists_probeGain_stop_calib_witness` at a nonzero probe and mark. -/
theorem exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a 2 ≤ ((L ^ m : ℕ) : ℝ) →
      k ≤ K → m + 1 ≤ T + (K - k) →
      ∀ hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)),
      (∀ j < k, Odd (chamberFlowSide L m T K j) ∧ 13 ≤ chamberFlowSide L m T K j) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd κ : ℝ,
      (∀ j < k, ∀ X ∈ connectedPolymers (L * chamberFlowSide L m T K j),
        ∀ A : LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
          (Fin 3) → ℂ,
        (∀ l, ((L ^ j : ℕ) : ℝ) * ‖A l‖ < ej j ^ (-1 + ε)) →
        ‖chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j) X
            A‖ ≤
          Cd * ((L ^ m : ℕ) : ℝ) ^ 3 *
            Real.exp (-(κ + 1) * Polymer.size (L * chamberFlowSide L m T K j) X)) →
      0 ≤ Cd → κ ≤ L * (κ - decay₀ - 1) →
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℝ) (Gs : ℝ)
        (zs : Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (w : ℕ),
      (∀ (μ ν : Fin 3) (x : Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))),
          |ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩| ≤ Gs) → 0 < Gs →
      (∀ (x : Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (μ : Fin 3),
          (ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0) → ∀ ν, (x ν - zs ν).val ≤ w) →
      ∀ (aj : ℕ → ℝ) (as es h Cβ D e : ℝ), 0 < as → 0 < es → 0 < h → 0 ≤ D → 0 < e → 0 ≤ Cβ →
      (as = h / L ∨ as = h / L ^ 2) → es = e * √as → es ≤ e * √h → es ≤ 1 →
      ((L ^ k : ℕ) : ℝ) ^ 2 * Gs ≤ Cβ / e →
      (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) →
      (w : ℝ) / ((L ^ k * L ^ m : ℕ) : ℝ) ≤ D / (((L ^ m : ℕ) : ℝ) * as) →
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
  obtain ⟨a₀, ha₀, ē₀, hē₀, H⟩ :=
    exists_fermionThreshold_norm_sum_range_sum_externalDeterminant_le hρ hρ1 L hL hL5 hε hε2
      hαh0 hαh1
  refine ⟨a₀, ha₀, ē₀, hē₀, fun m T K k hLM hoddM h4 hthr hkK hmk hlev hK' mj ej αχ hdata Cd κ
    hdet hCd hκ ĉ Gs zs w hĉd hGs hbox aj as es h Cβ D e has hes hh hD he hCβ hash hese hesh
    hes1 hstopd hstops hw hlevj hr t ht A hA hAk ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLpos : 0 < L := NeZero.pos L
  have hN : ∀ j, j ≤ k → L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) :=
    fun j hj ↦ pow_mul_chamberFlowSide_eq L m T K hlev hj
  obtain ⟨B, hB⟩ : ∃ B : ∀ j, LatticeLink
      (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℝ,
      B = fun j l ↦ if h : L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
        L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then
        (L : ℝ) ^ (((k : ℝ) - j) / 2) *
          ĉ (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3)) l)
        else 0 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ∀ j, Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))),
      z = fun j ↦ if h : L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)) =
        L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) then (siteCast h).symm zs else 0 :=
    ⟨_, rfl⟩
  have hBj : ∀ j (hj : j ≤ k) l, B j l =
      (L : ℝ) ^ (((k : ℝ) - j) / 2) *
        ĉ (LatticeLink.congr (siteCast (hN j hj)) (Equiv.refl (Fin 3)) l) := fun j hj l ↦ by
    rw [hB]
    exact dite_eq_left (hN j hj)
  have hzj : ∀ j (hj : j ≤ k), z j = (siteCast (hN j hj)).symm zs := fun j hj ↦ by
    rw [hz]
    exact dite_eq_left (hN j hj)
  have hAj : ∀ j < k, A j = t • fun l ↦ (B j l : ℂ) := fun j hj ↦ by
    funext l
    rw [levelFamily_apply_eq_mul_rescaledProbe L m T K k A hlev hA t ĉ hAk j hj.le (hN j hj.le) l]
    simp only [Pi.smul_apply, smul_eq_mul, hBj j hj.le l]
  have hBall : ∀ j < k, (∀ (μ ν : Fin 3)
          (x : Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))),
          |B j ⟨x + Pi.single ν 1, μ⟩ - B j ⟨x, μ⟩| ≤ (L : ℝ) ^ (((k : ℝ) - j) / 2) * Gs) ∧
        0 < (L : ℝ) ^ (((k : ℝ) - j) / 2) * Gs ∧
        ∀ (x : Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (μ : Fin 3),
          (B j ⟨x, μ⟩ ≠ 0 ∨ B j ⟨x - Pi.single μ 1, μ⟩ ≠ 0) → ∀ ν, (x ν - z j ν).val ≤ w := by
    intro j hj
    have hP0 : 0 ≤ (L : ℝ) ^ (((k : ℝ) - j) / 2) := (Real.rpow_pos_of_pos hL0 _).le
    refine ⟨fun μ ν x ↦ ?_, mul_pos (Real.rpow_pos_of_pos hL0 _) hGs, fun x μ hx ν ↦ ?_⟩
    · rw [hBj j hj.le, hBj j hj.le]
      exact abs_mul_linkCongr_siteCast_sub_le (hN j hj.le) ĉ hP0 hĉd μ ν x
    · rw [hBj j hj.le, hBj j hj.le] at hx
      rw [hzj j hj.le]
      exact forall_val_sub_siteCast_symm_le (hN j hj.le) ĉ zs hbox _ x μ hx ν
  have hlev' : ∀ j < k, 0 < aj j ∧ aj j * (L : ℝ) ^ (k - j) = as ∧
      ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es ∧
      ej j * (((L ^ j : ℕ) : ℝ) ^ 2 * ((L : ℝ) ^ (((k : ℝ) - j) / 2) * Gs)) ≤
        aj j ^ 2 * as ^ (-(3 / 2 : ℝ)) * Cβ ∧
      (w : ℝ) / ((L ^ j * L ^ m : ℕ) : ℝ) ≤ D / (((L ^ m : ℕ) : ℝ) * aj j) := by
    intro j hj
    obtain ⟨haj0, haj, hej⟩ := hlevj j hj
    have hejP : ej j * (L : ℝ) ^ (((k : ℝ) - j) / 2) = es := by
      rw [← Nat.cast_sub hj.le]
      exact hej
    refine ⟨haj0, haj, hej, ?_, cast_div_pow_mul_le_of_mul_pow_eq hLpos hj.le haj hw⟩
    exact (abs_mul_linkCongr_siteCast_sub_le_and_mul_le (hN j hj.le) ĉ hLpos hj.le he has
      (Real.rpow_pos_of_pos hL0 _).le hĉd hstopd hejP haj hese).2
  have hsmall : ∀ j < k, ∀ l, ((L ^ j : ℕ) : ℝ) * ‖t * (B j l : ℂ)‖ < ej j ^ (-1 + ε) := by
    intro j hj l
    obtain ⟨-, -, hej⟩ := hlevj j hj
    have hejP : ej j * (L : ℝ) ^ (((k : ℝ) - j) / 2) = es := by
      rw [← Nat.cast_sub hj.le]
      exact hej
    have hP1 : 1 ≤ (L : ℝ) ^ (((k : ℝ) - j) / 2) := one_le_rpow_sub_div_two hL1 hj.le
    have hP0 : 0 < (L : ℝ) ^ (((k : ℝ) - j) / 2) := by linarith
    have hPP : ((L ^ j : ℕ) : ℝ) * (L : ℝ) ^ (((k : ℝ) - j) / 2) *
        (L : ℝ) ^ (((k : ℝ) - j) / 2) = ((L ^ k : ℕ) : ℝ) := by
      push_cast
      exact pow_mul_rpow_mul_rpow_eq hL0 j k
    have hlt := (norm_mul_lt_rpow_and_level (hN j hj.le) ĉ (Nat.cast_nonneg _) he hes hes1 hesh
      hCβ hε.le hε2 hP1 hPP hstops t ht).2 l
    have hej' : ej j = es / (L : ℝ) ^ (((k : ℝ) - j) / 2) := by
      rw [eq_div_iff hP0.ne']
      exact hejP
    have h1 : es / (L : ℝ) ^ (((k : ℝ) - j) / 2) ≤ 1 := (div_le_one hP0).2 (hes1.trans hP1)
    rw [hBj j hj.le l, hej']
    exact hlt.trans_le (rpow_neg_one_add_two_mul_le (div_pos hes hP0) h1 hε.le)
  have key := H m T K k hLM hoddM h4 hthr hkK hmk hK' mj ej αχ hdata
    (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
    (fun j _ X hX ↦ mem_connectedPolymers.1 hX) Cd κ hdet hCd hκ B
    (fun j ↦ (L : ℝ) ^ (((k : ℝ) - j) / 2) * Gs) z (fun _ ↦ w) hBall aj as es h Cβ D has hes
    hh hD hash hlev' hr t hsmall
  have hsum : ∑ j ∈ range k, ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K j),
        externalDeterminant
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j)
            (αχ j)) X (A j) =
      ∑ j ∈ range k, ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K j),
        externalDeterminant
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j)
            (αχ j)) X (t • fun l ↦ (B j l : ℂ)) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hAj j (mem_range.1 hj)]
  have hrange := (congrArg (fun s : ℂ ↦ ‖s‖) hsum).trans_le key
  exact ⟨(congrArg (fun s : ℂ ↦ ‖s‖)
    (sum_accumulatedDeterminant_flow_eq_sum_range (ρ := ρ) L m T K mj ej αχ k hlev A
      hA)).trans_le hrange,
    hrange⟩

/-! ### Witnesses of the hypotheses other than the determinant input -/

/-- **The side data at every cube side `M = L^m`, `m ≥ 2`** (witness of the side hypotheses of
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop`;
`exists_probeGain_flowSide_data` at `m = 2`): for odd `L ≥ 5`, every stop level `k` and every
`m ≥ 2`, the sides `K'_j = L^{3 + (k - j)}` (`T = m + 4`, `K = k`) obey `L ∣ M`, `M / L` odd,
`4 L < M`, `k ≤ K`,
`m + 1 ≤ T + (K - k)`, `j + 1 ≤ K` and `m + 2 ≤ T + (K - (j+1))` below `k`, `K'_j` odd and at
least `13`, and `r_* = L K'_k = L⁴ > 31 L + 16`. -/
theorem probeGain_flowSide_data_of_two_le {L : ℕ} (hL : Odd L) (hL5 : 5 ≤ L) (k : ℕ) {m : ℕ}
    (hm : 2 ≤ m) :
    L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧ k ≤ k ∧ m + 1 ≤ m + 4 + (k - k) ∧
      (∀ j < k, j + 1 ≤ k ∧ m + 2 ≤ m + 4 + (k - (j + 1))) ∧
      (∀ j < k, Odd (chamberFlowSide L m (m + 4) k j) ∧ 13 ≤ chamberFlowSide L m (m + 4) k j) ∧
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m (m + 4) k k : ℕ) : ℝ) := by
  have hdiv : L ^ m / L = L ^ (m - 1) := by
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ, Nat.mul_div_cancel _ (by omega), Nat.add_sub_cancel]
  refine ⟨dvd_pow_self L (by omega), ?_, ?_, le_rfl, by omega, fun j hj ↦ ⟨by omega, by omega⟩,
    fun j hj ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hdiv]
    exact hL.pow
  · calc 4 * L < L * L := by nlinarith
      _ = L ^ 2 := (sq L).symm
      _ ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm
  · unfold chamberFlowSide
    exact hL.pow
  · unfold chamberFlowSide
    calc 13 ≤ L ^ 2 := by nlinarith
      _ ≤ L ^ (m + 4 + (k - j) - m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  · unfold chamberFlowSide
    have h : m + 4 + (k - k) - m - 1 = 3 := by omega
    rw [h]
    have h5 : (5 : ℝ) ≤ L := by exact_mod_cast hL5
    have h125 : (L : ℝ) * 5 ^ 3 ≤ (L : ℝ) * (L : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h5 3) (by linarith)
    push_cast
    nlinarith

/-- **Every threshold is below some admissible cube side** (the fermion threshold of the
existential frame is met by `M = L^m` for some `m ≥ 2`): for `L ≥ 2` and every real `x` there is
`m ≥ 2` with `x ≤ L^m`. -/
theorem exists_two_le_le_pow {L : ℕ} (hL : 2 ≤ L) (x : ℝ) :
    ∃ m : ℕ, 2 ≤ m ∧ x ≤ ((L ^ m : ℕ) : ℝ) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x
    (by exact_mod_cast (by omega : 1 < L) : (1 : ℝ) < L)
  refine ⟨n + 2, by omega, ?_⟩
  push_cast
  calc x ≤ (L : ℝ) ^ n := hn.le
    _ ≤ (L : ℝ) ^ (n + 2) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ L)) (by omega)

/-- **The stop data hold at a nonzero probe and a nonzero mark** (witness of the stop hypotheses
of `exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop`, on every torus
`(ℤ/n)³`, at every stop level `k`, cube side `M > 0`, exponent `ε` and charge bound `e₀ > 0`):
the indicator `ĉ` of the link `0 → e_0` (first differences at most `1`, box `(0, 1)`), `h = 1`,
`a_* = 1/L`, `e = min 1 e₀`, `e_* = e √a_*`, `C_β = e L^{2k}`, `D = 1` and
`t = e_*^{3ε} / (2 (C_β + 1))`. -/
theorem exists_probeGain_stop_data {L : ℕ} (hL : 1 ≤ L) (n k M : ℕ) [NeZero n] (hM : 0 < M)
    (ε : ℝ) {e₀ : ℝ} (he₀ : 0 < e₀) :
    ∃ (ĉ : LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ) (Gs : ℝ) (zs : Fin 3 → ZMod n) (w : ℕ)
      (as es h Cβ D e : ℝ) (t : ℂ), ĉ ≠ 0 ∧ t ≠ 0 ∧
      (∀ (μ ν : Fin 3) (x : Fin 3 → ZMod n), |ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩| ≤ Gs) ∧
      0 < Gs ∧
      (∀ (x : Fin 3 → ZMod n) (μ : Fin 3), (ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0) →
        ∀ ν, (x ν - zs ν).val ≤ w) ∧
      0 < as ∧ 0 < es ∧ 0 < h ∧ 0 ≤ D ∧ 0 < e ∧ 0 ≤ Cβ ∧ (as = h / L ∨ as = h / L ^ 2) ∧
      es = e * √as ∧ es ≤ e * √h ∧ es ≤ 1 ∧ es ≤ e₀ ∧
      ((L ^ k : ℕ) : ℝ) ^ 2 * Gs ≤ Cβ / e ∧ (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) ∧
      (w : ℝ) / ((L ^ k * M : ℕ) : ℝ) ≤ D / ((M : ℝ) * as) ∧
      ‖t‖ * (√h * Cβ) < es ^ (3 * ε) := by
  obtain ⟨e, he, he1, hee₀⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ e₀ :=
    ⟨min 1 e₀, lt_min one_pos he₀, min_le_left _ _, min_le_right _ _⟩
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have has : (0 : ℝ) < 1 / L := one_div_pos.2 (by linarith)
  have has1 : (1 : ℝ) / L ≤ 1 := (div_le_one (by linarith)).2 hLr
  have hsq1 : √((1 : ℝ) / L) ≤ 1 := (Real.sqrt_le_sqrt has1).trans_eq Real.sqrt_one
  have hsq0 : 0 < √((1 : ℝ) / L) := Real.sqrt_pos.2 has
  have hes : 0 < e * √((1 : ℝ) / L) := mul_pos he hsq0
  have hese : e * √((1 : ℝ) / L) ≤ e := mul_le_of_le_one_right he.le hsq1
  have hLk1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
  have hC : e * ((L ^ k : ℕ) : ℝ) ^ 2 / e = ((L ^ k : ℕ) : ℝ) ^ 2 :=
    mul_div_cancel_left₀ _ he.ne'
  have hC0 : 0 ≤ e * ((L ^ k : ℕ) : ℝ) ^ 2 := by positivity
  have hpow : 0 < (e * √((1 : ℝ) / L)) ^ (3 * ε) := Real.rpow_pos_of_pos hes _
  have htv : 0 < (e * √((1 : ℝ) / L)) ^ (3 * ε) / (2 * (e * ((L ^ k : ℕ) : ℝ) ^ 2 + 1)) :=
    div_pos hpow (by positivity)
  refine ⟨fun l ↦ if l.site = 0 ∧ l.dir = 0 then 1 else 0, 1, 0, 1, 1 / L, e * √((1 : ℝ) / L),
    1, e * ((L ^ k : ℕ) : ℝ) ^ 2, 1, e,
    (((e * √((1 : ℝ) / L)) ^ (3 * ε) / (2 * (e * ((L ^ k : ℕ) : ℝ) ^ 2 + 1)) : ℝ) : ℂ),
    fun h0 ↦ ?_, Complex.ofReal_ne_zero.2 htv.ne', fun μ ν x ↦ ?_, one_pos, fun x μ hx ν ↦ ?_,
    has, hes, one_pos, zero_le_one, he, hC0, Or.inl rfl, rfl,
    by rw [Real.sqrt_one, mul_one]; exact hese, hese.trans he1, hese.trans hee₀,
    le_of_eq (by rw [hC, mul_one]), fun l ↦ ?_, ?_, ?_⟩
  · have h1 := congrFun h0 ⟨0, 0⟩
    simp at h1
  · dsimp only
    split_ifs <;> norm_num
  · rw [Pi.zero_apply, sub_zero]
    rcases hx with hx | hx
    · have hx0 : x = 0 := by
        by_contra hx0
        exact hx (by simp [hx0])
      rw [hx0]
      simp
    · have hx0 : x - Pi.single μ 1 = 0 ∧ μ = 0 := by
        by_contra hx0
        exact hx (by simp only [ite_eq_right_iff]; exact fun h' ↦ absurd h' hx0)
      obtain ⟨hx0, rfl⟩ := hx0
      rw [sub_eq_zero] at hx0
      rw [hx0]
      rcases eq_or_ne ν 0 with rfl | hν
      · rw [Pi.single_eq_same, ZMod.val_one_eq_one_mod]
        exact Nat.mod_le _ _
      · rw [Pi.single_eq_of_ne hν, ZMod.val_zero]
        exact Nat.zero_le 1
  · rw [hC]
    dsimp only
    have h1 : |(if l.site = 0 ∧ l.dir = 0 then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    calc ((L ^ k : ℕ) : ℝ) * |(if l.site = 0 ∧ l.dir = 0 then (1 : ℝ) else 0)| ≤
          ((L ^ k : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ ≤ ((L ^ k : ℕ) : ℝ) ^ 2 := by nlinarith
  · have hden : (0 : ℝ) < ((L ^ k * M : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (pow_pos (by omega) k) hM
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [Nat.cast_one, div_le_div_iff₀ hden (mul_pos hM' has), one_mul, one_mul]
    have h1 : (M : ℝ) * (1 / L) ≤ M := mul_le_of_le_one_right hM'.le has1
    have h2 : (M : ℝ) ≤ ((L ^ k * M : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left M (pow_pos (by omega) k)
    linarith
  · rw [Complex.norm_real, Real.norm_of_nonneg htv.le, Real.sqrt_one, one_mul,
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hpow (by linarith : (0 : ℝ) < e * ((L ^ k : ℕ) : ℝ) ^ 2 + 2)]

/-- **The hypotheses of the stop-level probe gain other than the determinant input are jointly
satisfiable** (QED3.tex 31a47c5 l.18200–18206, l.17253–17255): for odd `L ≥ 5`, every stop level
`k`, every threshold constant `a` and every charge ceiling `ē₀ > 0` there are `m ≥ 2`, `T = m + 4`,
`K = k` with the side data and `fermionThreshold L C_V a 2 ≤ L^m`, and a nonzero stop probe with a
nonzero mark obeying the stop data on the stop torus with `e_* ≤ ē₀`. NOT shown here: the per-level
charges, masses and characters (`e_j = e_* L^{-(k-j)/2} ≤ ē₀`, `m_j = 0`, `α_χ = 0`), the level
family (`exists_levelFamily_eq_rpow_mul` at `c = t ĉ`), and the determinant input P-a; the probe
gain is satisfied trivially at the zero probe. P-a is a theorem,
`exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball` (real characters, the rate before the
ceiling); the stop form with it discharged is
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_calib`, with the witness
`exists_probeGain_stop_calib_witness` at a nonzero probe and mark. -/
theorem exists_probeGain_stop_witness {L : ℕ} [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) (k : ℕ)
    (a ē₀ ε : ℝ) (hē₀ : 0 < ē₀) :
    ∃ m T K : ℕ, L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a 2 ≤ ((L ^ m : ℕ) : ℝ) ∧
      k ≤ K ∧ m + 1 ≤ T + (K - k) ∧ (∀ j < k, j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) ∧
      (∀ j < k, Odd (chamberFlowSide L m T K j) ∧ 13 ≤ chamberFlowSide L m T K j) ∧
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) ∧
      ∃ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℝ) (Gs : ℝ)
        (zs : Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (w : ℕ)
        (as es h Cβ D e : ℝ) (t : ℂ), ĉ ≠ 0 ∧ t ≠ 0 ∧
        (∀ (μ ν : Fin 3)
          (x : Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))),
          |ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩| ≤ Gs) ∧ 0 < Gs ∧
        (∀ (x : Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (μ : Fin 3),
          (ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0) → ∀ ν, (x ν - zs ν).val ≤ w) ∧
        0 < as ∧ 0 < es ∧ 0 < h ∧ 0 ≤ D ∧ 0 < e ∧ 0 ≤ Cβ ∧ (as = h / L ∨ as = h / L ^ 2) ∧
        es = e * √as ∧ es ≤ e * √h ∧ es ≤ 1 ∧ es ≤ ē₀ ∧
        ((L ^ k : ℕ) : ℝ) ^ 2 * Gs ≤ Cβ / e ∧ (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) ∧
        (w : ℝ) / ((L ^ k * L ^ m : ℕ) : ℝ) ≤ D / (((L ^ m : ℕ) : ℝ) * as) ∧
        ‖t‖ * (√h * Cβ) < es ^ (3 * ε) := by
  obtain ⟨m, hm, hthr⟩ := exists_two_le_le_pow (by omega : 2 ≤ L)
    (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a 2)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := probeGain_flowSide_data_of_two_le hL hL5 k hm
  exact ⟨m, m + 4, k, h1, h2, h3, hthr, h4, h5, h6, h7, h8,
    exists_probeGain_stop_data (by omega) _ k (L ^ m) (pow_pos (by omega) m) ε hē₀⟩

end StopGain

end AbelianGauge
