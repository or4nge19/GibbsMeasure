/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeStopGain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantInput

/-!
# The probe gain at the stop level with the determinant input discharged

eq:interacting-P-probe-gain (QED3.tex 31a47c5 l.18200–18206, proof l.18240–18339) at the stop
level, with eq:interacting-determinant-input (l.17951–17955) at every level below the stop
discharged by `exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball` at the printed
`C_d = determinantCalibConst C^F C_P^ph γ_w M` (l.8271–8274).

WEAKER than the print, said first: a REDUCTION on the two stop clauses of
eq:interacting-external-probe-bound (l.17253–17255, taken separately: `L^k |ĉ| ≤ C_β / e`,
`L^{2k} G ≤ C_β / e`) and on the box of the stop probe (l.17214–17216, l.17230–17231,
l.18252–18258, forward form); the rest as
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop` (a real stop probe,
`e_* ≤ 1`, `ε ≤ 1/2`, `connectedPolymers` at every level), and the determinant input as
`exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball` (real characters, the carrier's
cornered convention, `C^F`, `C_P^ph`, `γ_w` free above the carrier's bound). The composition
FORCES the order of the constants: the rate `κ` is bound BEFORE the charge ceiling `ē₀` (the
determinant input chooses its ceiling after the rate); one fermion threshold constant `a` (the
larger of the two, `fermionThreshold_le_of_le`) at the rate `κ + 2`.

* `exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_calib`: the stop-level
  probe gain with the determinant input discharged, on `∑_X 𝔓_*(X, t ĉ)` and on the range form.
* `two_mul_decay₀_add_one_le_mul`: the rate condition `κ ≤ L (κ - κ₀ - 1)` holds at
  `κ = 2 (κ₀ + 1)` for `L ≥ 2`.
* `exists_probeGain_stop_calib_witness`: every hypothesis of the stop-level form holds jointly at
  a NONZERO stop probe and a nonzero mark (with the per-level charges, masses, characters, the
  level probes and the level family).
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section StopInput

/-- **eq:interacting-P-probe-gain at the stop level with the determinant input discharged**
(QED3.tex 31a47c5 l.18200–18206 with its proof l.18240–18339 and eq:interacting-determinant-input
l.17951–17955), REDUCTION. PREMISES, named first: the two stop clauses of
eq:interacting-external-probe-bound (l.17253–17255), `L^k |ĉ| ≤ C_β / e` and `L^{2k} G ≤ C_β / e`
for a bound `G > 0` of the first differences of `ĉ`; the box of the stop probe (l.17214–17216,
l.17230–17231, l.18252–18258, forward form `(x_ν - z_ν).val ≤ w` with
`w / (L^k M) ≤ D / (M a_*)`; at the carrier's source:
`forall_val_sub_le_of_mul_periodizedSource`). WEAKER than the print, said first: the rate `κ`
is bound BEFORE the charge ceiling `ē₀`, forced by the determinant input
(`exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball`: its ceiling depends on the rate);
one fermion threshold constant `a`, at the rate `κ + 2`, and `C^F ≥ 32 a e^{27(κ+2)}`, `C_P^ph`,
`γ_w ≥ 0` free; `C_d = determinantCalibConst C^F C_P^ph γ_w M` (l.8271–8274 at `b = 1`) at real
characters on the carrier's cornered convention; `ĉ` is a real link field on the stop torus (not
identified with the cell copy of the placed probe); `e_* = e √a_*`, `e_* ≤ e √h`, `e_* ≤ 1`,
`ε ≤ 1/2` (for the print's `6 L e_*^ε ≤ 1`, `ε < 1/3`); the polydisc is `|t| √h C_β < e_*^{3ε}`;
the existential constants `a` and `ē₀` are the standing frame of the print (the admissible `M`,
the ceiling of the inventory) — that the print's frame implies them is not shown. Then for every
family `A` of the flow with `A_j = (A_{j+1})_L` below `k` and `A_k = t ĉ`, both
`|∑_{X ∈ 𝒫_k} 𝔓_k(X, t ĉ)|` and the level sum `|∑_{j<k} ∑_{X ∈ 𝒫_j} E_j^det(X, A_j)|` are at
most `C_fr e_*^{-2ε} |t|² + B_wr` with the printed `C_fr` and `B_wr` (2592 = 4·648 and
16 = 8·2; 648 and `2e⁶` are the print's own per-level constants, l.18323, l.18330). Proof:
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop` with its determinant premise
discharged at every level `j < k` by
`exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball` (`K'_j` odd and at least `13`,
`0 ≤ m_j ≤ L^{-j}`, `e_j ≤ ē₀`, the real characters: hypotheses of the stop form); `0 ≤ κ` from
the rate condition. The witness `exists_probeGain_stop_calib_witness` shows every hypothesis
jointly at a nonzero stop probe and a nonzero mark. -/
theorem exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_calib {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      k ≤ K → m + 1 ≤ T + (K - k) →
      ∀ hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)),
      (∀ j < k, Odd (chamberFlowSide L m T K j) ∧ 13 ≤ chamberFlowSide L m T K j) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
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
    exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop hρ hρ1 L hL hL5 hε hε2
      hαh0 hαh1
  obtain ⟨_, -, a', ha', -, P⟩ :=
    exists_chargeCeiling_norm_chamberDeterminantTerm_le_of_ball hρ hρ1 L hL (by omega) hε hαh0
      hαh1
  have hCV : (0 : ℝ) ≤ 2 * Real.exp 1 * (42 + 6 * 1) := by positivity
  refine ⟨max a₀ a', le_max_of_le_left ha₀, fun κ hκL ↦ ?_⟩
  have hκ : 0 ≤ κ := by
    by_contra hneg
    have hd0 : 0 ≤ decay₀ := by
      rw [Polymer.decay₀]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have h1 : κ - decay₀ - 1 ≤ 0 := by linarith [not_le.1 hneg]
    have h2 := mul_le_mul_of_nonpos_right hL1 h1
    linarith [not_le.1 hneg]
  obtain ⟨ē₁, hē₁, P⟩ := P κ hκ (κ + 2) le_rfl
  refine ⟨min ē₀ ē₁, lt_min hē₀ hē₁, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk
    hlev hK' mj ej αχ hdata Cd hCd ↦ ?_⟩
  have hthr₀ : fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a₀ 2 ≤ ((L ^ m : ℕ) : ℝ) := by
    have hmax : 0 ≤ max a₀ a' := le_max_of_le_left ha₀
    have hκ2 : fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) (max a₀ a') 2 ≤
        fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) (max a₀ a') (κ + 2) := by
      unfold fermionThreshold
      refine max_le_max le_rfl (max_le_max le_rfl ?_)
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
        (mul_nonneg (mul_nonneg (by positivity) hCV) hmax)
    exact ((fermionThreshold_mono hCV ha₀ (le_max_left a₀ a')).trans hκ2).trans hthr
  have hthr₁ : fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤
      ((L ^ m : ℕ) : ℝ) :=
    (fermionThreshold_mono hCV ha' (le_max_right a₀ a')).trans hthr
  have hCF₁ : 32 * a' * Real.exp (27 * (κ + 2)) ≤ CF :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (by norm_num)) (Real.exp_pos _).le) hCF
  have hdata₀ : ∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
      ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1 := fun j hj ↦
    ⟨(hdata j hj).1, (hdata j hj).2.1, (hdata j hj).2.2.1,
      (hdata j hj).2.2.2.1.trans (min_le_left _ _), (hdata j hj).2.2.2.2⟩
  have hdet : ∀ j < k, ∀ X ∈ connectedPolymers (L * chamberFlowSide L m T K j),
      ∀ A : LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
        (Fin 3) → ℂ,
      (∀ l, ((L ^ j : ℕ) : ℝ) * ‖A l‖ < ej j ^ (-1 + ε)) →
      ‖chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j) X
          A‖ ≤
        Cd * ((L ^ m : ℕ) : ℝ) ^ 3 *
          Real.exp (-(κ + 1) * Polymer.size (L * chamberFlowSide L m T K j) X) := by
    intro j hj X hX A hA
    obtain ⟨hm0, hm1, he0, he₀, hχ⟩ := hdata j hj
    rw [hCd, neg_mul]
    exact P CF CPph γw hγw hCF₁ (L ^ m) (chamberFlowSide L m T K j) hLM hoddM h4 hthr₁
      (hK' j hj).1 (hK' j hj).2 j (mj j) hm0 hm1 (ej j) he0 (he₀.trans (min_le_right _ _)) A
      (fun l ↦ (hA l).le) (αχ j) hχ X (mem_connectedPolymers.1 hX)
  have hCd0 : 0 ≤ Cd := by
    rw [hCd]
    exact determinantCalibConst_nonneg _ _ (Nat.cast_nonneg _)
  exact H m T K k hLM hoddM h4 hthr₀ hkK hmk hlev hK' mj ej αχ hdata₀ Cd κ hdet hCd0 hκL

/-- **The rate condition is satisfiable**: `κ = 2 (κ₀ + 1)` obeys the printed
`κ ≤ L (κ - κ₀ - 1)` (QED3.tex 31a47c5 l.12688) for every `L ≥ 2`. -/
theorem two_mul_decay₀_add_one_le_mul {L : ℕ} (hL : 2 ≤ L) :
    2 * (decay₀ + 1) ≤ L * (2 * (decay₀ + 1) - decay₀ - 1) := by
  have hd0 : 0 ≤ decay₀ := by
    rw [Polymer.decay₀]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h : 2 * (decay₀ + 1) - decay₀ - 1 = decay₀ + 1 := by ring
  rw [h]
  exact mul_le_mul_of_nonneg_right hL2 (by linarith)

/-- Label RV133-b. WITNESS OF JOINT SATISFIABILITY, NOT AN APPLICATION. An existence statement: data
that satisfy the hypothesis list of the stop form, typed here a second time; no compiled statement
applies the stop form at this datum, so the compiler does not compare the two lists. The statement
does not say which masses and characters it uses (the proof takes m_j = 0 and α_χ = 0, the trivial
character). NOT WITNESSED: the positive bare mass m̄η and the antiperiodic character π/e_j of the
flow; the size of either side of the bound; the periodized source as the stop probe.

**Every hypothesis of the stop-level form with the determinant input discharged holds
jointly at a nonzero stop probe and a nonzero mark** (witness of
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_calib`): for odd `L ≥ 5`,
every stop level `k`, threshold constant `a`, rate `κ`, charge ceiling `ē₀ > 0` and exponent `ε`,
at `C^F = 32 a e^{27(κ+2)}`, `γ_w = 0` (`C_P^ph` is free), some `m ≥ 2` with
`M_F(a, C_V, κ + 2) ≤ L^m`,
`T = m + 4`, `K = k`, the indicator stop probe `ĉ ≠ 0` and the mark `t ≠ 0` of
`exists_probeGain_stop_data`, the per-level charges `e_j = e_* L^{-(k-j)/2} ≤ ē₀`, masses
`m_j = 0`, characters `α_χ = 0`, ratios `a_j = a_* L^{-(k-j)}`, and the level family of `t ĉ`
(`exists_levelFamily_eq_rpow_mul`). NOT shown here: anything about the size of the two sides of
the bound (a common solution of the hypotheses with `ĉ ≠ 0` and `t ≠ 0`, not a sharpness or a
lower bound); the carrier's periodized source as the stop probe (the indicator of one link
serves); the rate condition, which `two_mul_decay₀_add_one_le_mul` satisfies. -/
theorem exists_probeGain_stop_calib_witness {L : ℕ} [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L)
    (k : ℕ) (a κ ē₀ ε : ℝ) (hē₀ : 0 < ē₀) :
    ∃ CF γw : ℝ, 0 ≤ γw ∧ 32 * a * Real.exp (27 * (κ + 2)) ≤ CF ∧
    ∃ m T K : ℕ, L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) ∧
      k ≤ K ∧ m + 1 ≤ T + (K - k) ∧
      ∃ hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)),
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
        es = e * √as ∧ es ≤ e * √h ∧ es ≤ 1 ∧
        ((L ^ k : ℕ) : ℝ) ^ 2 * Gs ≤ Cβ / e ∧ (∀ l, ((L ^ k : ℕ) : ℝ) * |ĉ l| ≤ Cβ / e) ∧
        (w : ℝ) / ((L ^ k * L ^ m : ℕ) : ℝ) ≤ D / (((L ^ m : ℕ) : ℝ) * as) ∧
        ‖t‖ * (√h * Cβ) < es ^ (3 * ε) ∧
        ∃ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ) (aj : ℕ → ℝ),
        (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
          ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) ∧
        (∀ j < k, 0 < aj j ∧ aj j * (L : ℝ) ^ (k - j) = as ∧
          ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) ∧
        ∃ A : ∀ j, LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ,
        (∀ j (hj : j < k), A j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
          ((fun l : LatticeLink
              (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
            A (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
              (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2)))
                (Equiv.refl (Fin 3)) l)), 0)).1) ∧
        A k = fun l ↦ t * (ĉ l : ℂ) := by
  obtain ⟨m, hm, hthr⟩ := exists_two_le_le_pow (by omega : 2 ≤ L)
    (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2))
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := probeGain_flowSide_data_of_two_le hL hL5 k hm
  obtain ⟨ĉ, Gs, zs, w, as, es, h, Cβ, D, e, t, hĉ, ht0, hd, hGs, hbox, has, hes, hh, hD, he,
    hCβ, hash, hese, hesh, hes1, hesē, hsd, hss, hw, ht⟩ :=
    exists_probeGain_stop_data (L := L) (by omega)
      (L ^ k * (L * (L ^ m * chamberFlowSide L m (m + 4) k k))) k (L ^ m) (pow_pos (by omega) m)
      ε hē₀
  obtain ⟨A, hA, hAk⟩ := exists_levelFamily_eq_rpow_mul L m (m + 4) k k h6
    (fun l ↦ t * (ĉ l : ℂ))
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hP : ∀ j : ℕ, 1 ≤ (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) := fun j ↦
    Real.one_le_rpow hL1 (by positivity)
  refine ⟨32 * a * Real.exp (27 * (κ + 2)), 0, le_rfl, le_rfl, m, m + 4, k, h1, h2, h3,
    hthr, h4, h5, h6, h7, h8, ĉ, Gs, zs, w, as, es, h, Cβ, D, e, t, hĉ, ht0, hd, hGs, hbox, has,
    hes, hh, hD, he, hCβ, hash, hese, hesh, hes1, hsd, hss, hw, ht, fun _ ↦ 0,
    fun j ↦ es / (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2), fun _ _ ↦ 0,
    fun j ↦ as / (L : ℝ) ^ (k - j), fun j _ ↦ ⟨le_rfl, by dsimp only; positivity,
      div_pos hes (lt_of_lt_of_le one_pos (hP j)),
      (div_le_self hes.le (hP j)).trans hesē, fun I ↦ by simp⟩,
    fun j _ ↦ ⟨div_pos has (pow_pos hL0 _), div_mul_cancel₀ _ (pow_ne_zero _ hL0.ne'),
      div_mul_cancel₀ _ (lt_of_lt_of_le one_pos (hP j)).ne'⟩, A, hA, ?_⟩
  funext l
  rw [hAk k rfl l]
  simp only [linkCongr_siteCast_rfl, sub_self, zero_div, Real.rpow_zero, Complex.ofReal_one,
    one_mul]

end StopInput

end AbelianGauge
