/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceHalfCell
public import GibbsMeasure.Model.AbelianGauge.ReferenceTransfer
public import GibbsMeasure.Model.AbelianGauge.HalfCellFold
public import GibbsMeasure.Model.AbelianGauge.HalfCellChessboard
public import GibbsMeasure.Model.AbelianGauge.HalfCellFoldLimit

/-!
# The product bound of the volume transfer from the half-cell chessboard

[VT] Theorem A (9) (`eq:vtm-main-products`): on the cubic torus of side `R L p` with `2RL` cells of
width `p/2` per direction, the Wick probes `W_k(X_κ) = e⁻ᵏ H_k(X_κ; v_η) - c` of any set `C` of
cells have `|E ∏_{κ ∈ C} W_k(X_κ)| ≤ u_k^{|C|}`, `u_k = e^δ (Θ_k⁽⁰⁾ + 2e⁶ M_k)`
(`referenceWickBound`).

`abs_integral_prod_probeWick_le_of_halfCell` assembles it from the three statements on the
half-cell tori: the rectangular chessboard estimate (CB) on the large torus for the cell family
`κ ↦ (W_k ∘ X̃₀ on C, 1 off C)`, the fold positivity (FP) on both tori, and the fold bound (FB)
`Zf(R L) ≤ Zf(L)^{R³}` ([VT] L609–632, `eq:transfer-fold-trace`, `eq:transfer-fold-upper`), each
at the probe observable `probeWickObservable`, a base-cell observable by
`isHalfCellObservable_probeWickObservable`. The chain is:

* the expectation is `Z[∏ copies]/Z[1]` (`integral_prod_probeWick_eq_div`), and (CB) normalizes
  to `|E| ≤ ∏_{κ ∈ C} (Zf(RL)/Z_{RL})^{1/(2RL)³}` (`abs_div_le_prod_rpow_of_pow_le_prod`);
* `log Z` is the reference pressure (`referencePressure_eq_log_halfTorusFunctional`), separately
  convex with antitone ratios (`SlabPressure`), so the general transfer
  `abs_le_prod_exp_mul_rpow_of_fold` gives `e^δ (Zf(L)/Z_L)^{1/(2L)³}` per cell, with
  `δ = D_L/((L-1)³ 8L³)` (`cubicDefect_referencePressure`, `referenceTransferExponent`);
* `Zf(L)/Z_L` is the reference product of the all-flux law, bounded by the flux split
  `abs_integral_prod_referenceWick_le_of_fit`.

(CB), (FP), (FB) are the premises `hCB`, `hFP₁`, `hFPᵣ`, `hFB`, stated exactly as the half-cell
chessboard theorems on `HalfCellTorus` at these observables. All three are proved
(`abs_halfTorusFunctional_prod_pow_le`, `halfTorusFunctional_fold_nonneg`,
`halfTorusFunctional_fold_le` for odd `p ≥ 3`), and `abs_integral_prod_probeWick_le` is [VT]
Theorem A (9) without premises.

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), Theorem A, §3.1, §5, L586–719.
* [RR] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), §2,
  L488–502 (`eq:cells-fit`), L607.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain Finset Real
open scoped ContDiff

namespace AbelianGauge

open RandomField

theorem latticeVariance_nonneg {η : ℝ} (hη : 0 ≤ η) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) :
    0 ≤ latticeVariance η β :=
  Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ mul_nonneg (pow_nonneg hη 3) (sq_nonneg _)

theorem wickMoment_nonneg {N v : ℝ} (hN : 0 ≤ N) (hv : 0 ≤ v) (e : ℝ) (k : ℕ) :
    0 ≤ wickMoment N v e k := by
  unfold wickMoment
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hN) hv) (by positivity)
  · positivity
  · exact le_rfl

variable (p : ℕ)

/-- **The reference pressure is the logarithm of the functional of `1`** on the torus of side
`K' p = s_i n`. -/
theorem referencePressure_eq_log_halfTorusFunctional (K' : ℕ) [NeZero (K' * p)] {n : ℕ}
    {s : Fin 3 → ℕ} (hs : (fun i ↦ s i * n) = fun _ ↦ K' * p) (w : Fin 4 → ℝ) (ρ M r : ℝ) :
    referencePressure n w ρ M r s = Real.log (halfTorusFunctional p (fun _ ↦ K') w ρ M r 1) := by
  rw [referencePressure, hs, cubicPressureLog_eq, toReal_shiftedPartition_photonFermion_zero,
    halfTorusFunctional]
  simp only [Pi.one_apply, mul_one]

/-- The functional of `1` is the partition function, positive. -/
theorem halfTorusFunctional_one_pos (K' : ℕ) [NeZero (K' * p)] {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r) :
    0 < halfTorusFunctional p (fun _ ↦ K') w ρ M r 1 := by
  have := integral_photonFermionWeight_pos (cubicProjHom fun _ : Fin 3 ↦ K' * p) Matrix.pauli w ρ
    M (cubicBackground (fun _ : Fin 3 ↦ K' * p) 1) hr Matrix.pauli_mul_add_pauli_mul hw
    ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  simpa only [halfTorusFunctional, Pi.one_apply, mul_one] using this

/-- **[VT] Theorem A (9) from the half-cell chessboard (CB), the fold positivity (FP) and the fold
bound (FB)**: on the torus of side `R L p`, `L ≥ 5`, `R ≥ L`, the Wick probes of the placed probe
in any set `C` of cells have `|E ∏_{κ ∈ C} W_k(X_κ)| ≤ u_k^{|C|}`. -/
theorem abs_integral_prod_probeWick_le_of_halfCell [NeZero p] {L R : ℕ} [NeZero L] [NeZero R]
    (hL : 5 ≤ L)
    (hLR : L ≤ R) {w : Fin 4 → ℝ} (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0)
    (hw3 : 0 ≤ w (Fin.last 3)) {ρ : ℝ} (hρ : |ρ| < 1) (μ : ℝ) {q e : ℝ} (hq : 0 < q)
    (he : 0 < e) (he3 : e ≤ 1 / 3)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (q ^ 2 * (L * p : ℕ)) * Real.log (1 / e) ≤ π ^ 2) (c : ℝ)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η)
    (x : ProbeLattice)
    (hcell : ∀ i, r + 2 * η < z i + latticePoint η x i ∧
      2 * (z i + latticePoint η x i + r + 3 * η) ≤ η * p)
    {k : ℕ} (hk : k = 2 ∨ k = 4) (C : Finset (∀ _ : Fin 3, Fin (2 * (R * L))))
    (hCB : |halfTorusFunctional p (fun _ ↦ R * L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
        (fun F ↦ ∏ κ, halfCellCopy p (fun _ ↦ R * L) κ
          (if κ ∈ C then probeWickObservable η (latticePoint η x) β e c k else fun _ ↦ 1) F)| ^
          (∏ _ : Fin 3, 2 * (R * L)) ≤
        ∏ κ, halfTorusFunctional p (fun _ ↦ R * L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
          (fun F ↦ ∏ κ', halfCellCopy p (fun _ ↦ R * L) κ'
            (if κ ∈ C then probeWickObservable η (latticePoint η x) β e c k else fun _ ↦ 1) F))
    (hFP₁ : 0 ≤ halfTorusFunctional p (fun _ ↦ L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
        (fun F ↦ ∏ κ, halfCellCopy p (fun _ ↦ L) κ
          (probeWickObservable η (latticePoint η x) β e c k) F))
    (hFPᵣ : 0 ≤ halfTorusFunctional p (fun _ ↦ R * L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
        (fun F ↦ ∏ κ, halfCellCopy p (fun _ ↦ R * L) κ
          (probeWickObservable η (latticePoint η x) β e c k) F))
    (hFB : halfTorusFunctional p (fun _ ↦ R * L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
        (fun F ↦ ∏ κ, halfCellCopy p (fun _ ↦ R * L) κ
          (probeWickObservable η (latticePoint η x) β e c k) F) ≤
      halfTorusFunctional p (fun _ ↦ L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
        (fun F ↦ ∏ κ, halfCellCopy p (fun _ ↦ L) κ
          (probeWickObservable η (latticePoint η x) β e c k) F) ^ (∏ _ : Fin 3, R)) :
    |∫ F, ∏ κ ∈ C, (e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
        (pairing (referenceCellSample (R * L * p) p η (latticePoint η x) β fun i ↦ κ i) F) - c)
          ∂cubicFieldLaw (R * L * p) w ρ μ q| ≤
      referenceWickBound (L * p) p L w ρ μ q η e c (latticePoint η x) β k ^ C.card := by
  classical
  have hp0 : p ≠ 0 := NeZero.ne p
  have hn : 2 ≤ L * p := le_trans (by omega) (Nat.le_mul_of_pos_right L (Nat.pos_of_ne_zero hp0))
  have hrr : 0 < 2 * π / q := by positivity
  have hZ₁ := halfTorusFunctional_one_pos p L hw hρ (μ + ρ / 2 * ∑ i, w i) hrr
  have hZᵣ := halfTorusFunctional_one_pos p (R * L) hw hρ (μ + ρ / 2 * ∑ i, w i) hrr
  have hu₁ : Real.exp (referencePressure (L * p) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
      ![1, 1, 1]) = halfTorusFunctional p (fun _ ↦ L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q) 1 := by
    rw [referencePressure_eq_log_halfTorusFunctional p L (by funext i; fin_cases i <;> simp),
      Real.exp_log hZ₁]
  have huᵣ : Real.exp (referencePressure (L * p) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
      ![R, R, R]) =
        halfTorusFunctional p (fun _ ↦ R * L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q) 1 := by
    rw [referencePressure_eq_log_halfTorusFunctional p (R * L)
      (by funext i; fin_cases i <;> simp [Nat.mul_assoc]), Real.exp_log hZᵣ]
  -- the normalized chessboard estimate on the large torus
  have hcard : Fintype.card (∀ _ : Fin 3, Fin (2 * (R * L))) = ∏ _ : Fin 3, 2 * (R * L) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
  have hexp : (1 / (Fintype.card (∀ _ : Fin 3, Fin (2 * (R * L))) : ℝ)) =
      1 / ((R : ℝ) ^ 3 * (((2 * L) ^ 3 : ℕ) : ℝ)) := by
    rw [hcard, Fin.prod_const]
    push_cast
    ring
  have hchess := MeasureTheory.GibbsMeasure.abs_div_le_prod_rpow_of_pow_le_prod C hZᵣ hFPᵣ
    (F := fun κ ↦ halfTorusFunctional p (fun _ ↦ R * L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
      (fun F ↦ ∏ κ', halfCellCopy p (fun _ ↦ R * L) κ'
        (if κ ∈ C then probeWickObservable η (latticePoint η x) β e c k else fun _ ↦ 1) F))
    (fun κ ↦ by
      split_ifs
      · rfl
      · congr 1
        funext F
        exact Finset.prod_eq_one fun _ _ ↦ rfl)
    (by rw [hcard]; exact hCB)
  rw [integral_prod_probeWick_eq_div p (R * L) hη _ hsupp e c k w ρ μ q C]
  -- the general transfer from the reference torus
  have hmain := MeasureTheory.GibbsMeasure.abs_le_prod_exp_mul_rpow_of_fold
    (isSeparatelyConvexOn_referencePressure hn hw hw0 hw3 hρ (μ + ρ / 2 * ∑ i, w i) hrr)
    (hasAntitoneRatioOn_referencePressure hn hw hw0 hw3 hρ (μ + ρ / 2 * ∑ i, w i) hrr)
    (j := L) (r := R) (N := (2 * L) ^ 3) (by omega) hLR (by positivity) C
    (Zf₁ := fun _ ↦ halfTorusFunctional p (fun _ ↦ L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
      (fun F ↦ ∏ κ, halfCellCopy p (fun _ ↦ L) κ
        (probeWickObservable η (latticePoint η x) β e c k) F))
    (fun _ _ ↦ hFP₁) (fun _ _ ↦ hFPᵣ) (fun _ _ ↦ by rw [Fin.prod_const] at hFB; exact hFB)
    (by rw [huᵣ, ← hexp]; exact hchess)
  refine hmain.trans (le_of_le_of_eq (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
    fun _ _ ↦ ?_) (Finset.prod_const _))
  -- one cell: `e^δ (Zf(L)/Z_L)^{1/N} ≤ e^δ (Θ + 2e⁶ M)`
  have hδ : cubicDefect (referencePressure (L * p) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)) L /
      (((L : ℝ) - 1) ^ 3 * (((2 * L) ^ 3 : ℕ) : ℝ)) =
        referenceTransferExponent (L * p) L w ρ μ q := by
    rw [cubicDefect_referencePressure (L * p) L w ρ (μ + ρ / 2 * ∑ i, w i),
      referenceTransferExponent]
    push_cast
    ring
  rw [hδ, hu₁, referenceWickBound]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hfit : 2 * (r + η + η) < η * ((L * p : ℕ) : ℝ) := by
    obtain ⟨h1, h2⟩ := hcell 0
    have hpL : (p : ℝ) ≤ ((L * p : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_left p (by omega)
    have hηp : η * p ≤ η * ((L * p : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hpL hη.le
    have hLp0 : 0 ≤ η * ((L * p : ℕ) : ℝ) := by positivity
    by_cases hr3 : r < -3 * η
    · linarith
    · push Not at hr3
      linarith
  have hflux := abs_integral_prod_referenceWick_le_of_fit (L * p) p L hn hL hw hw0 hw3 hρ μ hq he
    he3 hW3 c hβ hsupp hη hfit x hk
  have hfold := integral_prod_probeWick_eq_div p L hη (latticePoint η x) hsupp e c k w ρ μ q
    Finset.univ
  simp only [Finset.mem_univ, ite_true] at hfold
  set A := referenceRoot (L * p) p L w ρ μ q η e c (latticePoint η x) β k +
    2 * e ^ 6 * (wickMoment (8 * (L : ℝ) ^ 3) (latticeVariance η β) e k + |c|)
  have hA : 0 ≤ A := add_nonneg (referenceRoot_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _)
    (mul_nonneg (by positivity) (add_nonneg (wickMoment_nonneg (by positivity)
      (latticeVariance_nonneg hη.le β) e k) (abs_nonneg c)))
  have hq' : halfTorusFunctional p (fun _ ↦ L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
      (fun F ↦ ∏ κ, halfCellCopy p (fun _ ↦ L) κ
        (probeWickObservable η (latticePoint η x) β e c k) F) /
        halfTorusFunctional p (fun _ ↦ L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q) 1 ≤
      A ^ ((2 * L) ^ 3) := by
    rw [← hfold]
    exact (le_abs_self _).trans hflux
  calc _ ≤ (A ^ ((2 * L) ^ 3)) ^ (1 / (((2 * L) ^ 3 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (div_nonneg hFP₁ hZ₁.le) hq' (by positivity)
    _ = A := by rw [one_div, Real.pow_rpow_inv_natCast hA (by positivity)]

/-- **[VT] Theorem A (9) from the half-cell chessboard (CB) and the fold bound (FB)**: the fold
positivity (FP) is proved (`halfTorusFunctional_fold_nonneg`), for positive chamber weights. -/
theorem abs_integral_prod_probeWick_le_of_chessboard [NeZero p] {L R : ℕ} [NeZero L] [NeZero R]
    (hL : 5 ≤ L) (hLR : L ≤ R) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1)
    (μ : ℝ) {q e : ℝ} (hq : 0 < q) (he : 0 < e) (he3 : e ≤ 1 / 3)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (q ^ 2 * (L * p : ℕ)) * Real.log (1 / e) ≤ π ^ 2) (c : ℝ)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η)
    (x : ProbeLattice)
    (hcell : ∀ i, r + 2 * η < z i + latticePoint η x i ∧
      2 * (z i + latticePoint η x i + r + 3 * η) ≤ η * p)
    {k : ℕ} (hk : k = 2 ∨ k = 4) (C : Finset (∀ _ : Fin 3, Fin (2 * (R * L))))
    (hCB : |halfTorusFunctional p (fun _ ↦ R * L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
        (fun F ↦ ∏ κ, halfCellCopy p (fun _ ↦ R * L) κ
          (if κ ∈ C then probeWickObservable η (latticePoint η x) β e c k else fun _ ↦ 1) F)| ^
          (∏ _ : Fin 3, 2 * (R * L)) ≤
        ∏ κ, halfTorusFunctional p (fun _ ↦ R * L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
          (fun F ↦ ∏ κ', halfCellCopy p (fun _ ↦ R * L) κ'
            (if κ ∈ C then probeWickObservable η (latticePoint η x) β e c k else fun _ ↦ 1) F))
    (hFB : halfTorusFunctional p (fun _ ↦ R * L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
        (fun F ↦ ∏ κ, halfCellCopy p (fun _ ↦ R * L) κ
          (probeWickObservable η (latticePoint η x) β e c k) F) ≤
      halfTorusFunctional p (fun _ ↦ L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
        (fun F ↦ ∏ κ, halfCellCopy p (fun _ ↦ L) κ
          (probeWickObservable η (latticePoint η x) β e c k) F) ^ (∏ _ : Fin 3, R)) :
    |∫ F, ∏ κ ∈ C, (e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
        (pairing (referenceCellSample (R * L * p) p η (latticePoint η x) β fun i ↦ κ i) F) - c)
          ∂cubicFieldLaw (R * L * p) w ρ μ q| ≤
      referenceWickBound (L * p) p L w ρ μ q η e c (latticePoint η x) β k ^ C.card := by
  have hO := isHalfCellObservable_probeWickObservable hsupp hη hcell e c k
  have hr : 0 < 2 * π / q := by positivity
  exact abs_integral_prod_probeWick_le_of_halfCell p hL hLR (fun i ↦ (hw i).ne') (hw 0).le
    (hw (Fin.last 3)).le hρ μ hq he he3 hW3 c hβ hsupp hη x hcell hk C hCB
    (halfTorusFunctional_fold_nonneg p (fun _ ↦ L) hw hρ _ hr hO)
    (halfTorusFunctional_fold_nonneg p (fun _ ↦ R * L) hw hρ _ hr hO) hFB

/-- **[VT] Theorem A (9) from the fold bound (FB)**: the half-cell chessboard (CB,
`abs_halfTorusFunctional_prod_pow_le`) and the fold positivity (FP) are proved; the remaining
premise is the fold bound across the side counts. -/
theorem abs_integral_prod_probeWick_le_of_foldBound [NeZero p] {L R : ℕ} [NeZero L] [NeZero R]
    (hL : 5 ≤ L) (hLR : L ≤ R) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1)
    (μ : ℝ) {q e : ℝ} (hq : 0 < q) (he : 0 < e) (he3 : e ≤ 1 / 3)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (q ^ 2 * (L * p : ℕ)) * Real.log (1 / e) ≤ π ^ 2) (c : ℝ)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η)
    (x : ProbeLattice)
    (hcell : ∀ i, r + 2 * η < z i + latticePoint η x i ∧
      2 * (z i + latticePoint η x i + r + 3 * η) ≤ η * p)
    {k : ℕ} (hk : k = 2 ∨ k = 4) (C : Finset (∀ _ : Fin 3, Fin (2 * (R * L))))
    (hFB : halfTorusFunctional p (fun _ ↦ R * L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
        (fun F ↦ ∏ κ, halfCellCopy p (fun _ ↦ R * L) κ
          (probeWickObservable η (latticePoint η x) β e c k) F) ≤
      halfTorusFunctional p (fun _ ↦ L) w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
        (fun F ↦ ∏ κ, halfCellCopy p (fun _ ↦ L) κ
          (probeWickObservable η (latticePoint η x) β e c k) F) ^ (∏ _ : Fin 3, R)) :
    |∫ F, ∏ κ ∈ C, (e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
        (pairing (referenceCellSample (R * L * p) p η (latticePoint η x) β fun i ↦ κ i) F) - c)
          ∂cubicFieldLaw (R * L * p) w ρ μ q| ≤
      referenceWickBound (L * p) p L w ρ μ q η e c (latticePoint η x) β k ^ C.card := by
  classical
  have hO := isHalfCellObservable_probeWickObservable hsupp hη hcell e c k
  have hr : 0 < 2 * π / q := by positivity
  refine abs_integral_prod_probeWick_le_of_chessboard p hL hLR hw hρ μ hq he he3 hW3 c hβ hsupp
    hη x hcell hk C ?_ hFB
  exact abs_halfTorusFunctional_prod_pow_le p (fun _ ↦ R * L) hw hρ _ hr _ fun κ ↦ by
    split_ifs
    · exact hO
    · exact isHalfCellObservable_const p 1

/-- **[VT] Theorem A (9)** (`eq:vtm-main-products`): on the cubic torus of side `R L p` with
`2RL` cells of width `p/2` per direction, the Wick probes of any set `C` of cells have
`|E ∏_{κ ∈ C} W_k(X_κ)| ≤ u_k^{|C|}`. The fold bound (FB) is `halfTorusFunctional_fold_le`: the
fold of the cells is the trace of the powers of the positive period operator `A⋆ (X⋆ X) A` of the
cross-section (`halfFoldOp_nonneg`).

The hypotheses `Odd p`, `3 ≤ p` are the source's: `p = p_cell = n_*/L` is odd ([VT] L449–451,
"The reference side `n_*` and `p_cell` are odd"; [RR] L494–495, `h` and `η⁻¹` are powers of the
odd `L`), and writing `p_cell = 2 m_cell + 1`, [RR] `eq:cells-fit` gives `m_cell ≥ 7` ([RR] L607),
so `p ≥ 15`. -/
theorem abs_integral_prod_probeWick_le [NeZero p] (hpo : Odd p) (hp3 : 3 ≤ p) {L R : ℕ}
    [NeZero L] [NeZero R] (hL : 5 ≤ L) (hLR : L ≤ R) {w : Fin 4 → ℝ} (hw : ∀ i, 0 < w i)
    {ρ : ℝ} (hρ : |ρ| < 1) (μ : ℝ) {q e : ℝ} (hq : 0 < q) (he : 0 < e) (he3 : e ≤ 1 / 3)
    (hW3 : 6 * (8 * (L : ℝ) ^ 3) * (q ^ 2 * (L * p : ℕ)) * Real.log (1 / e) ≤ π ^ 2) (c : ℝ)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    {r : ℝ} (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η)
    (x : ProbeLattice)
    (hcell : ∀ i, r + 2 * η < z i + latticePoint η x i ∧
      2 * (z i + latticePoint η x i + r + 3 * η) ≤ η * p)
    {k : ℕ} (hk : k = 2 ∨ k = 4) (C : Finset (∀ _ : Fin 3, Fin (2 * (R * L)))) :
    |∫ F, ∏ κ ∈ C, (e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
        (pairing (referenceCellSample (R * L * p) p η (latticePoint η x) β fun i ↦ κ i) F) - c)
          ∂cubicFieldLaw (R * L * p) w ρ μ q| ≤
      referenceWickBound (L * p) p L w ρ μ q η e c (latticePoint η x) β k ^ C.card := by
  have hO := isHalfCellObservable_probeWickObservable hsupp hη hcell e c k
  have hr : 0 < 2 * π / q := by positivity
  refine abs_integral_prod_probeWick_le_of_foldBound p hL hLR hw hρ μ hq he he3 hW3 c hβ hsupp
    hη x hcell hk C ?_
  have h := halfTorusFunctional_fold_le p (μ + ρ / 2 * ∑ i, w i) hpo hp3 (K := fun _ ↦ L)
    (fun _ ↦ Nat.one_le_iff_ne_zero.2 (NeZero.ne L)) (R := fun _ ↦ R)
    (fun _ ↦ Nat.one_le_iff_ne_zero.2 (NeZero.ne R)) hw hρ hr hO
  exact h

end AbelianGauge
