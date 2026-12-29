/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.HalfCellWall

/-!
# Fold positivity on the tori of half-integer cells

On the rectangular torus `∏ μ, ℤ/(K μ p)` with `2 K μ` cells of width `p/2` per direction, the
fold of a base-cell observable `O` (its copies in all cells, `halfCellCopy`) has a nonnegative
unnormalized functional (`halfTorusFunctional_fold_nonneg`, [VT] `eq:transfer-fold-trace`,
`𝒵_s(O) ≥ 0`).

The proof uses one reflection of the torus: the reflection in the wall `x_μ = 0` carries the
cell `J` to the cell `2 K μ - 1 - J`, so the fold is `Φ(F) Φ(θ F)`, `Φ` the product of the copies
in the cells above the wall (`prod_halfCellCopy_wall_split` at `w = 0`), and these copies read only
the upper cells of the mirror (`halfCellCopy_congr_of_eqOn_wall`). The torus may have odd sides: for
odd `K μ p` the partner wall `x_μ = K μ p / 2` is a link plane, and reflection positivity at this
mixed mirror with the antiperiodic background is
`MirrorHeight.isReflectionPositiveOn_chamberLaw_cubicBackground_cubicCoord`. No transfer
operator and no gluing of collars is used.

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), §3.1, `eq:transfer-fold-trace`.
* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §5.3.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Finset

namespace AbelianGauge

variable (p : ℕ) (K : Fin 3 → ℕ)

/-- **Fold positivity** ([VT] `eq:transfer-fold-trace`, `𝒵_s(O) ≥ 0`): on the rectangular torus
`∏ μ, ℤ/(K μ p)` with the antiperiodic background, sides even or odd, the unnormalized functional of
the fold of a base-cell observable is nonnegative. -/
theorem halfTorusFunctional_fold_nonneg [∀ μ, NeZero (K μ * p)] {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ : |ρ| < 1) (M : ℝ) {r : ℝ} (hr : 0 < r)
    {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ} (hO : IsHalfCellObservable p O) :
    0 ≤ halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ O F) := by
  classical
  set N : Fin 3 → ℕ := fun i ↦ K i * p with hN
  set μ : Fin 3 := 0
  have hKμ : NeZero (K μ) := ⟨fun h ↦ by have := NeZero.ne (K μ * p); simp [h] at this⟩
  set U := halfCellsAbove K μ 0 with hU
  set θ := pullback (R := ℝ) (halfWallRefl p K μ 0).toFun (halfWallRefl p K μ 0).dirs
    (halfWallRefl p K μ 0).sign (Pi.single · 1) 2 with hθ
  set Law := chamberLaw (cubicProjHom N) Matrix.pauli w ρ M (cubicBackground N 1) r with hLaw
  have hZ := integral_photonFermionWeight_pos (cubicProjHom N) Matrix.pauli w ρ M
    (cubicBackground N 1) hr Matrix.pauli_mul_add_pauli_mul (fun i ↦ (hw i).ne')
    ((sq_lt_one_iff_abs_lt_one ρ).2 hρ).ne
  -- the functional is the partition function times the expectation
  have hfun : ∀ G : (CubicalCell (∀ i, ZMod (N i)) (Fin 3) 2 → ℝ) → ℝ,
      halfTorusFunctional p K w ρ M r G =
        (∫ c : Configuration (fun μ ↦ cubicProjHom N (Pi.single μ 1)) r 1,
          photonFermionWeight (cubicProjHom N) Matrix.pauli w ρ M (cubicBackground N 1) c) *
            ∫ c, G (fieldStrength _ r 1 c) ∂Law := by
    intro G
    rw [hLaw, integral_chamberLaw]
    simp only [smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hZ.ne', one_mul]
    rfl
  -- reflection positivity at the wall `x_μ = 0` (a mixed mirror for odd sides)
  have hRP := isReflectionPositiveOn_chamberLaw_cubicBackground_cubicCoord
    (N := N) (σ := Matrix.pauli) (w := w) (ρ := ρ) (r := r) 1 μ
    (((0 : ZMod (2 * K μ)).val * p : ℕ) : ℤ) (by simp)
    Matrix.isHermitian_pauli Matrix.pauli_mul_add_pauli_mul (fun i ↦ (hw i).le) hρ.le M hr
  -- the truncated observables
  set OT : ℕ → (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ :=
    fun T G ↦ max (-(T : ℝ)) (min T (O G)) with hOT
  have hOTloc : ∀ T G G', (∀ σ ∈ baseCellPlaquettes p, G σ = G' σ) → OT T G = OT T G' :=
    fun T G G' h ↦ by simp only [hOT, hO.eq_of_eqOn G G' h]
  have hOTm : ∀ T, Measurable (OT T) := fun T ↦
    measurable_const.max (measurable_const.min hO.measurable)
  have hclampT : ∀ T : ℕ, ∀ a : ℝ, |max (-(T : ℝ)) (min T a)| ≤ T := fun T a ↦
    abs_le.2 ⟨le_max_left _ _, max_le (by have : (0 : ℝ) ≤ T := Nat.cast_nonneg T; linarith)
      (min_le_left _ _)⟩
  have hclampa : ∀ T : ℕ, ∀ a : ℝ, |max (-(T : ℝ)) (min T a)| ≤ |a| := fun T a ↦ by
    have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    rw [abs_le]
    constructor
    · rcases le_total (T : ℝ) a with h | h
      · rw [min_eq_left h]
        exact le_max_of_le_right (by linarith [abs_nonneg a])
      · rw [min_eq_right h]
        exact le_max_of_le_right (neg_abs_le a)
    · refine max_le (by linarith [abs_nonneg a]) ?_
      rcases le_total (T : ℝ) a with h | h
      · rw [min_eq_left h]
        linarith [le_abs_self a]
      · rw [min_eq_right h]
        exact le_abs_self a
  have hclampeq : ∀ T : ℕ, ∀ a : ℝ, |a| ≤ T → max (-(T : ℝ)) (min T a) = a := fun T a h ↦ by
    rw [min_eq_right ((le_abs_self a).trans h), max_eq_right (by linarith [neg_abs_le a])]
  -- the half products
  set Φ : ℕ → (CubicalCell (∀ i, ZMod (N i)) (Fin 3) 2 → ℝ) → ℝ :=
    fun T F ↦ ∏ κ ∈ U, halfCellCopy p K κ (OT T) F with hΦ
  have hΦm : ∀ T, Measurable (Φ T) := fun T ↦
    Finset.measurable_prod _ fun κ _ ↦ measurable_halfCellCopy p K (hOTm T) κ
  -- each truncated fold has a nonnegative functional
  have hnonneg : ∀ T : ℕ,
      0 ≤ halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ (OT T) F) := by
    intro T
    have hGm : Measurable[MeasureTheory.cylinderEvents
        (cubicUpperCells N μ (((0 : ZMod (2 * K μ)).val * p : ℕ) : ℤ) 2)]
        fun F ↦ (Φ T F : ℂ) := by
      refine (Complex.measurable_ofReal.comp (hΦm T)).cylinderEvents_of_dependsOn ?_
      intro F F' h
      simp only [Function.comp_apply, hΦ]
      congr 1
      refine Finset.prod_congr rfl fun κ hκ ↦ ?_
      exact halfCellCopy_congr_of_eqOn_wall p K μ 0 κ ((mem_halfCellsAbove K).1 hκ)
        (hOTloc T) h
    have hGb : ∃ C, ∀ F, ‖(Φ T F : ℂ)‖ ≤ C := ⟨(T : ℝ) ^ U.card, fun F ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, hΦ, Finset.abs_prod]
      calc ∏ κ ∈ U, |halfCellCopy p K κ (OT T) F| ≤ ∏ _κ ∈ U, (T : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun κ _ ↦ hclampT T _
        _ = (T : ℝ) ^ U.card := Finset.prod_const _⟩
    have h := hRP (fun F ↦ (Φ T F : ℂ)) hGm hGb
    have hfold : ∀ F, ∏ κ, halfCellCopy p K κ (OT T) F = Φ T F * Φ T (θ F) :=
      fun F ↦ prod_halfCellCopy_wall_split p K μ 0 (fun _ ↦ OT T) F
    have hm : Measurable fun F ↦ ∏ κ, halfCellCopy p K κ (OT T) F :=
      Finset.measurable_prod _ fun κ _ ↦ measurable_halfCellCopy p K (hOTm T) κ
    have hθm : Measurable θ := by
      refine measurable_pi_iff.2 fun σ ↦ ?_
      simp only [hθ, pullback_apply]
      exact measurable_const.mul (measurable_pi_apply _)
    have hgm : Measurable fun F ↦ (starRingEnd ℂ) ((Φ T (θ F) : ℂ)) * (Φ T F : ℂ) :=
      (Complex.continuous_conj.measurable.comp
        (Complex.measurable_ofReal.comp ((hΦm T).comp hθm))).mul
        (Complex.measurable_ofReal.comp (hΦm T))
    have heq : ∫ F, (starRingEnd ℂ) ((Φ T (θ F) : ℂ)) * (Φ T F : ℂ)
        ∂Law.map (fieldStrength _ r 1) =
          ((∫ c, (∏ κ, halfCellCopy p K κ (OT T) (fieldStrength _ r 1 c)) ∂Law : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal,
        integral_map measurable_fieldStrength.aemeasurable hgm.aestronglyMeasurable]
      refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
      simp only [hfold, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    rw [hfun]
    refine mul_nonneg hZ.le ?_
    rw [heq] at h
    exact Complex.zero_le_real.1 h
  -- the limit of the truncations
  by_cases hint : Integrable fun c ↦
      photonFermionWeight (cubicProjHom N) Matrix.pauli w ρ M (cubicBackground N 1) c *
        ∏ κ, halfCellCopy p K κ O (fieldStrength _ r 1 c)
  swap
  · exact le_of_eq (integral_undef hint).symm
  have hwm := measurable_photonFermionWeight (cubicProjHom N) Matrix.pauli w ρ M
    (cubicBackground N 1) (r := r)
  have hlim : Filter.Tendsto
      (fun T : ℕ ↦ halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ (OT T) F))
      Filter.atTop
      (nhds (halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ O F))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun c ↦ ‖photonFermionWeight (cubicProjHom N) Matrix.pauli w ρ M (cubicBackground N 1) c *
        ∏ κ, halfCellCopy p K κ O (fieldStrength _ r 1 c)‖) (fun T ↦ ?_) hint.norm
      (fun T ↦ Filter.Eventually.of_forall fun c ↦ ?_) (Filter.Eventually.of_forall fun c ↦ ?_)
    · exact (hwm.mul ((Finset.measurable_prod _ fun κ _ ↦
        measurable_halfCellCopy p K (hOTm T) κ).comp
          measurable_fieldStrength)).aestronglyMeasurable
    · simp only [norm_mul, Real.norm_eq_abs, Finset.abs_prod]
      exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
        fun κ _ ↦ hclampa T _) (abs_nonneg _)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop
        ⌈∑ κ, |halfCellCopy p K κ O (fieldStrength _ r 1 c)|⌉₊] with T hT
      congr 1
      refine (Finset.prod_congr rfl fun κ _ ↦ (hclampeq T _ ?_)).symm
      calc |halfCellCopy p K κ O (fieldStrength _ r 1 c)|
          ≤ ∑ κ', |halfCellCopy p K κ' O (fieldStrength _ r 1 c)| :=
            Finset.single_le_sum (f := fun κ' ↦ |halfCellCopy p K κ' O (fieldStrength _ r 1 c)|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ κ)
        _ ≤ ⌈∑ κ', |halfCellCopy p K κ' O (fieldStrength _ r 1 c)|⌉₊ := Nat.le_ceil _
        _ ≤ T := by exact_mod_cast hT
  exact ge_of_tendsto' hlim hnonneg

end AbelianGauge
