/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.HalfCellFoldBound
public import GibbsMeasure.Model.AbelianGauge.HalfCellFold

/-!
# The fold bound of the half-cell arrays

For a base-cell observable `O` (`IsHalfCellObservable`) and odd `p ≥ 3`, multiplying every side
count `K_μ` by `R_μ ≥ 1`,

`Z_{R K}[∏_κ O^{(κ)}] ≤ Z_K[∏_κ O^{(κ)}]^{∏_μ R_μ}`

(`halfTorusFunctional_fold_le`, [VT] `eq:transfer-fold-upper`, iterated over the three
directions). For bounded observables this is the one-direction bound
(`halfTorusFunctional_update_mul_le`) applied in each direction, the functionals being
nonnegative (`halfTorusFunctional_fold_nonneg`). A general base-cell observable is the limit of
its truncations `max (-n) (min n O)` (`halfCellTruncate`), base-cell observables bounded by `n`;
the functionals converge by dominated convergence, the products of the copies of `|O|` being
integrable against the photon–fermion weight
(`integrable_photonFermionWeight_mul_prod_halfCellCopy`).

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`VTM1.tex`), §3.1, `eq:transfer-fold-upper`.
* [RR] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), §2,
  L488–502 (`eq:cells-fit`), L607.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace AbelianGauge

section Iterate

variable (p : ℕ) {w : Fin 4 → ℝ} {ρ : ℝ} (M : ℝ) {r : ℝ}
  {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}

/-- The half-cell fold functional is a function of the side counts. -/
theorem halfTorusFunctional_congr_sides {K K' : Fin 3 → ℕ} (h : K = K') [∀ ν, NeZero (K ν * p)]
    [∀ ν, NeZero (K' ν * p)] :
    halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ O F) =
      halfTorusFunctional p K' w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K' κ O F) := by
  subst h
  rfl

/-- The one-direction fold bound for side counts given as an update. -/
theorem halfTorusFunctional_le_pow_of_eq_update {L : ℕ} (hp : p = 2 * L + 3) {K K' : Fin 3 → ℕ}
    (μ : Fin 3) {R : ℕ} (hK' : K' = Function.update K μ (R * K μ)) (hR : 1 ≤ R)
    (hKμ : 1 ≤ K μ) (hw : ∀ i, 0 < w i) (hρ : |ρ| < 1) (hr : 0 < r)
    (hO : IsHalfCellObservable p O) {C : ℝ} (hC : ∀ F, |O F| ≤ C) [∀ ν, NeZero (K ν * p)]
    [∀ ν, NeZero (K' ν * p)] :
    halfTorusFunctional p K' w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K' κ O F) ≤
      halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ O F) ^ R := by
  subst hK'
  exact halfTorusFunctional_update_mul_le p L K μ M hR hp hKμ hw hρ hr hO hC

/-- **The fold bound across side counts for bounded base-cell observables**, iterated over the
three directions. -/
theorem halfTorusFunctional_fold_le_of_bounded {L : ℕ} (hp : p = 2 * L + 3) {K : Fin 3 → ℕ}
    (hK : ∀ ν, 1 ≤ K ν) {R : Fin 3 → ℕ} (hR : ∀ ν, 1 ≤ R ν) (hw : ∀ i, 0 < w i) (hρ : |ρ| < 1)
    (hr : 0 < r) (hO : IsHalfCellObservable p O) {C : ℝ} (hC : ∀ F, |O F| ≤ C)
    [∀ ν, NeZero (K ν * p)] [∀ ν, NeZero (R ν * K ν * p)] :
    halfTorusFunctional p (fun ν ↦ R ν * K ν) w ρ M r
        (fun F ↦ ∏ κ, halfCellCopy p (fun ν ↦ R ν * K ν) κ O F) ≤
      halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ O F) ^ (∏ ν, R ν) := by
  have hp0 : 0 < p := by omega
  have hpos : ∀ (K' : Fin 3 → ℕ), (∀ ν, 1 ≤ K' ν) → ∀ ν, NeZero (K' ν * p) := fun K' h ν ↦
    ⟨Nat.mul_ne_zero (by have := h ν; omega) (by omega)⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = Function.update K 0 (R 0 * K 0) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = Function.update K₁ 1 (R 1 * K₁ 1) := ⟨_, rfl⟩
  obtain ⟨K₃, hK₃⟩ : ∃ K₃, K₃ = Function.update K₂ 2 (R 2 * K₂ 2) := ⟨_, rfl⟩
  have h1 : ∀ ν, 1 ≤ K₁ ν := fun ν ↦ by
    rcases eq_or_ne ν 0 with rfl | h
    · rw [hK₁, Function.update_self]; nlinarith [hK 0, hR 0]
    · rw [hK₁, Function.update_of_ne h]; exact hK ν
  have h2 : ∀ ν, 1 ≤ K₂ ν := fun ν ↦ by
    rcases eq_or_ne ν 1 with rfl | h
    · rw [hK₂, Function.update_self]; nlinarith [h1 1, hR 1]
    · rw [hK₂, Function.update_of_ne h]; exact h1 ν
  have h3 : ∀ ν, 1 ≤ K₃ ν := fun ν ↦ by
    rcases eq_or_ne ν 2 with rfl | h
    · rw [hK₃, Function.update_self]; nlinarith [h2 2, hR 2]
    · rw [hK₃, Function.update_of_ne h]; exact h2 ν
  have : ∀ ν, NeZero (K₁ ν * p) := hpos K₁ h1
  have : ∀ ν, NeZero (K₂ ν * p) := hpos K₂ h2
  have : ∀ ν, NeZero (K₃ ν * p) := hpos K₃ h3
  have hK3 : K₃ = fun ν ↦ R ν * K ν := by
    rw [hK₃, hK₂, hK₁]
    funext ν
    fin_cases ν <;> simp
  have hb1 := halfTorusFunctional_le_pow_of_eq_update p M hp 0 hK₁ (hR 0) (hK 0) hw hρ hr hO hC
  have hb2 := halfTorusFunctional_le_pow_of_eq_update p M hp 1 hK₂ (hR 1) (h1 1) hw hρ hr hO hC
  have hb3 := halfTorusFunctional_le_pow_of_eq_update p M hp 2 hK₃ (hR 2) (h2 2) hw hρ hr hO hC
  have hn1 := halfTorusFunctional_fold_nonneg p K₁ hw hρ M hr hO
  have hn2 := halfTorusFunctional_fold_nonneg p K₂ hw hρ M hr hO
  rewrite [← halfTorusFunctional_congr_sides p M hK3, Fin.prod_univ_three]
  calc halfTorusFunctional p K₃ w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K₃ κ O F)
      ≤ halfTorusFunctional p K₂ w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K₂ κ O F) ^ R 2 := hb3
    _ ≤ (halfTorusFunctional p K₁ w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K₁ κ O F) ^ R 1) ^ R 2 :=
        pow_le_pow_left₀ hn2 hb2 _
    _ ≤ ((halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ O F) ^ R 0) ^ R 1) ^
          R 2 := pow_le_pow_left₀ (pow_nonneg hn1 _) (pow_le_pow_left₀ hn1 hb1 _) _
    _ = _ := by rw [← pow_mul, ← pow_mul, mul_assoc]

end Iterate

/-! ### Truncation -/

section Truncate

variable (p : ℕ)

/-- **The truncation of an observable at the level `n`**: `max (-n) (min n O)`. -/
def halfCellTruncate (n : ℕ) (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ)
    (F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) : ℝ :=
  max (-(n : ℝ)) (min n (O F))

variable {p} {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}

theorem abs_halfCellTruncate_le (n : ℕ) (F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) :
    |halfCellTruncate n O F| ≤ |O F| := by
  unfold halfCellTruncate
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_le]
  exact ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg (O F)]) (neg_abs_le (O F))),
    max_le (by linarith [abs_nonneg (O F)]) ((min_le_right _ _).trans (le_abs_self (O F)))⟩

theorem abs_halfCellTruncate_le_n (n : ℕ) (F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) :
    |halfCellTruncate n O F| ≤ n := by
  unfold halfCellTruncate
  rw [abs_le]
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem halfCellTruncate_of_abs_le {n : ℕ} {F : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ}
    (h : |O F| ≤ n) : halfCellTruncate n O F = O F := by
  unfold halfCellTruncate
  rw [abs_le] at h
  rw [min_eq_right h.2, max_eq_right h.1]

/-- **Truncations of base-cell observables are base-cell observables.** -/
theorem IsHalfCellObservable.truncate (hO : IsHalfCellObservable p O) (n : ℕ) :
    IsHalfCellObservable p (halfCellTruncate n O) where
  eq_of_eqOn F F' h := by
    unfold halfCellTruncate
    rw [hO.eq_of_eqOn F F' h]
  measurable := measurable_const.max (measurable_const.min hO.measurable)
  growth := by
    obtain ⟨C, ε, hC, hε, hε2, hb⟩ := hO.growth
    exact ⟨C, ε, hC, hε, hε2, fun F ↦ (abs_halfCellTruncate_le n F).trans (hb F)⟩

/-- **The absolute value of a base-cell observable is a base-cell observable.** -/
theorem IsHalfCellObservable.abs (hO : IsHalfCellObservable p O) :
    IsHalfCellObservable p fun F ↦ |O F| where
  eq_of_eqOn F F' h := by rw [hO.eq_of_eqOn F F' h]
  measurable := continuous_abs.measurable.comp hO.measurable
  growth := by
    obtain ⟨C, ε, hC, hε, hε2, hb⟩ := hO.growth
    exact ⟨C, ε, hC, hε, hε2, fun F ↦ by rw [abs_abs]; exact hb F⟩

variable (p) {K : Fin 3 → ℕ} [∀ ν, NeZero (K ν * p)] {w : Fin 4 → ℝ} {ρ : ℝ} (M : ℝ) {r : ℝ}

/-- **The functionals of the truncations converge** by dominated convergence. -/
theorem tendsto_halfTorusFunctional_truncate (hr : 0 < r) (hO : IsHalfCellObservable p O) :
    Tendsto (fun n : ℕ ↦ halfTorusFunctional p K w ρ M r
        (fun F ↦ ∏ κ, halfCellCopy p K κ (halfCellTruncate n O) F)) atTop
      (𝓝 (halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ O F))) := by
  unfold halfTorusFunctional
  refine tendsto_integral_of_dominated_convergence _
    (fun n ↦ (integrable_photonFermionWeight_mul_prod_halfCellCopy p K w ρ M hr
      (O := fun _ ↦ halfCellTruncate n O) fun _ ↦ hO.truncate n).aestronglyMeasurable)
    (integrable_photonFermionWeight_mul_prod_halfCellCopy p K w ρ M hr
      (O := fun _ ↦ fun F ↦ |O F|) fun _ ↦ hO.abs)
    (fun n ↦ ae_of_all _ fun c ↦ ?_) (ae_of_all _ fun c ↦ ?_)
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (photonFermionWeight_nonneg _ _ _ _ _ _ c),
      Finset.abs_prod]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      fun κ _ ↦ abs_halfCellTruncate_le n _) (photonFermionWeight_nonneg _ _ _ _ _ _ c)
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (∑ κ, |halfCellCopy p K κ O (fieldStrength _ r 1 c)|)
    refine eventually_atTop.2 ⟨n₀, fun n hn ↦ ?_⟩
    dsimp only
    congr 1
    refine Finset.prod_congr rfl fun κ _ ↦ (halfCellTruncate_of_abs_le ?_).symm
    calc |O _| ≤ ∑ κ, |halfCellCopy p K κ O (fieldStrength _ r 1 c)| :=
          Finset.single_le_sum (f := fun κ ↦ |halfCellCopy p K κ O (fieldStrength _ r 1 c)|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ κ)
      _ ≤ n₀ := hn₀
      _ ≤ n := by exact_mod_cast hn

end Truncate

/-! ### The fold bound -/

section Fold

variable (p : ℕ) {w : Fin 4 → ℝ} {ρ : ℝ} (M : ℝ) {r : ℝ}
  {O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ}

/-- **The fold bound across side counts** ([VT] `eq:transfer-fold-upper`, iterated over the three
directions): for a base-cell observable `O`, odd `p ≥ 3`, side counts `K_μ ≥ 1` and factors
`R_μ ≥ 1`, `Z_{R K}[∏_κ O^{(κ)}] ≤ Z_K[∏_κ O^{(κ)}]^{∏_μ R_μ}`. The cell size is the source's:
`p = p_cell` odd ([VT] L449–451, [RR] L494–495) with `p_cell = 2 m_cell + 1`, `m_cell ≥ 7`
([RR] L607). -/
theorem halfTorusFunctional_fold_le (hpo : Odd p) (hp3 : 3 ≤ p) {K : Fin 3 → ℕ}
    (hK : ∀ ν, 1 ≤ K ν) {R : Fin 3 → ℕ} (hR : ∀ ν, 1 ≤ R ν) (hw : ∀ i, 0 < w i) (hρ : |ρ| < 1)
    (hr : 0 < r) (hO : IsHalfCellObservable p O) [∀ ν, NeZero (K ν * p)]
    [∀ ν, NeZero (R ν * K ν * p)] :
    halfTorusFunctional p (fun ν ↦ R ν * K ν) w ρ M r
        (fun F ↦ ∏ κ, halfCellCopy p (fun ν ↦ R ν * K ν) κ O F) ≤
      halfTorusFunctional p K w ρ M r (fun F ↦ ∏ κ, halfCellCopy p K κ O F) ^ (∏ ν, R ν) := by
  obtain ⟨L, hL⟩ : ∃ L, p = 2 * L + 3 := by
    obtain ⟨k, hk⟩ := hpo
    exact ⟨k - 1, by omega⟩
  refine le_of_tendsto_of_tendsto' (tendsto_halfTorusFunctional_truncate p M hr hO)
    ((tendsto_halfTorusFunctional_truncate p M hr hO).pow _) fun n ↦ ?_
  exact halfTorusFunctional_fold_le_of_bounded p M hL hK hR hw hρ hr (hO.truncate n)
    (abs_halfCellTruncate_le_n n)

end Fold

end AbelianGauge
