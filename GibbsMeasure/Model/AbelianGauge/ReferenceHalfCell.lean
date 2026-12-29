/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceCellCopy
public import GibbsMeasure.Model.AbelianGauge.ReferenceFluxSplit
public import GibbsMeasure.Model.AbelianGauge.ReferenceProducts
public import GibbsMeasure.Mathlib.Probability.Moments.HermiteGrowth

/-!
# The placed Wick probe as a base-cell observable

The Wick probe observable of the base cell `(0, p/2)³`,
`W_k(X̃₀) = e⁻ᵏ H_k(X̃₀; v_η) - c`, `X̃₀(G) = ∑_σ (f^η)_{[η]}(σ) G(σ)` (`probeWickObservable`), is a
base-cell observable in the sense of the half-cell chessboard (`IsHalfCellObservable`) once the
probe is placed inside the base cell:

* `support_plaquetteSample_subset_baseCellPlaquettes`: the plaquette sample of the placed probe
  lives on the base cell under the cell fit `r + 2η < (z + v)ᵢ`, `2((z + v)ᵢ + r + 3η) ≤ ηp`;
* `cellFit_of_placement`: the placement of [RR1] (`eq:cells-fit`, `D^buf + 3η ≤ ℓ_c`, `D^buf =
  2r + 4`, `|v + z - (ℓ_c/2)(1,1,1)|_∞ ≤ η/2`, `ℓ_c = ηp/2`) at mesh `η ≤ 1` gives the cell fit;
* `exists_placement`, `exists_odd_cellFit`: placements on `ηℤ³` and odd cell widths always exist
  (coordinatewise rounding), so `exists_isHalfCellObservable_probeWickObservable` holds for every
  probe of bounded support;
* `isHalfCellObservable_comp_tsum_mul`: a continuous function of polynomial growth of a pairing
  with a cochain supported on the base cell is a base-cell observable (Cauchy–Schwarz on the
  finite base cell, `one_add_sq_pow_le_exp`).

The torus expectations are ratios of the unnormalized functional
(`integral_cubicFieldLaw_eq_div`, `chamberPartition_eq_halfTorusFunctional`), and the expectation
of a product of probe Wick observables over a set `C` of cells is the functional of the product
of the cell copies of `W_k ∘ X̃₀` over `C` and of `1` off `C` (`integral_prod_probeWick_eq_div`,
from the copy compatibility `halfCellCopy_probeObservable`).

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), §3.1, L482–548, L586–638.
* [RR1] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`),
  L388–530 (`eq:cells-fit`, `eq:cells-probe-margin`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain Finset Real

namespace AbelianGauge

open RandomField

/-! ### The base cell is finite -/

theorem finite_baseCellPlaquettes (p : ℕ) : (baseCellPlaquettes p).Finite := by
  have hbox : (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc (0 : ℤ) p).Finite :=
    Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine ((hbox.prod (Set.finite_univ (α := Set.powersetCard (Fin 3) 2))).preimage
    (f := fun σ : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 ↦ (σ.site, σ.dirs))
    fun σ _ σ' _ h ↦ CubicalCell.ext (congrArg Prod.fst h) (congrArg Prod.snd h)).subset ?_
  intro σ hσ
  refine ⟨fun μ _ ↦ (show 0 ≤ σ.site μ ∧ σ.site μ ≤ (p : ℤ) from ?_), Set.mem_univ _⟩
  obtain ⟨h1, h2⟩ := hσ μ
  by_cases hμ : μ ∈ (σ.dirs : Finset (Fin 3))
  · obtain ⟨a, b⟩ := h1 hμ
    exact ⟨by omega, by omega⟩
  · obtain ⟨a, b⟩ := h2 hμ
    exact ⟨by omega, by omega⟩

/-! ### The placed probe lies in the base cell -/

/-- **The plaquette sample of the placed probe lives on the base cell** ([RR1] L508–530): for a
probe supported in `‖y - z‖ ≤ r` placed by `v` with `r + 2η < (z + v)ᵢ` and
`2((z + v)ᵢ + r + 3η) ≤ ηp`, every plaquette with a nonzero sample lies in `(0, p/2)³`. -/
theorem support_plaquetteSample_subset_baseCellPlaquettes {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} {r : ℝ} (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η)
    {p : ℕ} {v : ProbeSpace}
    (hcell : ∀ i, r + 2 * η < z i + v i ∧ 2 * (z i + v i + r + 3 * η) ≤ η * p) :
    Function.support (plaquetteSample η (probeTest η (translateForm v β))) ⊆
      baseCellPlaquettes p := by
  intro σ hσ
  have hg : ∀ μ ν y, probeTest η (translateForm v β) μ ν y ≠ 0 → ‖y - (z + v)‖ ≤ r + η := by
    intro μ ν y hy
    by_contra h
    exact hy (probeTest_eq_zero_of_far (translateForm_support hβ v) hη.le μ ν (lt_of_not_ge h))
  have hs := norm_latticePoint_sub_le_of_plaquetteSample_ne_zero hg hη.le hσ
  have hi : ∀ i, 0 < σ.site i ∧ 2 * (σ.site i + 1) ≤ p := by
    intro i
    have h1 : |η * σ.site i - (z i + v i)| ≤ r + η + η :=
      (norm_le_pi_norm (latticePoint η σ.site - (z + v)) i).trans hs
    obtain ⟨h1l, h1r⟩ := abs_le.1 h1
    obtain ⟨hl, hu⟩ := hcell i
    constructor
    · have : (0 : ℝ) < σ.site i := by
        by_contra h
        push Not at h
        nlinarith
      exact_mod_cast this
    · have h2 : η * (2 * ((σ.site i : ℝ) + 1)) ≤ η * p := by nlinarith
      have : (2 : ℝ) * ((σ.site i : ℝ) + 1) ≤ p := le_of_mul_le_mul_left h2 hη
      exact_mod_cast this
  intro μ
  obtain ⟨h0, h1⟩ := hi μ
  exact ⟨fun _ ↦ ⟨by omega, h1⟩, fun _ ↦ ⟨by omega, by omega⟩⟩

/-- **The placement of [RR1] fits the probe into the base cell** (L500–515): the fit
`D^buf + 3η ≤ ℓ_c` with `D^buf = 2r + 4`, `ℓ_c = ηp/2`, and the placement
`|v + z - (ℓ_c/2)(1,1,1)|_∞ ≤ η/2`, at mesh `η ≤ 1`. -/
theorem cellFit_of_placement {z v : ProbeSpace} {r η : ℝ} {p : ℕ} (hη1 : η ≤ 1)
    (hfit : 2 * r + 4 + 3 * η ≤ η * p / 2) (hv : ∀ i, |v i + z i - η * p / 4| ≤ η / 2) (i : Fin 3) :
    r + 2 * η < z i + v i ∧ 2 * (z i + v i + r + 3 * η) ≤ η * p := by
  obtain ⟨h1, h2⟩ := abs_le.1 (hv i)
  constructor <;> linarith

/-- **Placements exist** ([RR1] L507, coordinatewise rounding): some `v ∈ ηℤ³` has
`|v + z - c|_∞ ≤ η/2`. -/
theorem exists_placement (z c : ProbeSpace) {η : ℝ} (hη : 0 < η) :
    ∃ x : ProbeLattice, ∀ i, |latticePoint η x i + z i - c i| ≤ η / 2 := by
  refine ⟨fun i ↦ round ((c i - z i) / η), fun i ↦ ?_⟩
  have h := abs_sub_round ((c i - z i) / η)
  have he : latticePoint η (fun i ↦ round ((c i - z i) / η)) i + z i - c i =
      -(η * ((c i - z i) / η - round ((c i - z i) / η))) := by
    simp only [latticePoint]
    field_simp
    ring
  rw [he, abs_neg, abs_mul, abs_of_pos hη]
  nlinarith

/-- **Odd cell widths fitting a probe exist**: `2r + 4 + 3η ≤ ηp/2` for some odd `p`. -/
theorem exists_odd_cellFit (r : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ p : ℕ, Odd p ∧ 2 * r + 4 + 3 * η ≤ η * p / 2 := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * r + 4 + 3 * η) / η)
  refine ⟨2 * N + 1, odd_two_mul_add_one N, ?_⟩
  rw [div_le_iff₀ hη] at hN
  push_cast
  nlinarith

/-! ### Base-cell observables of the probe -/

/-- **Functions of polynomial growth of a pairing with a base-cell cochain are base-cell
observables**: Cauchy–Schwarz on the finite base cell and `(1 + x²)ᵐ ≤ t⁻ᵐ e^{m t x²}` give the
growth `C e^{(1/4) ∑_{base cell} G²}`. -/
theorem isHalfCellObservable_comp_tsum_mul {p : ℕ} {s : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ}
    (hs : Function.support s ⊆ baseCellPlaquettes p) {W : ℝ → ℝ} (hW : Continuous W) {B : ℝ}
    {m : ℕ} (hWb : ∀ x, |W x| ≤ B * (1 + x ^ 2) ^ m) :
    IsHalfCellObservable p fun G ↦ W (∑' σ, s σ * G σ) := by
  classical
  set S := (finite_baseCellPlaquettes p).toFinset
  have hmem : ∀ σ, σ ∈ S ↔ σ ∈ baseCellPlaquettes p := fun σ ↦ Set.Finite.mem_toFinset _
  have key : ∀ G : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ,
      ∑' σ, s σ * G σ = ∑ σ ∈ S, s σ * G σ := by
    intro G
    refine tsum_eq_sum fun σ hσ ↦ ?_
    have : s σ = 0 := by
      by_contra h
      exact hσ ((hmem σ).2 (hs h))
    rw [this, zero_mul]
  have hQ : ∀ G : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ,
      ∑' σ, (baseCellPlaquettes p).indicator (G · ^ 2) σ = ∑ σ ∈ S, G σ ^ 2 := by
    intro G
    rw [tsum_eq_sum (s := S) fun σ hσ ↦ Set.indicator_of_notMem (mt (hmem σ).2 hσ) _]
    exact sum_congr rfl fun σ hσ ↦ Set.indicator_of_mem ((hmem σ).1 hσ) _
  have hB : 0 ≤ B := by
    have := (abs_nonneg _).trans (hWb 0)
    simpa using this
  set Sq := ∑ σ ∈ S, s σ ^ 2
  have hSq : 0 ≤ Sq := sum_nonneg fun _ _ ↦ sq_nonneg _
  set t : ℝ := 1 / (4 * (m + 1) * (Sq + 1))
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hmt : (m : ℝ) * t * Sq ≤ 1 / 4 := by
    have e : (m : ℝ) * t * Sq = m * Sq / (4 * ((m + 1) * (Sq + 1))) := by
      simp only [t]; field_simp
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨fun F F' h ↦ ?_, ?_, B * (t ^ m)⁻¹, 1 / 4, by positivity, by norm_num, by norm_num,
    fun G ↦ ?_⟩
  · rw [key, key]
    exact congrArg W (sum_congr rfl fun σ hσ ↦ by rw [h σ ((hmem σ).1 hσ)])
  · have hmeas : Measurable fun G : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦
        ∑' σ, s σ * G σ := by
      rw [show (fun G : CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ ↦ ∑' σ, s σ * G σ) =
        fun G ↦ ∑ σ ∈ S, s σ * G σ from funext key]
      exact Finset.measurable_sum _ fun σ _ ↦ (measurable_pi_apply σ).const_mul _
    exact hW.measurable.comp hmeas
  · rw [key, hQ]
    set x := ∑ σ ∈ S, s σ * G σ
    set Q := ∑ σ ∈ S, G σ ^ 2
    have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcs : x ^ 2 ≤ Sq * Q := sum_mul_sq_le_sq_mul_sq S s G
    have hexp : Real.exp (m * t * x ^ 2) ≤ Real.exp ((1 / 2 - 1 / 4) * Q) := by
      refine Real.exp_le_exp.2 ?_
      have hmt0 : 0 ≤ (m : ℝ) * t := by positivity
      calc (m : ℝ) * t * x ^ 2 ≤ m * t * (Sq * Q) := mul_le_mul_of_nonneg_left hcs hmt0
        _ = (m * t * Sq) * Q := by ring
        _ ≤ 1 / 4 * Q := mul_le_mul_of_nonneg_right hmt hQ0
        _ = (1 / 2 - 1 / 4) * Q := by norm_num
    calc |W x| ≤ B * (1 + x ^ 2) ^ m := hWb x
      _ ≤ B * ((t ^ m)⁻¹ * Real.exp (m * t * x ^ 2)) :=
          mul_le_mul_of_nonneg_left (one_add_sq_pow_le_exp ht ht1 m x) hB
      _ ≤ B * ((t ^ m)⁻¹ * Real.exp ((1 / 2 - 1 / 4) * Q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by positivity)) hB
      _ = B * (t ^ m)⁻¹ * Real.exp ((1 / 2 - 1 / 4) * Q) := by ring

/-- **The Wick probe observable of the base cell** `W_k(X̃₀) = e⁻ᵏ H_k(X̃₀; v_η) - c`, with
`X̃₀(G) = ∑_σ (f^η)_{[η]}(σ) G(σ)` the probe observable of the placed probe `τ_v β` on the
covering lattice ([VT] `eq:transfer-Wick-data`). -/
def probeWickObservable (η : ℝ) (v : ProbeSpace) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ)
    (e c : ℝ) (k : ℕ) : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ := fun G ↦
  e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
    (∑' σ, plaquetteSample η (probeTest η (translateForm v β)) σ * G σ) - c

/-- **The placed Wick probe is a base-cell observable**, for every degree `k`. -/
theorem isHalfCellObservable_probeWickObservable {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} {r : ℝ} (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η)
    {p : ℕ} {v : ProbeSpace}
    (hcell : ∀ i, r + 2 * η < z i + v i ∧ 2 * (z i + v i + r + 3 * η) ≤ η * p) (e c : ℝ)
    (k : ℕ) : IsHalfCellObservable p (probeWickObservable η v β e c k) := by
  obtain ⟨B, hB, hHB⟩ := exists_abs_scaledHermite_le k (latticeVariance η β)
  refine isHalfCellObservable_comp_tsum_mul (B := |e⁻¹ ^ k| * B + |c|) (m := k)
    (support_plaquetteSample_subset_baseCellPlaquettes hβ hη hcell)
    (W := fun x ↦ e⁻¹ ^ k * scaledHermite k (latticeVariance η β) x - c)
    ((continuous_const.mul (continuous_scaledHermite k _)).sub continuous_const) fun x ↦ ?_
  have h1 : 1 ≤ (1 + x ^ 2) ^ k := one_le_pow₀ (by nlinarith [sq_nonneg x])
  calc |e⁻¹ ^ k * scaledHermite k (latticeVariance η β) x - c|
      ≤ |e⁻¹ ^ k| * |scaledHermite k (latticeVariance η β) x| + |c| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ |e⁻¹ ^ k| * (B * (1 + x ^ 2) ^ k) + |c| * (1 + x ^ 2) ^ k := by
        gcongr
        · exact hHB x
        · exact le_mul_of_one_le_right (abs_nonneg _) h1
    _ = (|e⁻¹ ^ k| * B + |c|) * (1 + x ^ 2) ^ k := by ring

/-- **Witness**: every probe of bounded support, placed on `ηℤ³` at the centre of the base cell
of a fitting odd width, is a base-cell observable, at every mesh `η ≤ 1`. -/
theorem exists_isHalfCellObservable_probeWickObservable {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    {z : ProbeSpace} {r : ℝ} (hβ : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (e c : ℝ) (k : ℕ) :
    ∃ p : ℕ, Odd p ∧ ∃ x : ProbeLattice,
      IsHalfCellObservable p (probeWickObservable η (latticePoint η x) β e c k) := by
  obtain ⟨p, hp, hfit⟩ := exists_odd_cellFit r hη
  obtain ⟨x, hx⟩ := exists_placement z (fun _ ↦ η * p / 4) hη
  refine ⟨p, hp, x, isHalfCellObservable_probeWickObservable hβ hη
    (cellFit_of_placement hη1 hfit hx) e c k⟩

/-! ### The torus expectations as ratios of the functional -/

variable (p K' : ℕ) [NeZero (K' * p)]

/-- **The partition function is the functional of `1`**. -/
theorem chamberPartition_eq_halfTorusFunctional (q : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) :
    chamberPartition (K' * p) q Matrix.pauli w ρ M =
      halfTorusFunctional p (fun _ ↦ K') w ρ M (2 * π / q) 1 := by
  rw [chamberPartition, toReal_shiftedPartition_photonFermion_zero, halfTorusFunctional]
  simp only [Pi.one_apply, mul_one]

/-- **Torus expectations are ratios of the functional**: `E[G] = Z[G] / Z[1]`. -/
theorem integral_cubicFieldLaw_eq_div (w : Fin 4 → ℝ) (ρ μ q : ℝ)
    {G : (CubicalCell (∀ _ : Fin 3, ZMod (K' * p)) (Fin 3) 2 → ℝ) → ℝ} (hG : Measurable G) :
    ∫ F, G F ∂cubicFieldLaw (K' * p) w ρ μ q =
      halfTorusFunctional p (fun _ ↦ K') w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q) G /
        halfTorusFunctional p (fun _ ↦ K') w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q) 1 := by
  rw [cubicFieldLaw, integral_map measurable_fieldStrength.aemeasurable hG.aestronglyMeasurable,
    integral_chamberLaw, halfTorusFunctional, halfTorusFunctional, smul_eq_mul, inv_mul_eq_div]
  simp only [smul_eq_mul, Pi.one_apply, mul_one]

omit [NeZero (K' * p)] in
/-- **The copy of the Wick probe in the cell `κ`** is the Wick probe of the cell `κ`. -/
theorem halfCellCopy_probeWickObservable {η : ℝ} (hη : 0 < η) (v : ProbeSpace)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (e c : ℝ) (k : ℕ)
    (κ : ∀ _ : Fin 3, Fin (2 * K')) (F : CubicalCell (∀ _ : Fin 3, ZMod (K' * p)) (Fin 3) 2 → ℝ) :
    halfCellCopy p (fun _ ↦ K') κ (probeWickObservable η v β e c k) F =
      e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
        (pairing (referenceCellSample (K' * p) p η v β fun i ↦ κ i) F) - c :=
  halfCellCopy_probeObservable p K' hη v hsupp κ
    (fun x ↦ e⁻¹ ^ k * scaledHermite k (latticeVariance η β) x - c) F

/-- **The expectation of a product of Wick probes over a set of cells** is the functional of the
product of the cell copies of the Wick probe on `C` and of `1` off `C`, over `Z[1]`. -/
theorem integral_prod_probeWick_eq_div {η : ℝ} (hη : 0 < η) (v : ProbeSpace)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (e c : ℝ) (k : ℕ) (w : Fin 4 → ℝ)
    (ρ μ q : ℝ) (C : Finset (∀ _ : Fin 3, Fin (2 * K'))) :
    ∫ F, ∏ κ ∈ C, (e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
        (pairing (referenceCellSample (K' * p) p η v β fun i ↦ κ i) F) - c)
          ∂cubicFieldLaw (K' * p) w ρ μ q =
      halfTorusFunctional p (fun _ ↦ K') w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q)
          (fun F ↦ ∏ κ, halfCellCopy p (fun _ ↦ K') κ
            (if κ ∈ C then probeWickObservable η v β e c k else fun _ ↦ 1) F) /
        halfTorusFunctional p (fun _ ↦ K') w ρ (μ + ρ / 2 * ∑ i, w i) (2 * π / q) 1 := by
  classical
  have hG : Measurable fun F : CubicalCell (∀ _ : Fin 3, ZMod (K' * p)) (Fin 3) 2 → ℝ ↦
      ∏ κ ∈ C, (e⁻¹ ^ k * scaledHermite k (latticeVariance η β)
        (pairing (referenceCellSample (K' * p) p η v β fun i ↦ κ i) F) - c) :=
    Finset.measurable_prod _ fun κ _ ↦
      (((continuous_const.mul (continuous_scaledHermite k _)).sub continuous_const).measurable).comp
        (measurable_pairing _)
  rw [integral_cubicFieldLaw_eq_div p K' w ρ μ q hG]
  congr 2
  funext F
  rw [← Fintype.prod_ite_mem C]
  refine Finset.prod_congr rfl fun κ _ ↦ ?_
  split_ifs
  · exact (halfCellCopy_probeWickObservable p K' hη v hsupp e c k κ F).symm
  · rfl

end AbelianGauge
