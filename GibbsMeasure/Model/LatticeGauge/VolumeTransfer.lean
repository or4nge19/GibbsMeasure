/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MirrorSource
public import GibbsMeasure.Mathlib.Analysis.Analytic.IntegralCExp
public import GibbsMeasure.Mathlib.Analysis.Complex.Counterterm

/-!
# Volume transfer on the Wilson torus

[Y] Theorem 6.13 compares the connected correlations `∂_{z₁} ⋯ ∂_{zₙ} log Z_m(w_z)` of a source
`w_z = ∑ᵢ zᵢ Fᵢ` on two Wilson tori, the large `T_m` and the small `T_{m'}`, with a bound
independent of both volumes. This file assembles it on the cubic tori `(ℤ/2Nℓ)^{d+1}` of spacing
`ε`, tiled by the cells of `ℓ = r + 1` sites, from

* **Step 1**, the chessboard estimate ([Y] (6.14), `norm_torusPartition_div_le`): for a source
  vanishing off the open cell `(0, εℓ)^{d+1}`,
  `‖Z(w)‖ / Z(0) ≤ (Z(W) / Z(0))^{1/|𝒞|}`, `W` the mirror periodisation of `w` and
  `|𝒞| = (2N)^{d+1}`
  (`norm_integral_mul_exp_pow_le_of_cellLinks_cellCopy` with the copies identified with the mirror
  copies, `periodisedWeight_rectBarycentre`);
* **Step 2**, the trace inequality ([Y] (6.15), `re_torusPartition_rpow_le`):
  `Z_m(W)^{1/|𝒞_m|} ≤ Z_{m'}(W)^{1/|𝒞_{m'}|}` (`re_torusPartition_le_pow_of_eq_smul`, the mirror
  periodisation satisfying (M1) and (M2));
* **Steps 3–5**, `norm_iteratedFDeriv_log_sub_log_le_of_transfer`, with the counterterm (6.17)
  formed on the small torus from Bałaban's local terms and the face comparison (6.19) from their
  locality (`re_sub_re_le_face`).

The generating functions are entire in the sources (`analyticOnNhd_torusPartition`), and
`Z(0) > 0` (`torusPartition_zero`).

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §6.1–§6.4, Theorem 6.13, (6.12)–(6.20).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped ComplexConjugate

namespace LatticeGauge

variable {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n']
  (ρ : G →* unitaryGroup n' ℂ) (β : ℝ)

/-! ### The sourced Wilson weight as a Wilson weight times a source exponential -/

/-- **The plaquette energy** `a(g) = n - Re tr ρ(g)` ([Y]'s `a_p`, for the unnormalised trace). -/
def plaquetteEnergy (g : G) : ℝ :=
  Fintype.card n' - RCLike.re (trace (ρ g : Matrix n' n' ℂ))

theorem plaquetteEnergy_inv (g : G) : plaquetteEnergy ρ g⁻¹ = plaquetteEnergy ρ g := by
  have := bondWeight_inv ρ 1 g
  simp only [bondWeight, one_mul, Real.exp_eq_exp] at this
  simp only [plaquetteEnergy, this]

theorem plaquetteEnergy_conj (c g : G) : plaquetteEnergy ρ (c * g * c⁻¹) = plaquetteEnergy ρ g := by
  have := bondWeight_conj ρ 1 c⁻¹ g
  simp only [bondWeight, one_mul, Real.exp_eq_exp, inv_inv] at this
  simp only [plaquetteEnergy, this]

theorem measurable_plaquetteEnergy [MeasurableSpace G]
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j) :
    Measurable (plaquetteEnergy ρ) := by
  refine measurable_const.sub (RCLike.measurable_re.comp ?_)
  simp only [trace, diag_apply]
  exact Finset.measurable_sum _ fun i _ ↦ hρ i i

theorem abs_plaquetteEnergy_le (g : G) : |plaquetteEnergy ρ g| ≤ 2 * Fintype.card n' := by
  have h := abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ g))
  rw [plaquetteEnergy, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- The sourced weight is the source exponential times a positive multiple of the bond weight. -/
theorem sourceWeight_eq_exp_mul (w : ℂ) (g : G) :
    sourceWeight ρ β w g = Complex.exp (w * plaquetteEnergy ρ g) *
      ((Real.exp (-β * Fintype.card n') * bondWeight ρ β g : ℝ) : ℂ) := by
  rw [sourceWeight, bondWeight, ← Real.exp_add, Complex.ofReal_exp, ← Complex.exp_add,
    plaquetteEnergy]
  congr 1
  push_cast
  ring

variable {d : ℕ}

/-- **The Wilson weight of the torus** `e^{β ∑_p Re tr ρ(U_p)}`. -/
def torusWilsonWeight (𝔫 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)]
    (U : LatticeLink (RectTorus 𝔫) (Fin (d + 1)) → G) : ℝ :=
  Real.exp (β * ∑ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)),
    RCLike.re (trace (ρ (plaquetteHolonomy (rectUnit 𝔫) U p) : Matrix n' n' ℂ)))

theorem torusWilsonWeight_pos (𝔫 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)]
    (U : LatticeLink (RectTorus 𝔫) (Fin (d + 1)) → G) : 0 < torusWilsonWeight ρ β 𝔫 U :=
  Real.exp_pos _

/-- **The sourced partition function is a Wilson integral of the source exponential**:
`Z(W) = e^{-βn|P|} ∫ e^{A(W)} e^{β ∑_p Re tr ρ(U_p)}`, `A(W, U) = ∑_p W(x_p) a(U_p)`. -/
theorem torusPartition_eq_integral [MeasurableSpace G] (ε : ℝ) (W : (Fin (d + 1) → ℝ) → ℂ)
    (ν : Measure G) (𝔫 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)] :
    torusPartition ρ β ε W ν 𝔫 =
      ((Real.exp (-β * Fintype.card n') ^
          Fintype.card (LatticePlaquette (RectTorus 𝔫) (Fin (d + 1))) : ℝ) : ℂ) *
        ∫ U, Complex.exp (plaquetteSource (rectUnit 𝔫) (plaquetteEnergy ρ)
          (fun p ↦ W (rectBarycentre ε p)) U) * (torusWilsonWeight ρ β 𝔫 U : ℂ)
          ∂Measure.pi fun _ ↦ ν := by
  rw [torusPartition, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  simp only [torusWeight, sourceWeight_eq_exp_mul, Finset.prod_mul_distrib,
    ← Complex.exp_sum, plaquetteSource, torusWilsonWeight, Complex.ofReal_mul]
  rw [Finset.prod_const, Finset.card_univ]
  have hb : ∏ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)),
      (bondWeight ρ β (plaquetteHolonomy (rectUnit 𝔫) U p) : ℂ) =
      (Real.exp (β * ∑ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)),
        RCLike.re (trace (ρ (plaquetteHolonomy (rectUnit 𝔫) U p) : Matrix n' n' ℂ))) : ℂ) := by
    rw [Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
    rfl
  rw [hb]
  push_cast
  ring

/-! ### The partition function at zero source, and analyticity in the sources -/

section Analytic

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
  (ν : Measure G) [IsProbabilityMeasure ν] (𝔫 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)]

include hρ in
theorem measurable_torusWilsonWeight : Measurable (torusWilsonWeight ρ β 𝔫) := by
  refine Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun p _ ↦
    RCLike.measurable_re.comp ?_))
  simp only [trace, diag_apply]
  exact Finset.measurable_sum _ fun i _ ↦ (hρ i i).comp (measurable_plaquetteHolonomy _ p)

include hρ in
theorem integrable_torusWilsonWeight :
    Integrable (torusWilsonWeight ρ β 𝔫) (Measure.pi fun _ : LatticeLink (RectTorus 𝔫)
      (Fin (d + 1)) ↦ ν) := by
  refine Integrable.of_bound (measurable_torusWilsonWeight ρ β hρ 𝔫).aestronglyMeasurable
    (Real.exp (|β| * ∑ _p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)),
      (Fintype.card n' : ℝ))) (Filter.Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs, torusWilsonWeight, abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun p _ ↦ UnitaryGroup.abs_re_trace_le_card _)) (abs_nonneg β)

omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure ν] in
/-- **The partition function at zero source** is the positive multiple
`e^{-βn|P|} ∫ e^{β ∑_p Re tr ρ(U_p)}` of the Wilson integral. -/
theorem torusPartition_zero (ε : ℝ) :
    torusPartition ρ β ε 0 ν 𝔫 =
      ((Real.exp (-β * Fintype.card n') ^
          Fintype.card (LatticePlaquette (RectTorus 𝔫) (Fin (d + 1))) *
        ∫ U, torusWilsonWeight ρ β 𝔫 U ∂Measure.pi fun _ ↦ ν : ℝ) : ℂ) := by
  rw [torusPartition_eq_integral, Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 2
  funext U
  simp [plaquetteSource]

include hρ in
theorem re_torusPartition_zero_pos (ε : ℝ) : 0 < (torusPartition ρ β ε 0 ν 𝔫).re := by
  rw [torusPartition_zero, Complex.ofReal_re]
  exact mul_pos (pow_pos (Real.exp_pos _) _)
    (integral_exp_pos (integrable_torusWilsonWeight ρ β hρ ν 𝔫))

include hρ in
/-- **The generating function is entire in the sources**: `z ↦ Z(∑ᵢ zᵢ Fᵢ)` is analytic on
`ℂⁿ` for real sources `Fᵢ`. -/
theorem analyticOnNhd_torusPartition (ε : ℝ) {n : ℕ} (F : Fin n → (Fin (d + 1) → ℝ) → ℝ) :
    AnalyticOnNhd ℂ (fun z : Fin n → ℂ ↦
      torusPartition ρ β ε (fun x ↦ ∑ i, z i * (F i x : ℂ)) ν 𝔫) Set.univ := by
  set V : Fin n → (LatticeLink (RectTorus 𝔫) (Fin (d + 1)) → G) → ℂ := fun i U ↦
    ∑ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)),
      (F i (rectBarycentre ε p) : ℂ) * (plaquetteEnergy ρ (plaquetteHolonomy (rectUnit 𝔫) U p) : ℂ)
  have hVm : ∀ i, AEStronglyMeasurable (V i) (Measure.pi fun _ ↦ ν) := fun i ↦
    (Finset.measurable_sum _ fun p _ ↦ measurable_const.mul (Complex.measurable_ofReal.comp
      ((measurable_plaquetteEnergy ρ hρ).comp
        (measurable_plaquetteHolonomy _ p)))).aestronglyMeasurable
  have hC : ∀ i U, ‖V i U‖ ≤ ∑ i', ∑ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)),
      |F i' (rectBarycentre ε p)| * (2 * Fintype.card n') := fun i U ↦ by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ ↦ ?_).trans
      (Finset.single_le_sum (f := fun i' ↦ ∑ p : LatticePlaquette (RectTorus 𝔫) (Fin (d + 1)),
        |F i' (rectBarycentre ε p)| * (2 * Fintype.card n'))
        (fun i' _ ↦ Finset.sum_nonneg fun p _ ↦ by positivity) (Finset.mem_univ i)))
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_plaquetteEnergy_le ρ _) (abs_nonneg _)
  have h := analyticOnNhd_integral_mul_exp (ν := Measure.pi fun _ ↦ ν)
    (integrable_torusWilsonWeight ρ β hρ ν 𝔫).ofReal hVm hC
  have heq : (fun z : Fin n → ℂ ↦ torusPartition ρ β ε (fun x ↦ ∑ i, z i * (F i x : ℂ)) ν 𝔫) =
      fun z ↦ ((Real.exp (-β * Fintype.card n') ^
          Fintype.card (LatticePlaquette (RectTorus 𝔫) (Fin (d + 1))) : ℝ) : ℂ) *
        ∫ U, (torusWilsonWeight ρ β 𝔫 U : ℂ) * Complex.exp (∑ i, z i * V i U)
          ∂Measure.pi fun _ ↦ ν := by
    funext z
    rw [torusPartition_eq_integral]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    simp only [plaquetteSource, V, Finset.sum_mul, Finset.mul_sum]
    rw [mul_comm, Finset.sum_comm]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [heq]
  exact analyticOnNhd_const.mul h

end Analytic

/-! ### Step 1: the chessboard estimate with the mirror-periodised source -/

/-- The holonomy of a plaquette depends only on its links. -/
theorem plaquetteHolonomy_congr_links {X ι : Type*} [AddCommGroup X] [DecidableEq X]
    [LinearOrder ι] {e : ι → X}
    {U U' : LatticeLink X ι → G} {p : LatticePlaquette X ι} (h : ∀ l ∈ p.links e, U l = U' l) :
    plaquetteHolonomy e U p = plaquetteHolonomy e U' p := by
  simp only [plaquetteHolonomy, squareHolonomy]
  rw [h _ (by simp [LatticePlaquette.mem_links]), h _ (by simp [LatticePlaquette.mem_links]),
    h _ (by simp [LatticePlaquette.mem_links]), h _ (by simp [LatticePlaquette.mem_links])]

/-- **The links of a plaquette in a cell are links of the cell.** -/
theorem mem_cellLinks_of_corners_subset {N ℓ D : ℕ} {c : Fin d → ZMod (2 * N)}
    {p : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d)}
    (hp : p.corners (Pi.single · 1) ⊆ cellCore ℓ D c) {l : LatticeLink _ (Fin d)}
    (hl : l ∈ p.links (Pi.single · 1)) : l ∈ cellLinks ℓ c := by
  have hc : ∀ z ∈ p.corners (Pi.single · 1), ∃ r : Fin d → Fin ℓ,
      z = fun m ↦ MeasureTheory.GibbsMeasure.blockSite N ℓ (c m) (r m) := fun z hz ↦ by
    obtain ⟨r, -, hr⟩ := hp hz
    exact ⟨r, hr⟩
  have hcor : ∀ z, z ∈ ({p.site, p.site + Pi.single p.dir1 1, p.site + Pi.single p.dir2 1,
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1} : Set _) →
      z ∈ p.corners (Pi.single · 1) := fun z hz ↦ by rwa [corners_eq]
  rw [LatticePlaquette.mem_links] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · obtain ⟨r, hr⟩ := hc _ (hcor p.site (by simp))
    obtain ⟨r', hr'⟩ := hc _ (hcor (p.site + Pi.single p.dir1 1) (by simp))
    exact ⟨r, r', hr, hr'⟩
  · obtain ⟨r, hr⟩ := hc _ (hcor (p.site + Pi.single p.dir1 1) (by simp))
    obtain ⟨r', hr'⟩ := hc _ (hcor (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) (by simp))
    exact ⟨r, r', hr, hr'⟩
  · obtain ⟨r, hr⟩ := hc _ (hcor (p.site + Pi.single p.dir2 1) (by simp))
    obtain ⟨r', hr'⟩ := hc _ (hcor (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) (by simp))
    refine ⟨r, r', hr, ?_⟩
    rw [← hr', add_right_comm]
  · obtain ⟨r, hr⟩ := hc _ (hcor p.site (by simp))
    obtain ⟨r', hr'⟩ := hc _ (hcor (p.site + Pi.single p.dir2 1) (by simp))
    exact ⟨r, r', hr, hr'⟩

section Chessboard

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] {N r : ℕ} [NeZero N]

include hρ in
/-- **[Y] (6.14): the chessboard estimate for a source in a cell.** On the cubic torus
`(ℤ/2N(r+1))^{d+1}` of spacing `ε`, tiled by the cells of `r + 1` sites, for `β ≥ 0` and a source
`w` vanishing off the open cell `(0, ε (r + 1))^{d+1}`,
`‖Z(w)‖ / Z(0) ≤ (Z(W) / Z(0))^{1/|𝒞|}`, `|𝒞| = (2N)^{d+1}`, with `W` the mirror periodisation
of `w` ([Y] (6.13)): Proposition 6.2 (i) for `F = e^{𝒪(w)}`, whose copies multiply to
`e^{𝒪(W)}`. -/
theorem norm_torusPartition_div_le (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) {w : (Fin (d + 1) → ℝ) → ℂ}
    (hw : ∀ y, w y ≠ 0 → ∀ μ, 0 < y μ ∧ y μ < ε * (r + 1)) :
    ‖torusPartition ρ β ε w ν (fun _ : Fin (d + 1) ↦ 2 * (N * (r + 1)))‖ /
        (torusPartition ρ β ε 0 ν (fun _ : Fin (d + 1) ↦ 2 * (N * (r + 1)))).re ≤
      ((torusPartition ρ β ε (mirrorPeriodise (ε * (r + 1)) w) ν
          (fun _ : Fin (d + 1) ↦ 2 * (N * (r + 1)))).re /
        (torusPartition ρ β ε 0 ν (fun _ : Fin (d + 1) ↦ 2 * (N * (r + 1)))).re) ^
        (1 / ((2 * N) ^ (d + 1) : ℕ) : ℝ) := by
  set 𝔫 : Fin (d + 1) → ℕ := fun _ ↦ 2 * (N * (r + 1)) with h𝔫
  have hw' : ∀ y, w y ≠ 0 → ∀ μ, 0 < y μ ∧ y μ < ε * ((r + 1 : ℕ) : ℝ) := by
    push_cast
    exact hw
  set κ : ℝ := Real.exp (-β * Fintype.card n') ^
    Fintype.card (LatticePlaquette (RectTorus 𝔫) (Fin (d + 1))) with hκ
  have hκpos : 0 < κ := pow_pos (Real.exp_pos _) _
  set v : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * (r + 1)))) (Fin (d + 1)) → ℂ :=
    fun p ↦ w (rectBarycentre (𝔫 := 𝔫) ε p) with hv
  set F : (LatticeLink (Fin (d + 1) → ZMod (2 * (N * (r + 1)))) (Fin (d + 1)) → G) → ℂ :=
    fun U ↦ Complex.exp (plaquetteSource (Pi.single · 1) (plaquetteEnergy ρ) v U) with hFdef
  have hFm : Measurable F := Complex.measurable_exp.comp (Finset.measurable_sum _ fun p _ ↦
    measurable_const.mul (Complex.measurable_ofReal.comp
      ((measurable_plaquetteEnergy ρ hρ).comp (measurable_plaquetteHolonomy _ p))))
  have hFc : DependsOn F (cellLinks (r + 1) (0 : Fin (d + 1) → ZMod (2 * N))) := by
    intro U U' hUU'
    simp only [hFdef, plaquetteSource]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : v p = 0
    · rw [hp, zero_mul, zero_mul]
    · have hc := corners_subset_cellCore_zero_of_rectBarycentre hε (hw' _ hp)
      rw [plaquetteHolonomy_congr_links fun l hl ↦ hUU' l (mem_cellLinks_of_corners_subset hc hl)]
  have hFC : ∀ U, ‖F U‖ ≤ Real.exp (∑ p, ‖v p‖ * (2 * Fintype.card n')) := fun U ↦ by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun p _ ↦ ?_)))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_plaquetteEnergy_le ρ _) (norm_nonneg _)
  have h := norm_integral_mul_exp_pow_le_of_cellLinks_cellCopy (ν := ν) ρ hρ hβ 0 hFm hFc hFC
  -- the product of the copies is the exponential of the mirror-periodised source
  have hcopy : ∀ U, ∏ c, cellCopy (r + 1) 0 c F U =
      Complex.exp (plaquetteSource (Pi.single · 1) (plaquetteEnergy ρ)
        (fun p ↦ mirrorPeriodise (ε * (r + 1)) w (rectBarycentre (𝔫 := 𝔫) ε p)) U) := fun U ↦ by
    rw [prod_cellCopy_exp_plaquetteSource 0 (plaquetteEnergy_conj ρ) (plaquetteEnergy_inv ρ)]
    congr 2
    funext p
    rw [periodisedWeight_rectBarycentre hε hw' p]
    push_cast
    rfl
  simp only [hcopy] at h
  -- the three partition functions
  have hZw : torusPartition ρ β ε w ν 𝔫 = (κ : ℂ) * ∫ U, F U * (torusWilsonWeight ρ β 𝔫 U : ℂ)
      ∂Measure.pi fun _ ↦ ν := torusPartition_eq_integral ρ β ε w ν 𝔫
  have hZW : torusPartition ρ β ε (mirrorPeriodise (ε * (r + 1)) w) ν 𝔫 =
      (κ : ℂ) * ∫ U, Complex.exp (plaquetteSource (Pi.single · 1) (plaquetteEnergy ρ)
        (fun p ↦ mirrorPeriodise (ε * (r + 1)) w (rectBarycentre (𝔫 := 𝔫) ε p)) U) *
          (torusWilsonWeight ρ β 𝔫 U : ℂ) ∂Measure.pi fun _ ↦ ν :=
    torusPartition_eq_integral ρ β ε _ ν 𝔫
  have hZ0 : (torusPartition ρ β ε 0 ν 𝔫).re =
      κ * ∫ U, torusWilsonWeight ρ β 𝔫 U ∂Measure.pi fun _ ↦ ν := by
    rw [torusPartition_zero, Complex.ofReal_re]
  set J := ∫ U, torusWilsonWeight ρ β 𝔫 U ∂Measure.pi fun _ ↦ ν with hJ
  have hJpos : 0 < J := integral_exp_pos (integrable_torusWilsonWeight ρ β hρ ν 𝔫)
  set I := ∫ U, F U * (torusWilsonWeight ρ β 𝔫 U : ℂ) ∂Measure.pi fun _ ↦ ν with hI
  set I' := ∫ U, Complex.exp (plaquetteSource (Pi.single · 1) (plaquetteEnergy ρ)
    (fun p ↦ mirrorPeriodise (ε * (r + 1)) w (rectBarycentre (𝔫 := 𝔫) ε p)) U) *
      (torusWilsonWeight ρ β 𝔫 U : ℂ) ∂Measure.pi fun _ ↦ ν with hI'
  change ‖I‖ ^ ((2 * N) ^ (d + 1)) ≤ I'.re * J ^ ((2 * N) ^ (d + 1) - 1) at h
  set M : ℕ := (2 * N) ^ (d + 1) with hM
  have hMpos : 0 < M := pow_pos (by have := NeZero.ne N; omega) _
  have hlhs : ‖torusPartition ρ β ε w ν 𝔫‖ / (torusPartition ρ β ε 0 ν 𝔫).re = ‖I‖ / J := by
    rw [hZw, hZ0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκpos.le,
      mul_div_mul_left _ _ hκpos.ne']
  have hrhs : (torusPartition ρ β ε (mirrorPeriodise (ε * (r + 1)) w) ν 𝔫).re /
      (torusPartition ρ β ε 0 ν 𝔫).re = I'.re / J := by
    rw [hZW, hZ0, Complex.re_ofReal_mul, mul_div_mul_left _ _ hκpos.ne']
  rw [hlhs, hrhs]
  have hx0 : 0 ≤ ‖I‖ / J := div_nonneg (norm_nonneg _) hJpos.le
  have hpow : (‖I‖ / J) ^ M ≤ I'.re / J := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hJpos _) hJpos]
    calc ‖I‖ ^ M * J ≤ I'.re * J ^ (M - 1) * J := mul_le_mul_of_nonneg_right h hJpos.le
      _ = I'.re * J ^ M := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hMpos]
  calc ‖I‖ / J = ((‖I‖ / J) ^ M) ^ (1 / (M : ℝ)) := by
        rw [one_div, Real.pow_rpow_inv_natCast hx0 hMpos.ne']
    _ ≤ (I'.re / J) ^ (1 / (M : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg hx0 _) hpow (by positivity)

end Chessboard

/-! ### Step 2: the trace inequality for the mirror-periodised source -/

section Trace

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace.CountablyGenerated G]
  (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]

omit [DecidableEq n'] in
/-- The mirror periodisation of a source in the cell satisfies (M1) and (M2) with cells of side
`ε (r + 1)`. -/
theorem mirrorPeriodise_M1_M2 {ε : ℝ} (hε : 0 < ε) {r : ℕ} {w : (Fin (d + 1) → ℝ) → ℂ}
    (hw : ∀ y, w y ≠ 0 → ∀ μ, 0 < y μ ∧ y μ < ε * (r + 1)) :
    (∀ μ, ∀ a : ℤ, ∀ x, mirrorPeriodise (ε * (r + 1)) w
      (Function.update x μ (2 * a * (ε * (r + 1)) - x μ)) =
        conj (mirrorPeriodise (ε * (r + 1)) w x)) ∧
    (∀ μ (𝔪 : Fin (d + 1) → ℕ) (p : LatticePlaquette (RectTorus 𝔪) (Fin (d + 1))),
      (p.dir1 = μ ∨ p.dir2 = μ) → (∃ a : ℤ, rectBarycentre ε p μ = a * (ε * (r + 1))) →
        mirrorPeriodise (ε * (r + 1)) w (rectBarycentre ε p) = 0) := by
  have ha : 0 < ε * (r + 1) := mul_pos hε (by positivity)
  refine ⟨fun μ a x ↦ mirrorPeriodise_update_two_mul_sub ha hw μ a x,
    fun μ 𝔪 p _ ⟨a, ha'⟩ ↦ mirrorPeriodise_eq_zero_of_mul ha hw (μ := μ) (k := a) ?_⟩
  rw [ha']
  ring

include hρ in
/-- **[Y] (6.15): from the large torus to the small one, by reflection positivity only.** For a
source in the cell and the mirror periodisation `W`, on the tori `(ℤ/2N(r+1))^{d+1}` and
`(ℤ/2qN(r+1))^{d+1}`, both `Z(W)` are nonnegative reals and
`Z_{qN}(W)^{1/|𝒞_{qN}|} ≤ Z_N(W)^{1/|𝒞_N|}`, `|𝒞_N| = (2N)^{d+1}` (Lemma 6.4 with `k = q`). -/
theorem re_torusPartition_rpow_le (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε) {r N q : ℕ} [NeZero N]
    [NeZero q] {w : (Fin (d + 1) → ℝ) → ℂ}
    (hw : ∀ y, w y ≠ 0 → ∀ μ, 0 < y μ ∧ y μ < ε * (r + 1)) :
    0 ≤ (torusPartition ρ β ε (mirrorPeriodise (ε * (r + 1)) w) ν
        (fun _ : Fin (d + 1) ↦ 2 * (N * (r + 1)))).re ∧
      0 ≤ (torusPartition ρ β ε (mirrorPeriodise (ε * (r + 1)) w) ν
        (fun _ : Fin (d + 1) ↦ 2 * (q * N * (r + 1)))).re ∧
      (torusPartition ρ β ε (mirrorPeriodise (ε * (r + 1)) w) ν
          (fun _ : Fin (d + 1) ↦ 2 * (q * N * (r + 1)))).re ^
          (1 / ((2 * (q * N)) ^ (d + 1) : ℕ) : ℝ) ≤
        (torusPartition ρ β ε (mirrorPeriodise (ε * (r + 1)) w) ν
          (fun _ : Fin (d + 1) ↦ 2 * (N * (r + 1)))).re ^
          (1 / ((2 * N) ^ (d + 1) : ℕ) : ℝ) := by
  obtain ⟨hM1, hM2⟩ := mirrorPeriodise_M1_M2 hε hw
  have hq : q ≠ 0 := NeZero.ne q
  have : NeZero (q * N) := ⟨mul_ne_zero hq (NeZero.ne N)⟩
  set 𝔫 : Fin (d + 1) → ℕ := fun _ ↦ 2 * (N * (r + 1)) with h𝔫
  set 𝔫' : Fin (d + 1) → ℕ := fun _ ↦ 2 * (q * N * (r + 1)) with h𝔫'
  have h𝔫'q : 𝔫' = q • 𝔫 := by
    funext ν
    simp only [h𝔫, h𝔫', Pi.smul_apply, smul_eq_mul]
    ring
  have hdvd : ∀ ν, 2 * (r + 1) ∣ 𝔫 ν := fun _ ↦ ⟨N, by ring⟩
  obtain ⟨h0', hle⟩ := re_torusPartition_le_pow_of_eq_smul ρ β ε _ ν hρ hβ (r := r) (k := q) hM1
    hM2 𝔫 𝔫' hdvd h𝔫'q
  have h0 := (torusPartition_eq_re ρ β ε _ ν hρ hβ 𝔫 0 (hdvd 0) (hM1 0)
    fun p ↦ hM2 0 𝔫 p).2
  refine ⟨h0, h0', ?_⟩
  set P := (torusPartition ρ β ε (mirrorPeriodise (ε * (r + 1)) w) ν 𝔫).re
  set P' := (torusPartition ρ β ε (mirrorPeriodise (ε * (r + 1)) w) ν 𝔫').re
  have hM : ((2 * (q * N)) ^ (d + 1) : ℕ) = q ^ (d + 1) * (2 * N) ^ (d + 1) := by
    rw [← mul_pow]
    ring
  have hMpos : (0 : ℝ) < ((2 * N) ^ (d + 1) : ℕ) := by
    have := NeZero.ne N
    positivity
  have hqpos : (0 : ℝ) < (q : ℝ) ^ (d + 1) := by
    have : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
    positivity
  calc P' ^ (1 / ((2 * (q * N)) ^ (d + 1) : ℕ) : ℝ)
      ≤ (P ^ (q ^ (d + 1))) ^ (1 / ((2 * (q * N)) ^ (d + 1) : ℕ) : ℝ) :=
        Real.rpow_le_rpow h0' hle (by positivity)
    _ = P ^ (1 / ((2 * N) ^ (d + 1) : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0, hM]
        congr 1
        push_cast
        field_simp

end Trace

/-! ### Steps 3–5: the volume-transfer theorem -/

/-- The source `w_z = ∑ᵢ zᵢ Fᵢ` of real functions `Fᵢ` at the parameter `z ∈ ℂⁿ`. -/
def sourceOf {n : ℕ} (F : Fin n → (Fin (d + 1) → ℝ) → ℝ) (z : Fin n → ℂ) (x : Fin (d + 1) → ℝ) :
    ℂ :=
  ∑ i, z i * (F i x : ℂ)

/-- The copy in the cell `c` of the source `w_z` of the cell `0`, read at the barycentres of the
cubic torus `(ℤ/2N(r+1))^{d+1}`: `p ↦ w_z(x_{ω_c⁻¹ p})`, `ω_c⁻¹ = cellMap (r + 1) c 0`. -/
def cellSourceCopy {N : ℕ} [NeZero N] (ε : ℝ) (r : ℕ) {n : ℕ}
    (F : Fin n → (Fin (d + 1) → ℝ) → ℝ) (c : Fin (d + 1) → ZMod (2 * N)) (z : Fin n → ℂ)
    (p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * (r + 1)))) (Fin (d + 1))) : ℂ :=
  sourceOf F z (rectBarycentre (𝔫 := fun _ ↦ 2 * (N * (r + 1))) ε
    (plaquetteMap (Pi.single · 1) (cellMap (r + 1) c 0) (Equiv.refl _) (cellSign c 0) p))

theorem sourceOf_support {n : ℕ} {F : Fin n → (Fin (d + 1) → ℝ) → ℝ} {S : Set (Fin (d + 1) → ℝ)}
    (hF : ∀ i y, F i y ≠ 0 → y ∈ S) (z : Fin n → ℂ) {y : Fin (d + 1) → ℝ}
    (hy : sourceOf F z y ≠ 0) : y ∈ S := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact hF i y fun h ↦ hi (by rw [h, Complex.ofReal_zero, mul_zero])

theorem sourceOf_zero {n : ℕ} (F : Fin n → (Fin (d + 1) → ℝ) → ℝ) : sourceOf F 0 = 0 := by
  funext x
  simp [sourceOf]

theorem conj_sourceOf {n : ℕ} (F : Fin n → (Fin (d + 1) → ℝ) → ℝ) (z : Fin n → ℂ)
    (x : Fin (d + 1) → ℝ) : conj (sourceOf F z x) = sourceOf F (star z) x := by
  simp [sourceOf, map_sum, Complex.conj_ofReal]

/-- **The bulk and face split of the domains**: for domains with nonempty hulls, every domain lies
in the bulk `𝒳_c` (`X⁺ ⊂ c°`) of at most one cell, and the sum over all domains is the sum of the
bulk sums and of the face sum `𝒳_∂` (the domains in no `𝒳_c`). -/
theorem sum_eq_sum_bulk_add_sum_face {N : ℕ} [NeZero N] {A : ℝ} (hA : 0 < A) {𝔇 M : Type*}
    [Fintype 𝔇] [AddCommMonoid M] (Xplus : 𝔇 → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hX : ∀ X, (Xplus X).Nonempty) [DecidablePred fun X ↦ ∀ c : Fin (d + 1) → ZMod (2 * N),
      ¬ Xplus X ⊆ EuclideanSpace.gridOpenCell A c]
    [∀ c : Fin (d + 1) → ZMod (2 * N), DecidablePred fun X ↦
      Xplus X ⊆ EuclideanSpace.gridOpenCell A c] (g : 𝔇 → M) :
    ∑ X, g X = ∑ c : Fin (d + 1) → ZMod (2 * N),
        ∑ X ∈ Finset.univ.filter (fun X ↦ Xplus X ⊆ EuclideanSpace.gridOpenCell A c), g X +
      ∑ X ∈ Finset.univ.filter (fun X ↦ ∀ c : Fin (d + 1) → ZMod (2 * N),
        ¬ Xplus X ⊆ EuclideanSpace.gridOpenCell A c), g X := by
  classical
  have huniq : ∀ X (c c' : Fin (d + 1) → ZMod (2 * N)),
      Xplus X ⊆ EuclideanSpace.gridOpenCell A c →
      Xplus X ⊆ EuclideanSpace.gridOpenCell A c' → c = c' := fun X c c' h h' ↦ by
    obtain ⟨y, hy⟩ := hX X
    exact EuclideanSpace.eq_of_mem_gridOpenCell hA (h hy) (h' hy)
  have hbulk : ∑ c : Fin (d + 1) → ZMod (2 * N),
      ∑ X ∈ Finset.univ.filter (fun X ↦ Xplus X ⊆ EuclideanSpace.gridOpenCell A c), g X =
      ∑ X ∈ Finset.univ.filter (fun X ↦ ¬ ∀ c : Fin (d + 1) → ZMod (2 * N),
        ¬ Xplus X ⊆ EuclideanSpace.gridOpenCell A c), g X := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    by_cases h : ∃ c : Fin (d + 1) → ZMod (2 * N), Xplus X ⊆ EuclideanSpace.gridOpenCell A c
    · obtain ⟨c, hc⟩ := h
      rw [Finset.sum_eq_single c (fun c' _ hc' ↦ ite_eq_right fun h' ↦ hc' (huniq X c' c h' hc))
        (by simp), ite_eq_left hc, ite_eq_left (by push Not; exact ⟨c, hc⟩)]
    · push Not at h
      rw [Finset.sum_eq_zero fun c _ ↦ ite_eq_right (h c), ite_eq_right (not_not.2 h)]
  rw [hbulk, add_comm, Finset.sum_filter_add_sum_filter_not]


/-! ### Bałaban's outputs at the sources of [Y] Theorem 6.13 (register Y-2…Y-7) -/

section BalabanOutputs

variable {𝔇 : Type*} {N r n : ℕ}

/-- **The source polydisc** `𝔻_𝔯 = {z : ∑ᵢ aᵢ ‖zᵢ‖ < 1/𝔯}` of [Y] §6.1 (`aᵢ = ‖Fᵢ‖♯ / ϱ`). -/
def sourcePolydisc (a : Fin n → ℝ) (𝔯 : ℝ) : Set (Fin n → ℂ) :=
  {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯}

/-- **The placed weight** `p ↦ w_z(x_p)`: the source `w_z = ∑ᵢ zᵢ Fᵢ` of the cell `0` (placed there
by Step 0 of [Y] Theorem 6.13) read at the barycentres of the torus `(ℤ/2N(r+1))^{d+1}`. -/
def placedWeight (ε : ℝ) (N r : ℕ) (F : Fin n → (Fin (d + 1) → ℝ) → ℝ) (z : Fin n → ℂ)
    (p : LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * (r + 1)))) (Fin (d + 1))) : ℂ :=
  sourceOf F z (rectBarycentre (𝔫 := fun _ ↦ 2 * (N * (r + 1))) ε p)

/-- **Bałaban's locality, register Y-2** ([Y] Proposition 6.1 (L), Theorem 3.1 (d1)): every local
term `e X v` depends on the weight `v` only on the plaquettes meeting the hull `X⁺`, and
`e X 0 = 0`. -/
def IsBalabanLocal (ε : ℝ) (Xplus : 𝔇 → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (e : 𝔇 → (LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * (r + 1)))) (Fin (d + 1)) → ℂ) → ℂ) :
    Prop :=
  (∀ X v v', (∀ p ∈ plaquettesMeeting (N := N) (ℓ := r + 1) ε (Xplus X), v p = v' p) →
    e X v = e X v') ∧ ∀ X, e X 0 = 0

/-- **Bałaban's analyticity, register Y-3** ([Y] Proposition 6.1 (A), Theorem 3.1 (d2)): along the
weights `w z` of a source family, `z ↦ e X (w z)` is holomorphic on `B` for every domain `X`.
[Y] Theorem 6.13 uses it at the placed weight (`placedWeight`) and at its cell copies
(`cellSourceCopy`), on the source polydisc (`sourcePolydisc`). -/
def IsBalabanAnalytic
    (e : 𝔇 → (LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * (r + 1)))) (Fin (d + 1)) → ℂ) → ℂ)
    (w : (Fin n → ℂ) → LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * (r + 1)))) (Fin (d + 1)) → ℂ)
    (B : Set (Fin n → ℂ)) : Prop :=
  ∀ X, AnalyticOnNhd ℂ (fun z ↦ e X (w z)) B

/-- **Bałaban's decay, register Y-4** ([Y] Proposition 6.1 (B), Theorem 3.1 (d3)): along the
weights `w z`, `z ∈ B`, `|e X (w z)| ≤ C_e e^{-(1-δ) κ d(X)}`, `d(X)` Bałaban's linear size.
[Y] Theorem 6.13 uses it at the placed weight and at the periodised one, the mirror periodisation
`W_z` of `w_z` read at the barycentres (the lattice `periodisedWeight` of [Y] Lemma 3.12 (ii),
`periodisedWeight_rectBarycentre`). -/
def IsBalabanDecay
    (e : 𝔇 → (LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * (r + 1)))) (Fin (d + 1)) → ℂ) → ℂ)
    (len : 𝔇 → ℝ) (Ce κ δ : ℝ)
    (w : (Fin n → ℂ) → LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * (r + 1)))) (Fin (d + 1)) → ℂ)
    (B : Set (Fin n → ℂ)) : Prop :=
  ∀ z ∈ B, ∀ X, ‖e X (w z)‖ ≤ Ce * Real.exp (-((1 - δ) * κ) * len X)

variable [MeasurableSpace G]

/-- **Bałaban's stability, register Y-5** ([Y] Proposition 6.1 (S), from Theorem 3.1 (d4) and the
stability bounds of clause (i-b)): at the mirror-periodised weight `W_z` (6.13), `z ∈ B`, on the
torus `T = (ℤ/2N(r+1))^{d+1}` of volume `|T| = (ε (r + 1))^{d+1} (2N)^{d+1}`,
`|e^{-E - ℰ(W_z)} Z_T(W_z)| ≤ e^{Eₛ |T|}`, `ℰ = ∑_X e X`. -/
def IsBalabanStable [Fintype 𝔇] [NeZero N] (ν : Measure G) (ε : ℝ)
    (e : 𝔇 → (LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * (r + 1)))) (Fin (d + 1)) → ℂ) → ℂ)
    (F : Fin n → (Fin (d + 1) → ℝ) → ℝ) (B : Set (Fin n → ℂ)) (E Eₛ : ℝ) : Prop :=
  ∀ z ∈ B, ‖Complex.exp (-(E : ℂ) - ∑ X, e X (fun p ↦ mirrorPeriodise (ε * (r + 1))
      (sourceOf F z) (rectBarycentre (𝔫 := fun _ ↦ 2 * (N * (r + 1))) ε p))) *
    torusPartition ρ β ε (mirrorPeriodise (ε * (r + 1)) (sourceOf F z)) ν
      (fun _ : Fin (d + 1) ↦ 2 * (N * (r + 1)))‖ ≤
    Real.exp (Eₛ * ((ε * (r + 1)) ^ (d + 1) * (((2 * N) ^ (d + 1) : ℕ) : ℝ)))

variable (d) in
/-- **Bałaban's lower free energy, register Y-6** ([Y] Proposition 6.1 (F), from clause (i-b)):
on the torus `(ℤ/2M(r+1))^{d+1}` of volume `|T| = (ε (r + 1))^{d+1} (2M)^{d+1}`,
`e^{-E} Z_T(0) ≥ e^{-C_low |T|}`. -/
def IsBalabanFreeLower (ν : Measure G) (ε : ℝ) (M r : ℕ) [NeZero M] (E Cl : ℝ) : Prop :=
  Real.exp (-Cl * ((ε * (r + 1)) ^ (d + 1) * (((2 * M) ^ (d + 1) : ℕ) : ℝ))) ≤
    Real.exp (-E) * (torusPartition ρ β ε 0 ν (fun _ : Fin (d + 1) ↦ 2 * (M * (r + 1)))).re

variable (d) in
/-- **The vacuum-energy comparison, register Y-7** ([Y] Lemma 6.8, (6.9)): between the tori of
sides `2N(r+1)` and `2qN(r+1)`, `E_{m'}/|T_{m'}| - E_m/|T_m| ≤ δ̄`. -/
def IsVacuumIncrementBound (ε : ℝ) (N q r : ℕ) (E₁ E₂ δ : ℝ) : Prop :=
  E₂ / ((ε * (r + 1)) ^ (d + 1) * (((2 * N) ^ (d + 1) : ℕ) : ℝ)) -
    E₁ / ((ε * (r + 1)) ^ (d + 1) * (((2 * (q * N)) ^ (d + 1) : ℕ) : ℝ)) ≤ δ

end BalabanOutputs

section VolumeTransfer

variable [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [MeasurableSpace.CountablyGenerated G]
  (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]

open Classical in
include hρ in
/-- **[Y] Theorem 6.13 on the Wilson torus** (volume transfer, Steps 1–5). On the cubic tori
`T_{m'} = (ℤ/2N(r+1))^{d+1}` and `T_m = (ℤ/2qN(r+1))^{d+1}` of spacing `ε`, tiled by the cells of
`ℓ = r + 1` sites (side `εℓ`, volume `ℓ₄ = (εℓ)^{d+1}` per cell, `|𝒞_{m'}| = (2N)^{d+1}` and
`|𝒞_m| = (2qN)^{d+1}` cells), let `w_z = ∑ᵢ zᵢ Fᵢ` be a source of real functions vanishing off the
open cell `(0, εℓ)^{d+1}` (the source after the placement of Step 0), `W_z` its mirror
periodisation (6.13), and `Z(v)` the sourced Wilson partition function (`torusPartition`, `β ≥ 0`,
`ν` a Haar probability on `G`). Let Bałaban's local terms `e X`, `X ∈ 𝔇`, on `T_{m'}`, with hulls
`X⁺ ≠ ∅`, satisfy

* `hY2 : IsBalabanLocal` (register Y-2; [Y] Theorem 3.1 (d1), Proposition 6.1 (L)): `e X v`
  depends on `v` only on `plaq(X⁺)`, and `e X 0 = 0`;
* `hY3 : IsBalabanAnalytic` (Y-3; [Y] Theorem 3.1 (d2), Proposition 6.1 (A)): `z ↦ e X (w_z)` at
  the placed weight (`placedWeight`) and at its copies `w_z ∘ ω_c⁻¹` (`cellSourceCopy`, which have
  the same `♯`-norms, [Y] Lemma 3.12 (iii)) are holomorphic on `B = {∑ᵢ aᵢ ‖zᵢ‖ < 1/𝔯}`
  (`sourcePolydisc`);
* `hY5 : IsBalabanStable` (Y-5; [Y] Proposition 6.1 (S), from (d4) and clause (i-b)): on `B`,
  `|e^{-E_{m'} - ℰ_{m'}(W_z)} Z_{m'}(W_z)| ≤ e^{E^♯ |T_{m'}|}`, `ℰ_{m'} = ∑_X e X`, at the
  mirror-periodised weight `W_z`;
* `hY6 : IsBalabanFreeLower` (Y-6; [Y] Proposition 6.1 (F)):
  `e^{-E_{m''}} Z_{m''}(0) ≥ e^{-C_low |T_{m''}|}` on both tori;
* `hY7 : IsVacuumIncrementBound` (Y-7; [Y] Lemma 6.8, (6.9)):
  `E_{m'}/|T_{m'}| - E_m/|T_m| ≤ δ̄`, `δ̄ ≥ 0`;
* [Y] Proposition 6.2 (ii), the face bound (from (L), (d3) and the length of the domains that
  meet a face hyperplane): `∑_{X ∈ 𝒳_∂} |e X (W_z)| ≤ |𝒞_{m'}| C_face` and
  `∑_{X ∈ 𝒳_∂} |e X (w_z)| ≤ C_face` on `B`, `𝒳_∂` the domains whose hull lies in no open cell.

Except the face bound, a theorem from (L) and (d3) in four dimensions, these hypotheses are
Bałaban's outputs, owed theorems (register Y-2, Y-3, Y-5, Y-6, Y-7): [Y] Proposition 6.1 and
Lemma 6.8 at the sources used here, discharged where clause (0) fixes `e` and the vacuum
constants; they are not taken as asserted.

Then the mixed logarithmic derivatives of the two generating functions differ by at most
`2 log 2 · (2 (Q + 1) 𝔯 n)ⁿ ∏ᵢ aᵢ`, `Q = e^{(E^♯ + C_low + δ̄) ℓ₄ + 2 C_face}`; for `n = 2` and
`aᵢ = ‖Fᵢ‖♯ / ϱ` this is (6.12). The chessboard estimate (6.14), the trace inequality (6.15), the
counterterm (6.17) and the cell average (6.18)–(6.19) are proved, not assumed. -/
theorem norm_iteratedFDeriv_log_torusPartition_sub_le (hβ : 0 ≤ β) {ε : ℝ} (hε : 0 < ε)
    {r N q : ℕ} [NeZero N] [NeZero q] {n : ℕ} (hn : n ≠ 0)
    {F : Fin n → (Fin (d + 1) → ℝ) → ℝ}
    (hF : ∀ i y, F i y ≠ 0 → ∀ μ, 0 < y μ ∧ y μ < ε * (r + 1))
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {𝔯 : ℝ} (h𝔯 : 0 < 𝔯)
    {𝔇 : Type*} [Fintype 𝔇] (Xplus : 𝔇 → Set (EuclideanSpace ℝ (Fin (d + 1))))
    (hXplus : ∀ X, (Xplus X).Nonempty)
    (e : 𝔇 → (LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * (r + 1)))) (Fin (d + 1)) → ℂ) → ℂ)
    (hY2 : IsBalabanLocal ε Xplus e)
    (hY3 : (∀ c, IsBalabanAnalytic e (cellSourceCopy ε r F c) (sourcePolydisc a 𝔯)) ∧
      IsBalabanAnalytic e (placedWeight ε N r F) (sourcePolydisc a 𝔯))
    {E₁ E₂ Eₛ Cl δ Cf : ℝ} (hδ : 0 ≤ δ)
    (hY5 : IsBalabanStable ρ β ν ε e F (sourcePolydisc a 𝔯) E₂ Eₛ)
    (hY6 : IsBalabanFreeLower ρ β d ν ε (q * N) r E₁ Cl ∧ IsBalabanFreeLower ρ β d ν ε N r E₂ Cl)
    (hY7 : IsVacuumIncrementBound d ε N q r E₁ E₂ δ)
    (hface : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 →
      ∑ X ∈ Finset.univ.filter (fun X ↦ ∀ c : Fin (d + 1) → ZMod (2 * N),
          ¬ Xplus X ⊆ EuclideanSpace.gridOpenCell (ε * (r + 1)) c),
        ‖e X (fun p ↦ mirrorPeriodise (ε * (r + 1)) (sourceOf F z)
          (rectBarycentre (𝔫 := fun _ ↦ 2 * (N * (r + 1))) ε p))‖ ≤
        (((2 * N) ^ (d + 1) : ℕ) : ℝ) * Cf)
    (hface₀ : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 →
      ∑ X ∈ Finset.univ.filter (fun X ↦ ∀ c : Fin (d + 1) → ZMod (2 * N),
          ¬ Xplus X ⊆ EuclideanSpace.gridOpenCell (ε * (r + 1)) c),
        ‖e X (fun p ↦ sourceOf F z (rectBarycentre (𝔫 := fun _ ↦ 2 * (N * (r + 1))) ε p))‖ ≤
        Cf) :
    ‖iteratedFDeriv ℂ n (fun z ↦ Complex.log (torusPartition ρ β ε (sourceOf F z) ν
          (fun _ : Fin (d + 1) ↦ 2 * (q * N * (r + 1))))) 0 (fun l ↦ Pi.single l 1) -
        iteratedFDeriv ℂ n (fun z ↦ Complex.log (torusPartition ρ β ε (sourceOf F z) ν
          (fun _ : Fin (d + 1) ↦ 2 * (N * (r + 1))))) 0 (fun l ↦ Pi.single l 1)‖ ≤
      2 * (Real.log 2 * (2 * (Real.exp ((Eₛ + Cl + δ) * (ε * (r + 1)) ^ (d + 1) + 2 * Cf) + 1) *
        𝔯 * n) ^ n * ∏ i, a i) := by
  obtain ⟨hL, he0⟩ := hY2
  obtain ⟨hA, hA₀⟩ := hY3
  obtain ⟨hF₁, hF₂⟩ := hY6
  have hS := hY5
  have hvac := hY7
  have hℓ : (0 : ℝ) < r + 1 := by positivity
  have hεℓ : 0 < ε * (r + 1) := mul_pos hε hℓ
  have hcast : ((r + 1 : ℕ) : ℝ) = r + 1 := by push_cast; ring
  have : NeZero (q * N) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne N)⟩
  set B : Set (Fin n → ℂ) := {z | ∑ i, a i * ‖z i‖ < 1 / 𝔯} with hB
  set 𝔫₁ : Fin (d + 1) → ℕ := fun _ ↦ 2 * (q * N * (r + 1)) with h𝔫₁
  set 𝔫₂ : Fin (d + 1) → ℕ := fun _ ↦ 2 * (N * (r + 1)) with h𝔫₂
  have hw : ∀ z y, sourceOf F z y ≠ 0 → ∀ μ, 0 < y μ ∧ y μ < ε * (r + 1) := fun z y hy ↦
    sourceOf_support (S := {y | ∀ μ, 0 < y μ ∧ y μ < ε * (r + 1)}) hF z hy
  have hw' : ∀ z y, sourceOf F z y ≠ 0 → ∀ μ, 0 < y μ ∧ y μ < ε * ((r + 1 : ℕ) : ℝ) := by
    rw [hcast]
    exact hw
  -- the generating functions at zero source
  have hr₁ := re_torusPartition_zero_pos ρ β hρ ν 𝔫₁ ε
  have hr₂ := re_torusPartition_zero_pos ρ β hρ ν 𝔫₂ ε
  have hZ0 : ∀ (𝔪 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔪 ν)], torusPartition ρ β ε (sourceOf F 0) ν 𝔪 =
      ((torusPartition ρ β ε 0 ν 𝔪).re : ℂ) := fun 𝔪 _ ↦ by
    rw [sourceOf_zero, torusPartition_zero, Complex.ofReal_re]
  -- analyticity
  have hZ : ∀ (𝔪 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔪 ν)],
      AnalyticOnNhd ℂ (fun z ↦ torusPartition ρ β ε (sourceOf F z) ν 𝔪) B :=
    fun 𝔪 _ z _ ↦ analyticOnNhd_torusPartition ρ β hρ ν 𝔪 ε F z (Set.mem_univ z)
  -- Steps 1 and 2
  have htr := fun z ↦ re_torusPartition_rpow_le ρ β hρ ν hβ hε (N := N) (q := q) (hw z)
  -- Step 3: (S) and (F)
  have hS' : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 →
      (torusPartition ρ β ε (mirrorPeriodise (ε * (r + 1)) (sourceOf F z)) ν 𝔫₂).re ≤
        Real.exp (E₂ + (∑ X, e X (fun p ↦ mirrorPeriodise (ε * (r + 1)) (sourceOf F z)
          (rectBarycentre (𝔫 := 𝔫₂) ε p))).re +
          Eₛ * ((ε * (r + 1)) ^ (d + 1) * (((2 * N) ^ (d + 1) : ℕ) : ℝ))) := fun z hz ↦ by
    have h := hS z hz
    rw [norm_mul, Complex.norm_exp, Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at h
    refine (Complex.re_le_norm _).trans ?_
    set A := (∑ X, e X (fun p ↦ mirrorPeriodise (ε * (r + 1)) (sourceOf F z)
      (rectBarycentre (𝔫 := 𝔫₂) ε p))).re
    set Zn := ‖torusPartition ρ β ε (mirrorPeriodise (ε * (r + 1)) (sourceOf F z)) ν 𝔫₂‖
    calc Zn = Real.exp (E₂ + A) * (Real.exp (-E₂ - A) * Zn) := by
          rw [← mul_assoc, ← Real.exp_add, show E₂ + A + (-E₂ - A) = 0 by ring, Real.exp_zero,
            one_mul]
      _ ≤ Real.exp (E₂ + A) *
          Real.exp (Eₛ * ((ε * (r + 1)) ^ (d + 1) * (((2 * N) ^ (d + 1) : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have hF₁' : Real.exp (E₁ - Cl * ((ε * (r + 1)) ^ (d + 1) * (((2 * (q * N)) ^ (d + 1) : ℕ) : ℝ)))
      ≤ (torusPartition ρ β ε 0 ν 𝔫₁).re := by
    calc Real.exp (E₁ - Cl * ((ε * (r + 1)) ^ (d + 1) * (((2 * (q * N)) ^ (d + 1) : ℕ) : ℝ)))
        = Real.exp E₁ *
          Real.exp (-Cl * ((ε * (r + 1)) ^ (d + 1) * (((2 * (q * N)) ^ (d + 1) : ℕ) : ℝ))) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp E₁ * (Real.exp (-E₁) * (torusPartition ρ β ε 0 ν 𝔫₁).re) :=
          mul_le_mul_of_nonneg_left hF₁ (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hF₂' : Real.exp (E₂ - Cl * ((ε * (r + 1)) ^ (d + 1) * (((2 * N) ^ (d + 1) : ℕ) : ℝ)))
      ≤ (torusPartition ρ β ε 0 ν 𝔫₂).re := by
    calc Real.exp (E₂ - Cl * ((ε * (r + 1)) ^ (d + 1) * (((2 * N) ^ (d + 1) : ℕ) : ℝ)))
        = Real.exp E₂ *
          Real.exp (-Cl * ((ε * (r + 1)) ^ (d + 1) * (((2 * N) ^ (d + 1) : ℕ) : ℝ))) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp E₂ * (Real.exp (-E₂) * (torusPartition ρ β ε 0 ν 𝔫₂).re) :=
          mul_le_mul_of_nonneg_left hF₂ (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  -- Step 4: the counterterm formed on the small torus
  set v : (Fin n → ℂ) →
      LatticePlaquette (Fin (d + 1) → ZMod (2 * (N * (r + 1)))) (Fin (d + 1)) → ℂ :=
    fun z p ↦ sourceOf F z (rectBarycentre (𝔫 := 𝔫₂) ε p) with hv
  set 𝒳 : (Fin (d + 1) → ZMod (2 * N)) → Finset 𝔇 := fun c ↦
    Finset.univ.filter (fun X ↦ Xplus X ⊆ EuclideanSpace.gridOpenCell (ε * (r + 1)) c) with h𝒳
  set 𝒳₀ : Finset 𝔇 := Finset.univ.filter (fun X ↦ ∀ c : Fin (d + 1) → ZMod (2 * N),
    ¬ Xplus X ⊆ EuclideanSpace.gridOpenCell (ε * (r + 1)) c) with h𝒳₀
  set C : ℕ := Fintype.card (Fin (d + 1) → ZMod (2 * N)) with hCdef
  have hC : C = (2 * N) ^ (d + 1) := by
    rw [hCdef, Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card, Fintype.card_fin]
  set Φ : (Fin (d + 1) → ZMod (2 * N)) → (Fin n → ℂ) → ℂ := fun c z ↦
    ∑ X ∈ 𝒳 c, e X (cellSourceCopy ε r F c z) with hΦ
  set 𝓔'' : (Fin n → ℂ) → ℂ := fun z ↦ (C : ℂ)⁻¹ * ∑ c : Fin (d + 1) → ZMod (2 * N),
      (if Even (∑ k, (c k - (0 : Fin (d + 1) → ZMod (2 * N)) k).val) then
        ∑ X ∈ 𝒳 c, e X (cellWeightCopy (r + 1) 0 c (v z))
      else conj (∑ X ∈ 𝒳 c, e X (cellWeightCopy (r + 1) 0 c (v z)))) +
    ∑ X ∈ 𝒳₀, e X (v z) with h𝓔''
  have hcopy : ∀ c z, cellWeightCopy (r + 1) 0 c (v z) =
      if Even (∑ k, (c k - (0 : Fin (d + 1) → ZMod (2 * N)) k).val) then cellSourceCopy ε r F c z
      else cellSourceCopy ε r F c (star z) := fun c z ↦ by
    funext p
    unfold cellWeightCopy
    split_ifs
    · rfl
    · exact conj_sourceOf F z _
  have h𝓔eq : 𝓔'' = fun z ↦ (C : ℂ)⁻¹ * ∑ c : Fin (d + 1) → ZMod (2 * N),
      (if Even (∑ k, (c k - (0 : Fin (d + 1) → ZMod (2 * N)) k).val) then Φ c z
        else conj (Φ c (star z))) + ∑ X ∈ 𝒳₀, e X (v z) := by
    funext z
    simp only [h𝓔'', hΦ]
    congr 2
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hcopy]
    split_ifs <;> rfl
  have hstar : ∀ z ∈ B, star z ∈ B := fun z hz ↦ by
    have hz' : ∑ i, a i * ‖z i‖ < 1 / 𝔯 := hz
    change ∑ i, a i * ‖(star z) i‖ < 1 / 𝔯
    simpa [Pi.star_apply, norm_star] using hz'
  have h𝓔an : AnalyticOnNhd ℂ 𝓔'' B := by
    rw [h𝓔eq]
    refine (analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_sum _ fun c _ ↦ ?_)).add
      (Finset.analyticOnNhd_fun_sum _ fun X _ ↦ hA₀ X)
    have hΦan : AnalyticOnNhd ℂ (Φ c) B := Finset.analyticOnNhd_fun_sum _ fun X _ ↦ hA c X
    by_cases hc : Even (∑ k, (c k - (0 : Fin (d + 1) → ZMod (2 * N)) k).val)
    · simp only [hc, ite_true]
      exact hΦan
    · simp only [hc, ite_false]
      exact hΦan.conj_comp_star hstar
  have h𝓔0 : 𝓔'' 0 = 0 := by
    have hv0 : v 0 = 0 := funext fun p ↦ by simp [hv, sourceOf]
    have hcw : ∀ c, cellWeightCopy (r + 1) 0 c (0 : LatticePlaquette (Fin (d + 1) →
        ZMod (2 * (N * (r + 1)))) (Fin (d + 1)) → ℂ) = 0 := fun c ↦ funext fun p ↦ by
      simp [cellWeightCopy]
    simp only [h𝓔'', hv0, hcw, he0, Finset.sum_const_zero, map_zero, ite_self, mul_zero,
      add_zero]
  -- (6.18)–(6.19): the face comparison
  have hface' : ∀ z, ∑ i, a i * ‖z i‖ < 1 / 𝔯 →
      (∑ X, e X (fun p ↦ mirrorPeriodise (ε * (r + 1)) (sourceOf F z)
          (rectBarycentre (𝔫 := 𝔫₂) ε p))).re / (((2 * N) ^ (d + 1) : ℕ) : ℝ) -
        (𝓔'' z).re ≤ 2 * Cf := fun z hz ↦ by
    have hpw : (fun p ↦ mirrorPeriodise (ε * (r + 1)) (sourceOf F z)
        (rectBarycentre (𝔫 := 𝔫₂) ε p)) = periodisedWeight (r + 1) 0 (v z) := by
      funext p
      rw [periodisedWeight_rectBarycentre hε (hw' z) p, hcast]
    have hgeo : ∀ c, ∀ X ∈ 𝒳 c, ∀ p ∈ plaquettesMeeting (N := N) (ℓ := r + 1) ε (Xplus X),
        ∀ c' ≠ c, ¬ p.corners (Pi.single · 1) ⊆ cellCore (r + 1) 0 c' :=
      fun c X hX p hp c' hc' ↦ not_corners_subset_cellCore_of_subset hε
        (by rw [hcast]; exact (Finset.mem_filter.1 hX).2) hp hc' 0
    have hwv : ∀ p, v z p ≠ 0 → p.corners (Pi.single · 1) ⊆ cellCore (r + 1) 0 0 :=
      fun p hp ↦ corners_subset_cellCore_zero_of_rectBarycentre hε (hw' z _ hp)
    have hW : ∑ X ∈ 𝒳₀, ‖e X (periodisedWeight (r + 1) 0 (v z))‖ ≤ C * Cf := by
      rw [← hpw, hC]
      exact hface z hz
    have key := re_sub_re_le_face (𝒳 := 𝒳) (P := fun X ↦ plaquettesMeeting (N := N)
      (ℓ := r + 1) ε (Xplus X)) (E := e) (c₀ := 0) (D := 0) (w := v z) 𝒳₀ hL hgeo hwv hW
      (hface₀ z hz)
    rw [hpw, sum_eq_sum_bulk_add_sum_face (N := N) hεℓ Xplus hXplus, ← hC]
    have hre : (𝓔'' z).re = (C : ℝ)⁻¹ * (∑ c : Fin (d + 1) → ZMod (2 * N),
        (if Even (∑ k, (c k - (0 : Fin (d + 1) → ZMod (2 * N)) k).val) then
          ∑ X ∈ 𝒳 c, e X (cellWeightCopy (r + 1) 0 c (v z))
        else conj (∑ X ∈ 𝒳 c, e X (cellWeightCopy (r + 1) 0 c (v z))))).re +
        (∑ X ∈ 𝒳₀, e X (v z)).re := by
      simp only [h𝓔'', Complex.add_re]
      rw [show ((C : ℂ))⁻¹ = (((C : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    rw [hre, div_eq_inv_mul]
    exact key
  -- Step 5
  exact norm_iteratedFDeriv_log_sub_log_le_of_transfer hn ha h𝔯 (hZ 𝔫₁) (hZ 𝔫₂) h𝓔an hr₁ hr₂
    (hZ0 𝔫₁) (hZ0 𝔫₂) h𝓔0 (pow_pos (by have := NeZero.ne (q * N); omega) _)
    (pow_pos (by have := NeZero.ne N; omega) _) (pow_pos hεℓ _) hδ
    (fun z _ ↦ (htr z).2.1) (fun z _ ↦ (htr z).1)
    (fun z _ ↦ norm_torusPartition_div_le ρ β hρ ν (N := q * N) hβ hε (hw z))
    (fun z _ ↦ norm_torusPartition_div_le ρ β hρ ν (N := N) hβ hε (hw z))
    (fun z _ ↦ (htr z).2.2) hS' hF₁' hF₂' hvac hface'

end VolumeTransfer

end LatticeGauge
