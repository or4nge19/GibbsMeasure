/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Wilson
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Basic
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.UnitaryTrace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Measure

/-!
# A Haar lower bound for lattice densities near the flat field

Let `G` be a compact group with a left-invariant probability measure `μ` (Mathlib's normalised
`haarMeasure`, or the carrier's Haar probability `ν`), `ρ : G →ₜ* U(n)` a continuous unitary
representation, and `O_δ = {g : ‖ρ g - 1‖ < δ}` (the `L²` operator norm). On a finite lattice with
link set `E` and plaquette set `P`, let `a_p(U) = n⁻¹ (n - Re tr ρ(U(∂p)))` be the normalised
Wilson energy of the plaquette `p` (`wilsonEnergy`). Then:

* `measure_setOf_norm_sub_one_lt_pos`: `μ(O_δ) > 0` for `δ > 0` (compactness and left invariance).
* `wilsonEnergy_plaquetteHolonomy_le`, `wilsonEnergy_nonneg`: on `O_δ^E`, `0 ≤ a_p ≤ (4 δ)² / 2`.
* `exp_mul_measure_pow_le_lintegral_pi`: if a density `φ ≥ 0` satisfies
  `φ(U) ≥ exp(-C - x ∑_p a_p(U))` for a.e. `U ∈ O_{δ₀}^E`, `x ≥ 0`, then for `0 < δ ≤ δ₀`,
  `∫⁻ φ dμ^E ≥ exp(-C - x |P| (4δ)² / 2) μ(O_δ)^{|E|}`.
* `exp_neg_mul_le_lintegral_pi`: the per-volume form (rs20 (21.25)): if `|E| ≤ D v` and
  `|P| ≤ D_P v`, and `φ(U) ≥ exp(-C v - x ∑_p a_p(U))` with `0 ≤ x ≤ x_*`, then
  `∫⁻ φ dμ^E ≥ exp(-C_low v)`, `C_low = C + D_P x_* 4² δ² / 2 + D log (1 / μ(O_δ))`. On the
  four-dimensional lattice `(D, D_P) = (4, 6)` (`card_latticeLink_fin_four`,
  `card_latticePlaquette_fin_four`).

The constant `C_low` depends on `δ₀`, `x_*` and the representation only. The bound is a reduction:
the lower stability of the last-scale density ([CA] II:63401–63410, register L4) is the
hypothesis on `φ`, uniformly in the depth and the volume; positivity of the integral at each
volume does not give a uniform exponent.
-/

@[expose] public section

open MeasureTheory Matrix Set
open scoped Matrix.Norms.L2Operator ENNReal

namespace LatticeGauge

variable {G : Type*} [Group G] [TopologicalSpace G] {n : Type*} [Fintype n] [DecidableEq n]

section Ball

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The identity neighbourhood `O_δ = {g : ‖ρ g - 1‖ < δ}` of a continuous unitary representation
is open. -/
theorem isOpen_setOf_norm_sub_one_lt (ρ : G →ₜ* unitaryGroup n ℂ) (δ : ℝ) :
    IsOpen {g : G | ‖(ρ g : Matrix n n ℂ) - 1‖ < δ} :=
  isOpen_lt ((continuous_subtype_val.comp ρ.continuous).sub continuous_const).norm
    continuous_const

/-- **The identity neighbourhoods have positive mass**: for a left-invariant probability measure
on a compact group, `μ(O_δ) > 0` for every `δ > 0`. -/
theorem measure_setOf_norm_sub_one_lt_pos (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (ρ : G →ₜ* unitaryGroup n ℂ) {δ : ℝ} (hδ : 0 < δ) :
    0 < μ {g : G | ‖(ρ g : Matrix n n ℂ) - 1‖ < δ} := by
  have : μ.IsOpenPosMeasure :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact univ isCompact_univ (by simp)
  exact (isOpen_setOf_norm_sub_one_lt ρ δ).measure_pos μ ⟨1, by simpa using hδ⟩

end Ball

section Plaquette

variable {X ι : Type*} [AddCommGroup X] [LT ι] {e : ι → X}

/-- **The Wilson energy of a plaquette near the flat field**: if every link variable is within
`δ` of `1`, `0 ≤ n - Re tr ρ(U(∂p)) ≤ n (4 δ)² / 2`. -/
theorem wilsonEnergy_plaquetteHolonomy_le (ρ : G →ₜ* unitaryGroup n ℂ)
    {U : LatticeLink X ι → G} {δ : ℝ} (hU : ∀ l, ‖(ρ (U l) : Matrix n n ℂ) - 1‖ ≤ δ)
    (p : LatticePlaquette X ι) :
    wilsonEnergy ρ (plaquetteHolonomy e U p) ≤ Fintype.card n * (4 * δ) ^ 2 / 2 := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hU ⟨p.site, p.dir1⟩)
  have hhol : ρ (plaquetteHolonomy e U p) = ρ (U ⟨p.site, p.dir1⟩) *
      ρ (U ⟨p.site + e p.dir1, p.dir2⟩) * (ρ (U ⟨p.site + e p.dir2, p.dir1⟩))⁻¹ *
      (ρ (U ⟨p.site, p.dir2⟩))⁻¹ := by
    simp [plaquetteHolonomy, squareHolonomy]
  have hnorm : ‖(ρ (plaquetteHolonomy e U p) : Matrix n n ℂ) - 1‖ ≤ 4 * δ := by
    rw [hhol]
    refine (CStarRing.norm_coe_unitary_mul_mul_sub_one_le _ _ _).trans ?_
    have h₁ := CStarRing.norm_coe_unitary_mul_mul_sub_one_le (ρ (U ⟨p.site, p.dir1⟩))
      (ρ (U ⟨p.site + e p.dir1, p.dir2⟩)) 1
    simp only [mul_one, OneMemClass.coe_one, sub_self, norm_zero, add_zero] at h₁
    rw [CStarRing.norm_coe_unitary_inv_sub_one, CStarRing.norm_coe_unitary_inv_sub_one]
    linarith [hU ⟨p.site, p.dir1⟩, hU ⟨p.site + e p.dir1, p.dir2⟩,
      hU ⟨p.site + e p.dir2, p.dir1⟩, hU ⟨p.site, p.dir2⟩]
  calc wilsonEnergy ρ (plaquetteHolonomy e U p)
      ≤ Fintype.card n * ‖(ρ (plaquetteHolonomy e U p) : Matrix n n ℂ) - 1‖ ^ 2 / 2 :=
        UnitaryGroup.card_sub_re_trace_le _
    _ ≤ Fintype.card n * (4 * δ) ^ 2 / 2 := by gcongr

/-- The Wilson energy is nonnegative. -/
theorem wilsonEnergy_nonneg (ρ : G →ₜ* unitaryGroup n ℂ) (g : G) : 0 ≤ wilsonEnergy ρ g := by
  rw [wilsonEnergy_apply]
  linarith [(abs_le.1 (UnitaryGroup.abs_re_trace_le_card (ρ g))).2]

end Plaquette

section LowerBound

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {X ι : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι] (e : ι → X)
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (ρ : G →ₜ* unitaryGroup n ℂ)

omit [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
/-- **The Haar lower bound near the flat field** (rs20 (21.24)–(21.25), count form). If
`φ(U) ≥ exp(-C - x ∑_p a_p(U))` for a.e. `U` with all link variables in `O_{δ₀}`, `x ≥ 0`, where
`a_p = n⁻¹ (n - Re tr ρ(U(∂p)))`, then for `0 < δ ≤ δ₀`,
`exp(-C - x |P| (4δ)² / 2) μ(O_δ)^{|E|} ≤ ∫⁻ φ dμ^E`. -/
theorem exp_mul_measure_pow_le_lintegral_pi {φ : (LatticeLink X ι → G) → ℝ≥0∞} {C x δ δ₀ : ℝ}
    (hx : 0 ≤ x) (hδ : δ ≤ δ₀)
    (hφ : ∀ᵐ U ∂(Measure.pi fun _ ↦ μ), (∀ l, ‖(ρ (U l) : Matrix n n ℂ) - 1‖ < δ₀) →
      ENNReal.ofReal (Real.exp (-C - x * ∑ p : LatticePlaquette X ι,
        (Fintype.card n : ℝ)⁻¹ * wilsonEnergy ρ (plaquetteHolonomy e U p))) ≤ φ U) :
    ENNReal.ofReal (Real.exp (-C - x * Fintype.card (LatticePlaquette X ι) * (4 * δ) ^ 2 / 2)) *
        μ {g : G | ‖(ρ g : Matrix n n ℂ) - 1‖ < δ} ^ Fintype.card (LatticeLink X ι) ≤
      ∫⁻ U, φ U ∂(Measure.pi fun _ ↦ μ) := by
  set O := {g : G | ‖(ρ g : Matrix n n ℂ) - 1‖ < δ}
  have hO : MeasurableSet O := (isOpen_setOf_norm_sub_one_lt ρ δ).measurableSet
  have hS : MeasurableSet (univ.pi fun _ : LatticeLink X ι ↦ O) :=
    MeasurableSet.univ_pi fun _ ↦ hO
  have hbound : ∀ᵐ U ∂(Measure.pi fun _ ↦ μ), U ∈ univ.pi (fun _ : LatticeLink X ι ↦ O) →
      ENNReal.ofReal (Real.exp
        (-C - x * Fintype.card (LatticePlaquette X ι) * (4 * δ) ^ 2 / 2)) ≤ φ U := by
    filter_upwards [hφ] with U hU hmem
    have hl (l : LatticeLink X ι) : ‖(ρ (U l) : Matrix n n ℂ) - 1‖ < δ := hmem l (mem_univ l)
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) (hU fun l ↦
      (hl l).trans_le hδ)
    have hsum : ∑ p : LatticePlaquette X ι,
        (Fintype.card n : ℝ)⁻¹ * wilsonEnergy ρ (plaquetteHolonomy e U p) ≤
        Fintype.card (LatticePlaquette X ι) * (4 * δ) ^ 2 / 2 := by
      have hp (p : LatticePlaquette X ι) :
          (Fintype.card n : ℝ)⁻¹ * wilsonEnergy ρ (plaquetteHolonomy e U p) ≤
            (4 * δ) ^ 2 / 2 := by
        have h := wilsonEnergy_plaquetteHolonomy_le (e := e) ρ (fun l ↦ (hl l).le) p
        rcases (Nat.cast_nonneg (Fintype.card n) : (0 : ℝ) ≤ _).eq_or_lt with h0 | h0
        · rw [← h0, _root_.inv_zero, zero_mul]; positivity
        · calc (Fintype.card n : ℝ)⁻¹ * wilsonEnergy ρ (plaquetteHolonomy e U p)
              ≤ (Fintype.card n : ℝ)⁻¹ * (Fintype.card n * (4 * δ) ^ 2 / 2) := by gcongr
            _ = (4 * δ) ^ 2 / 2 := by field_simp
      calc _ ≤ ∑ _p : LatticePlaquette X ι, (4 * δ) ^ 2 / 2 :=
            Finset.sum_le_sum fun p _ ↦ hp p
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have := mul_le_mul_of_nonneg_left hsum hx
    linarith
  calc ENNReal.ofReal (Real.exp (-C - x * Fintype.card (LatticePlaquette X ι) * (4 * δ) ^ 2 / 2))
        * μ O ^ Fintype.card (LatticeLink X ι)
      = ∫⁻ _U in univ.pi (fun _ : LatticeLink X ι ↦ O), ENNReal.ofReal (Real.exp
          (-C - x * Fintype.card (LatticePlaquette X ι) * (4 * δ) ^ 2 / 2))
          ∂(Measure.pi fun _ ↦ μ) := by
        rw [setLIntegral_const, Measure.pi_pi, Finset.prod_const, Finset.card_univ]
    _ ≤ ∫⁻ U in univ.pi (fun _ : LatticeLink X ι ↦ O), φ U ∂(Measure.pi fun _ ↦ μ) :=
        setLIntegral_mono_ae' hS hbound
    _ ≤ ∫⁻ U, φ U ∂(Measure.pi fun _ ↦ μ) := setLIntegral_le_lintegral _ _

/-- **The Haar lower bound, per volume** (rs20 (21.25)). Let `|E| ≤ D v` and `|P| ≤ D_P v`, and
`φ(U) ≥ exp(-C v - x ∑_p a_p(U))` for a.e. `U` with all link variables in `O_{δ₀}`,
`0 ≤ x ≤ x_*`. Then for `0 < δ ≤ δ₀`, with `m_δ = μ(O_δ) ∈ (0, 1]`,
`exp(-(C + D_P x_* 4² δ² / 2 + D log (1 / m_δ)) v) ≤ ∫⁻ φ dμ^E`. -/
theorem exp_neg_mul_le_lintegral_pi {φ : (LatticeLink X ι → G) → ℝ≥0∞} {C x xs δ δ₀ v D DP : ℝ}
    (hx : 0 ≤ x) (hxs : x ≤ xs) (hδ₀ : 0 < δ) (hδ : δ ≤ δ₀)
    (hE : (Fintype.card (LatticeLink X ι) : ℝ) ≤ D * v)
    (hP : (Fintype.card (LatticePlaquette X ι) : ℝ) ≤ DP * v)
    (hφ : ∀ᵐ U ∂(Measure.pi fun _ ↦ μ), (∀ l, ‖(ρ (U l) : Matrix n n ℂ) - 1‖ < δ₀) →
      ENNReal.ofReal (Real.exp (-(C * v) - x * ∑ p : LatticePlaquette X ι,
        (Fintype.card n : ℝ)⁻¹ * wilsonEnergy ρ (plaquetteHolonomy e U p))) ≤ φ U) :
    ENNReal.ofReal (Real.exp (-((C + DP * xs * 4 ^ 2 * δ ^ 2 / 2 +
        D * Real.log (1 / (μ {g : G | ‖(ρ g : Matrix n n ℂ) - 1‖ < δ}).toReal)) * v))) ≤
      ∫⁻ U, φ U ∂(Measure.pi fun _ ↦ μ) := by
  set m := μ {g : G | ‖(ρ g : Matrix n n ℂ) - 1‖ < δ}
  have hm₀ : 0 < m := measure_setOf_norm_sub_one_lt_pos μ ρ hδ₀
  have hm₁ : m ≤ 1 := prob_le_one
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hm₁
  have hmr₀ : 0 < m.toReal := ENNReal.toReal_pos hm₀.ne' hmtop
  have hmr₁ : m.toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hm₁
  set L := Real.log (1 / m.toReal) with hL
  have hlog : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hmr₀, one_mul]; exact hmr₁)
  set kE : ℕ := Fintype.card (LatticeLink X ι)
  set kP : ℕ := Fintype.card (LatticePlaquette X ι)
  have hpow : m ^ kE = ENNReal.ofReal (Real.exp (-(kE * L))) := by
    have h : Real.exp (-(kE * L)) = m.toReal ^ kE := by
      rw [hL, one_div, Real.log_inv, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hmr₀]
    rw [h, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hmtop]
  refine le_trans ?_ (exp_mul_measure_pow_le_lintegral_pi e μ ρ hx hδ hφ)
  rw [hpow, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 : x * kP ≤ xs * (DP * v) := mul_le_mul hxs hP (Nat.cast_nonneg _) (hx.trans hxs)
  have h2 : kE * L ≤ D * v * L := mul_le_mul_of_nonneg_right hE hlog
  have h3 : x * kP * (4 * δ) ^ 2 / 2 ≤ xs * (DP * v) * (4 * δ) ^ 2 / 2 := by gcongr
  nlinarith [h1, h2, h3]

end LowerBound

/-! ### The four-dimensional counts -/

/-- The links of a lattice with four directions number `4 |X|`. -/
theorem card_latticeLink_fin_four {X : Type*} [Fintype X] :
    Fintype.card (LatticeLink X (Fin 4)) = 4 * Fintype.card X := by
  rw [Fintype.card_congr LatticeLink.equivProd, Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- The plaquettes of a lattice with four directions number `6 |X|`. -/
theorem card_latticePlaquette_fin_four {X : Type*} [Fintype X] :
    Fintype.card (LatticePlaquette X (Fin 4)) = 6 * Fintype.card X := by
  rw [Fintype.card_congr LatticePlaquette.equivProd, Fintype.card_prod, mul_comm]
  congr 1

end LatticeGauge
