/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexAveragePlaquette

/-!
# Holomorphic CMP 98 Proposition 1: one averaging step

For a complexified field `exp (i Z)` on the fine torus `(ℤ/LN)^ι` with `‖Z‖ ≤ ρ` and plaquettes
within `δ` of `1` near the block `z`, the coarse plaquette `(z; μ ν)` of the analytic
double-contour average `coarseLogC` is within

  `L² e^{2 R ρ} δ + C δ²`

of `1` (`exists_norm_plaquetteHolonomy_coarseLogC_sub_one_le`), `R = 2 d L + 3 L`
(`coarsePlaquetteRadius`), with `ρ₀, δ₀, C` depending on `d`, `L` and `A` only. For `ρ = 0` the
leading coefficient is Bałaban's `L²`; the factor `e^{2 R ρ}` is the norm of the complex frames of
the axial gauge, `1 + O(ρ)`, a summable defect along the tower when `ρ` is of the order of the
spacing.

The gauge-invariant plaquettes, not the linear curl of the curl-aware norm, are what this step
propagates: see `GibbsMeasure.Model.LatticeGauge.ComplexAveragePlaquette` for the reason and for
the ingredients, assembled here: the complex axial gauge from the centre of the block
(`norm_baseAxial_units_sub_one_le`), its logarithm `Z_V`, the covariance of the average
(`blockAverageC_eq_of_gauge`), the Cauchy remainder of the coarse plaquette
(`exists_norm_coarsePlaquetteC_sub_le`) and the identity (48)
(`norm_curlC_linearAverageC_le_of_forall`).
-/

@[expose] public section

open Complex Filter Topology NormedSpace Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### Loops and coarse links of a small field -/

section Small

variable {X : Type*} [AddCommGroup X] (e : ι → X)

/-- **The loops and the coarse link of the analytic average of a small field**: if `‖W‖ ≤ r` and
`log` is bounded by `C ‖a - 1‖` on the ball of radius `ρ` about `1`, with
`e^{K r} - 1 < ρ`, `K = 2 d L + 2 L`, the loops are within `e^{K r} - 1` of `1` and the average
within `e^{C (e^{K r} - 1) + K r} - 1`. -/
theorem norm_loops_blockAverageC_le {ρ Cl : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ < ρ → ‖localLog ℂ A a‖ ≤ Cl * ‖a - 1‖) (hCl : 0 ≤ Cl)
    (L : ℕ) [NeZero L] (W : LatticeLink X ι → A) (y : X) (μ : ι) {r : ℝ} (hr0 : 0 ≤ r)
    (hW : ∀ l, ‖W l‖ ≤ r)
    (hr : Real.exp ((2 * Fintype.card ι * L + 2 * L) * r) - 1 < ρ) :
    (∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy e (expField W) y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A) - 1‖ ≤
        Real.exp ((2 * Fintype.card ι * L + 2 * L) * r) - 1) ∧
    ‖blockAverageC e L W y μ - 1‖ ≤
      Real.exp (Cl * (Real.exp ((2 * Fintype.card ι * L + 2 * L) * r) - 1) +
        (2 * Fintype.card ι * L + 2 * L) * r) - 1 := by
  set K : ℝ := 2 * Fintype.card ι * L + 2 * L with hK
  have hK0 : 0 ≤ K := by positivity
  have hLK : (L : ℝ) ≤ K := by
    have : (0 : ℝ) ≤ 2 * Fintype.card ι * L + L := by positivity
    linarith
  have hloop (t) (ht : t ∈ loopIndex (ι := ι) L) :
      ‖((pathHolonomy e (expField W) y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A) - 1‖ ≤
        Real.exp (K * r) - 1 := by
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    refine (norm_pathHolonomy_expField_sub_one_le e W y _ hW).trans ?_
    have hl : ((blockLoopWord L μ t.2.1 t.2.2).length : ℝ) ≤ K := by
      rw [hK]
      exact_mod_cast Abelian.length_blockLoopWord_le hn hΓ hΓ' μ
    gcongr
  refine ⟨hloop, ?_⟩
  have hY : ‖averageLogC e L W y μ‖ ≤ Cl * (Real.exp (K * r) - 1) := by
    unfold averageLogC
    refine (norm_sum_le _ _).trans ?_
    have hw (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) (ht : t ∈ loopIndex L) :
        ‖((loopWeight L t : ℂ)) • localLog ℂ A ((pathHolonomy e (expField W) y
          (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) : A)‖ ≤
          loopWeight L t * (Cl * (Real.exp (K * r) - 1)) := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (loopWeight_pos (NeZero.pos L) t)]
      refine mul_le_mul_of_nonneg_left ?_ (loopWeight_pos (NeZero.pos L) t).le
      refine (hlog _ ((hloop t ht).trans_lt hr)).trans ?_
      exact mul_le_mul_of_nonneg_left (hloop t ht) hCl
    refine (Finset.sum_le_sum hw).trans_eq ?_
    rw [← Finset.sum_mul, sum_loopWeight (NeZero.pos L), one_mul]
  have hS : ‖((pathHolonomy e (expField W) y (List.replicate L (μ, true)) :
      Aˣ) : A) - 1‖ ≤ Real.exp (K * r) - 1 := by
    refine (norm_pathHolonomy_expField_sub_one_le e W y _ hW).trans ?_
    rw [List.length_replicate]
    gcongr
  have hE := NormedSpace.norm_exp_sub_one_le (averageLogC e L W y μ)
  unfold blockAverageC
  refine (norm_mul_sub_one_le _ _).trans ?_
  have hYe : Real.exp ‖averageLogC e L W y μ‖ ≤ Real.exp (Cl * (Real.exp (K * r) - 1)) :=
    Real.exp_le_exp.2 hY
  calc (1 + ‖NormedSpace.exp (averageLogC e L W y μ) - 1‖) *
        (1 + ‖((pathHolonomy e (expField W) y (List.replicate L (μ, true)) : Aˣ) : A) - 1‖) - 1
      ≤ Real.exp (Cl * (Real.exp (K * r) - 1)) * Real.exp (K * r) - 1 := by
        have := mul_le_mul (show 1 + ‖NormedSpace.exp (averageLogC e L W y μ) - 1‖ ≤
          Real.exp (Cl * (Real.exp (K * r) - 1)) by linarith)
          (show 1 + ‖((pathHolonomy e (expField W) y (List.replicate L (μ, true)) : Aˣ) : A) -
            1‖ ≤ Real.exp (K * r) by linarith) (by positivity) (by positivity)
        linarith
    _ = Real.exp (Cl * (Real.exp (K * r) - 1) + K * r) - 1 := by rw [Real.exp_add]

end Small

/-! ### One averaging step -/

section Step

variable (ι L) in
/-- The radius `2 d L + 3 L` about the centre of a block within which one averaging step reads the
links for the coarse plaquette at the block. -/
def coarsePlaquetteRadius (L : ℕ) : ℕ :=
  2 * Fintype.card ι * L + 3 * L

variable {L : ℕ} [NeZero L]

omit [CStarAlgebra A] [LinearOrder ι] in
theorem two_mul_valMinAbs_add_one_le {M : ℕ} [NeZero M] {x y : ι → ZMod M} {R : ℕ}
    (hRM : 2 * (R + 1) ≤ M) (hx : torusDist x y ≤ R) (κ : ι) :
    2 * ((x κ - y κ).valMinAbs + 1) ≤ M := by
  have h1 := Abelian.natAbs_valMinAbs_le_torusDist x y κ
  have h2 : (x κ - y κ).valMinAbs.natAbs ≤ R := by exact_mod_cast h1.trans hx
  have h3 := Int.le_natAbs (a := (x κ - y κ).valMinAbs)
  have h4 : ((x κ - y κ).valMinAbs.natAbs : ℤ) ≤ R := by exact_mod_cast h2
  have h5 : ((2 * (R + 1) : ℕ) : ℤ) ≤ M := by exact_mod_cast hRM
  push_cast at h5
  linarith

omit [CStarAlgebra A] in
theorem torusDist_le_one_of_mem_plaquette {M : ℕ} [NeZero M] (x : ι → ZMod M) (κ : ι) :
    torusDist (x + Pi.single κ 1) x ≤ 1 := by
  rw [torusDist_comm]
  exact torusDist_add_single_le x κ

omit [Fintype ι] [LinearOrder ι] in
/-- The links of `exp (i Z)` and their inverses have norm at most `e^ρ` when `‖Z‖ ≤ ρ`. -/
theorem norm_coe_expField_le {X : Type*} (Z : LatticeLink X ι → A) {ρ : ℝ}
    (hZ : ∀ l, ‖Z l‖ ≤ ρ) (l : LatticeLink X ι) :
    ‖((expField Z l : Aˣ) : A)‖ ≤ Real.exp ρ ∧
      ‖(((expField Z l)⁻¹ : Aˣ) : A)‖ ≤ Real.exp ρ := by
  rw [coe_expField, coe_expField_inv]
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  constructor
  · refine (NormedSpace.norm_exp_le_exp_norm norm_one_le_one _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hZ l
  · refine (NormedSpace.norm_exp_le_exp_norm norm_one_le_one _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    exact hZ l

/-- **The complex frames of the axial gauge**: within `torusDist x y ≤ R` the frame `u x` of the
axial gauge of `exp (i Z)` from `y` satisfies `‖u x‖ ‖u x⁻¹‖ ≤ e^{2 R ρ}` when `‖Z‖ ≤ ρ`. -/
theorem norm_baseFrame_expField_mul_le {M : ℕ} [NeZero M] (Z : LatticeLink (ι → ZMod M) ι → A)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hZ : ∀ l, ‖Z l‖ ≤ ρ) (y x : ι → ZMod M) {R : ℕ}
    (hx : torusDist x y ≤ R) :
    ‖((baseFrame (expField Z) y x : Aˣ) : A)‖ *
      ‖(((baseFrame (expField Z) y x)⁻¹ : Aˣ) : A)‖ ≤ Real.exp (2 * R * ρ) := by
  have hK1 : 1 ≤ Real.exp ρ := Real.one_le_exp hρ0
  obtain ⟨h1, h2⟩ := norm_pathHolonomy_units_le (e := (Pi.single · (1 : ZMod M))) hK1
    (norm_coe_expField_le Z hZ) y
    (axialWord (Finset.univ : Finset ι).toList (Abelian.torusOffset y x))
  have hlen : ((axialWord (Finset.univ : Finset ι).toList
      (Abelian.torusOffset y x)).length : ℝ) ≤ R := by
    rw [Abelian.length_axialWord_torusOffset]
    exact hx
  have hlen' : (axialWord (Finset.univ : Finset ι).toList
      (Abelian.torusOffset y x)).length ≤ R := by exact_mod_cast hlen
  have hKR := pow_le_pow_right₀ hK1 hlen'
  calc _ ≤ Real.exp ρ ^ R * Real.exp ρ ^ R :=
        mul_le_mul (h1.trans hKR) (h2.trans hKR) (norm_nonneg _) (by positivity)
    _ = Real.exp (2 * R * ρ) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring

/-- **The links of the complex axial gauge**: if the plaquettes of `exp (i Z)` within `R + 1` of
`y` are within `δ` of `1` and `‖Z‖ ≤ ρ ≤ 1`, the links of its axial gauge from `y` within `R` of
`y` are within `R e^{2 R + 13} δ` of `1`. -/
theorem norm_baseAxial_expField_sub_one_le {M : ℕ} [NeZero M]
    (Z : LatticeLink (ι → ZMod M) ι → A) {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 ≤ δ)
    (hZ : ∀ l, ‖Z l‖ ≤ ρ) (y : ι → ZMod M) {R : ℕ} (hRM : 2 * (R + 1) ≤ M)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι, torusDist p.site y ≤ R + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ ≤ δ)
    (l : LatticeLink (ι → ZMod M) ι) (hl : torusDist l.site y ≤ R) :
    ‖((baseAxial (expField Z) y l : Aˣ) : A) - 1‖ ≤ R * Real.exp (2 * R + 13) * δ := by
  obtain ⟨x, κ⟩ := l
  change torusDist x y ≤ R at hl
  have h := norm_baseAxial_units_sub_one_le (Real.one_le_exp hρ0) (norm_coe_expField_le Z hZ)
    hδ0 y x κ hl (fun p hp' ↦ hp p (by linarith)) (two_mul_valMinAbs_add_one_le hRM hl κ)
  refine h.trans ?_
  have hKe : Real.exp ρ ^ (2 * R + 13) ≤ Real.exp (2 * R + 13) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  gcongr

/-- **The logarithm of the complex axial gauge**: under the hypotheses of
`norm_baseAxial_expField_sub_one_le`, and with `log` defined and bounded by `C ‖a - 1‖` on the
ball of radius `ρ_c > R e^{2 R + 13} δ`, a field `Z_V` with `‖Z_V‖ ≤ C R e^{2 R + 13} δ` has
`exp (i Z_V)` equal to the axial gauge of `exp (i Z)` from `y` on the links within `R` of `y`. -/
theorem exists_axialLog {ρc Cl : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ < ρc → exp (localLog ℂ A a) = a ∧ ‖localLog ℂ A a‖ ≤ Cl * ‖a - 1‖)
    (hCl : 0 ≤ Cl) {M : ℕ} [NeZero M] (Z : LatticeLink (ι → ZMod M) ι → A) {ρ δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 ≤ δ) (hZ : ∀ l, ‖Z l‖ ≤ ρ) (y : ι → ZMod M) {R : ℕ}
    (hRM : 2 * (R + 1) ≤ M)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι, torusDist p.site y ≤ R + 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ ≤ δ)
    (hδc : R * Real.exp (2 * R + 13) * δ < ρc) :
    ∃ ZV : LatticeLink (ι → ZMod M) ι → A, ‖ZV‖ ≤ Cl * (R * Real.exp (2 * R + 13)) * δ ∧
      ∀ l, torusDist l.site y ≤ R → expField ZV l = baseAxial (expField Z) y l := by
  classical
  have hV := norm_baseAxial_expField_sub_one_le Z hρ0 hρ1 hδ0 hZ y hRM hp
  refine ⟨fun l ↦ if torusDist l.site y ≤ R then
    -(I • localLog ℂ A ((baseAxial (expField Z) y l : Aˣ) : A)) else 0, ?_, fun l hl ↦ ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hCl (by positivity)) hδ0)).2
      fun l ↦ ?_
    by_cases hl : torusDist l.site y ≤ R
    · simp only [hl, ↓reduceIte, norm_neg, norm_smul, Complex.norm_I, one_mul]
      refine ((hlog _ ((hV l hl).trans_lt hδc)).2).trans ?_
      exact (mul_le_mul_of_nonneg_left (hV l hl) hCl).trans_eq (by ring)
    · simp only [hl, ↓reduceIte, norm_zero]
      exact mul_nonneg (mul_nonneg hCl (by positivity)) hδ0
  · apply Units.ext
    rw [coe_expField]
    simp only [hl, ↓reduceIte]
    rw [smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg,
      (hlog _ ((hV l hl).trans_lt hδc)).1]

/-- **The curls of the axial logarithm**: if `exp (i Z_V)` is the axial gauge of `exp (i Z)` from
`y` on the links within `R` of `y`, `4 ‖Z_V‖ ≤ 1` and `‖Z‖ ≤ ρ`, the curl of `Z_V` on a square at
`x₀` with `torusDist x₀ y + 1 ≤ R` whose plaquette of `exp (i Z)` is within `δ` of `1` is at most
`e^{2 R ρ} δ + (3/4) (4 ‖Z_V‖)²`. -/
theorem norm_curlC_le_of_eq_baseAxial {M : ℕ} [NeZero M] (Z ZV : LatticeLink (ι → ZMod M) ι → A)
    {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hZ : ∀ l, ‖Z l‖ ≤ ρ) (y : ι → ZMod M) {R : ℕ}
    (hV : ∀ l, torusDist l.site y ≤ R → expField ZV l = baseAxial (expField Z) y l)
    (h4 : 4 * ‖ZV‖ ≤ 1) {x₀ : ι → ZMod M} {μ ν : ι} (hμν : μ < ν)
    (hx : torusDist x₀ y + 1 ≤ R)
    (hδ : ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) ⟨x₀, μ, ν, hμν⟩ : Aˣ) : A) - 1‖ ≤
      δ) :
    ‖curlC (Pi.single · 1) ZV ⟨x₀, μ, ν, hμν⟩‖ ≤
      Real.exp (2 * R * ρ) * δ + 3 / 4 * (4 * ‖ZV‖) ^ 2 := by
  have hnear (κ : ι) : torusDist (x₀ + Pi.single κ 1) y ≤ R := by
    linarith [torusDist_triangle (x₀ + Pi.single κ 1) x₀ y,
      torusDist_le_one_of_mem_plaquette x₀ κ]
  have hnear0 : torusDist x₀ y ≤ R := by linarith
  have hqV : plaquetteHolonomy (Pi.single · 1) (expField ZV) ⟨x₀, μ, ν, hμν⟩ =
      plaquetteHolonomy (Pi.single · 1) (baseAxial (expField Z) y) ⟨x₀, μ, ν, hμν⟩ := by
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [hV ⟨x₀, μ⟩ hnear0, hV ⟨x₀ + Pi.single μ 1, ν⟩ (hnear μ),
      hV ⟨x₀ + Pi.single ν 1, μ⟩ (hnear ν), hV ⟨x₀, ν⟩ hnear0]
  have hqU : plaquetteHolonomy (Pi.single · 1) (baseAxial (expField Z) y) ⟨x₀, μ, ν, hμν⟩ =
      baseFrame (expField Z) y x₀ *
        plaquetteHolonomy (Pi.single · 1) (expField Z) ⟨x₀, μ, ν, hμν⟩ *
          (baseFrame (expField Z) y x₀)⁻¹ :=
    plaquetteHolonomy_gaugeTransform _ _ _ _
  have hconj : ‖((plaquetteHolonomy (Pi.single · 1) (expField ZV) ⟨x₀, μ, ν, hμν⟩ : Aˣ) :
      A) - 1‖ ≤ Real.exp (2 * R * ρ) * δ := by
    rw [hqV, hqU]
    have h := norm_units_conj_sub_one_le (baseFrame (expField Z) y x₀)⁻¹
      (plaquetteHolonomy (Pi.single · 1) (expField Z) ⟨x₀, μ, ν, hμν⟩)
    rw [inv_inv] at h
    refine h.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul (norm_baseFrame_expField_mul_le Z hρ0 hZ y x₀ hnear0) hδ (norm_nonneg _)
      (by positivity)
  exact (norm_curlC_le_of_expField (Pi.single · 1) ZV ⟨x₀, μ, ν, hμν⟩
    (fun l _ ↦ norm_le_pi_norm ZV l) h4).trans (by linarith)

/-- **A coarse link of the analytic average under a local complex gauge transformation**: if
`exp (i W')` is the gauge transform of `exp (i W)` by `u` on the links within `2 d L + 2 L` of the
centre `y` of the block of `c`, both fields are bounded by `r` with the loops and averages in the
domain of `log` (`h₁`, `h₂`), and `‖u y‖ ‖u y⁻¹‖ ≤ E`, the coarse link `c` of `exp (i W')` is
`u y (exp (i W))_c u (y + L e_μ)⁻¹`. -/
theorem coe_expField_coarseLogC_eq_of_gauge {ρc Cl : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ < ρc → exp (localLog ℂ A a) = a ∧
      ‖localLog ℂ A a‖ ≤ Cl * ‖a - 1‖ ∧
      ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρc →
        localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (hρc : 0 < ρc) (hCl : 0 ≤ Cl) {N : ℕ} [NeZero N]
    (W W' : LatticeLink (ι → ZMod (L * N)) ι → A) (u : (ι → ZMod (L * N)) → Aˣ)
    (c : LatticeLink (ι → ZMod N) ι) {E r : ℝ} (hE : 1 ≤ E) (hr0 : 0 ≤ r)
    (h₁ : Real.exp ((2 * Fintype.card ι * L + 2 * L) * r) - 1 < ρc / E)
    (h₂ : Real.exp (Cl * (Real.exp ((2 * Fintype.card ι * L + 2 * L) * r) - 1) +
      (2 * Fintype.card ι * L + 2 * L) * r) - 1 < ρc / E)
    (hW : ∀ l, ‖W l‖ ≤ r) (hW' : ∀ l, ‖W' l‖ ≤ r)
    (hu : ‖((u (torusBlockCenter L N c.site) : Aˣ) : A)‖ *
      ‖(((u (torusBlockCenter L N c.site))⁻¹ : Aˣ) : A)‖ ≤ E)
    (hread : ∀ l, torusDist l.site (torusBlockCenter L N c.site) ≤
        2 * Fintype.card ι * L + 2 * L →
      expField W' l = u l.site * expField W l * (u (LatticeLink.target (Pi.single · 1) l))⁻¹) :
    ((expField (coarseLogC L N W') c : Aˣ) : A) =
      (u (torusBlockCenter L N c.site) : A) * ((expField (coarseLogC L N W) c : Aˣ) : A) *
        (((u (torusBlockCenter L N c.site + L • Pi.single c.dir 1))⁻¹ : Aˣ) : A) := by
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have hEne : E ≠ 0 := hE0.ne'
  have hE1 : ρc / E ≤ ρc := div_le_self hρc.le hE
  have hsmall (V : LatticeLink (ι → ZMod (L * N)) ι → A) (hV : ∀ l, ‖V l‖ ≤ r) :
      (∀ t ∈ loopIndex (ι := ι) L, ‖((pathHolonomy (Pi.single · 1) (expField V)
        (torusBlockCenter L N c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ <
          ρc / E) ∧
      ‖blockAverageC (Pi.single · 1) L V (torusBlockCenter L N c.site) c.dir - 1‖ < ρc := by
    obtain ⟨hl, hb⟩ := norm_loops_blockAverageC_le (Pi.single · 1)
      (fun a ha ↦ (hlog a ha).2.1) hCl L V (torusBlockCenter L N c.site) c.dir hr0 hV
      (h₁.trans_le hE1)
    exact ⟨fun t ht ↦ (hl t ht).trans_lt h₁, hb.trans_lt (h₂.trans_le hE1)⟩
  have hexpc (V : LatticeLink (ι → ZMod (L * N)) ι → A)
      (hB : ‖blockAverageC (Pi.single · 1) L V (torusBlockCenter L N c.site) c.dir - 1‖ < ρc) :
      ((expField (coarseLogC L N V) c : Aˣ) : A) =
        blockAverageC (Pi.single · 1) L V (torusBlockCenter L N c.site) c.dir := by
    rw [coe_expField]
    simp only [coarseLogC]
    rw [smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, (hlog _ hB).1]
  obtain ⟨hlW, hbW⟩ := hsmall W hW
  rw [hexpc W' (hsmall W' hW').2, hexpc W hbW]
  refine blockAverageC_eq_of_gauge (fun a ha w hw ↦ (hlog a ha).2.2 w hw) L W W' u _ c.dir
    (fun l hl ↦ hread l ?_) (fun t ht ↦ ⟨(hlW t ht).trans_le hE1, ?_⟩)
  · rcases hl with ⟨t, ht, hl⟩ | hl
    · obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
      refine (torusDist_le_of_mem_pathLinks hl).trans ?_
      exact_mod_cast Abelian.length_blockLoopWord_le hn hΓ hΓ' c.dir
    · refine (torusDist_le_of_mem_pathLinks hl).trans ?_
      rw [List.length_replicate]
      have : (0 : ℝ) ≤ 2 * Fintype.card ι * L + L := by positivity
      linarith
  · calc _ ≤ E * ‖((pathHolonomy (Pi.single · 1) (expField W) (torusBlockCenter L N c.site)
            (blockLoopWord L c.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ :=
          mul_le_mul_of_nonneg_right hu (norm_nonneg _)
      _ < E * (ρc / E) := mul_lt_mul_of_pos_left (hlW t ht) hE0
      _ = ρc := by field_simp

/-- **The coarse plaquette of the analytic average is invariant under a local complex gauge
transformation equal to `1` at the centre `y` of the block**: under the hypotheses of
`coe_expField_coarseLogC_eq_of_gauge` for the four links of the coarse plaquette
`(z; μ ν)`, with the transformation on the links within `coarsePlaquetteRadius ι L` of `y` and
`‖u x‖ ‖u x⁻¹‖ ≤ E` within `L` of `y`. -/
theorem plaquetteHolonomy_coarseLogC_eq_of_gauge {ρc Cl : ℝ}
    (hlog : ∀ a : A, ‖a - 1‖ < ρc → exp (localLog ℂ A a) = a ∧
      ‖localLog ℂ A a‖ ≤ Cl * ‖a - 1‖ ∧
      ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρc →
        localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A))
    (hρc : 0 < ρc) (hCl : 0 ≤ Cl) {N : ℕ} [NeZero N]
    (W W' : LatticeLink (ι → ZMod (L * N)) ι → A) (u : (ι → ZMod (L * N)) → Aˣ)
    (z : ι → ZMod N) (μ ν : ι) (hμν : μ < ν) {E r : ℝ} (hE : 1 ≤ E) (hr0 : 0 ≤ r)
    (h₁ : Real.exp ((2 * Fintype.card ι * L + 2 * L) * r) - 1 < ρc / E)
    (h₂ : Real.exp (Cl * (Real.exp ((2 * Fintype.card ι * L + 2 * L) * r) - 1) +
      (2 * Fintype.card ι * L + 2 * L) * r) - 1 < ρc / E)
    (hW : ∀ l, ‖W l‖ ≤ r) (hW' : ∀ l, ‖W' l‖ ≤ r) (hu1 : u (torusBlockCenter L N z) = 1)
    (hu : ∀ x, torusDist x (torusBlockCenter L N z) ≤ L →
      ‖((u x : Aˣ) : A)‖ * ‖(((u x)⁻¹ : Aˣ) : A)‖ ≤ E)
    (hread : ∀ l, torusDist l.site (torusBlockCenter L N z) ≤ coarsePlaquetteRadius ι L →
      expField W' l = u l.site * expField W l * (u (LatticeLink.target (Pi.single · 1) l))⁻¹) :
    plaquetteHolonomy (Pi.single · 1) (expField (coarseLogC L N W')) ⟨z, μ, ν, hμν⟩ =
      plaquetteHolonomy (Pi.single · 1) (expField (coarseLogC L N W)) ⟨z, μ, ν, hμν⟩ := by
  have hR : (2 * Fintype.card ι * L + 2 * L : ℝ) + L = coarsePlaquetteRadius ι L := by
    simp only [coarsePlaquetteRadius]
    push_cast
    ring
  have hlink (c : LatticeLink (ι → ZMod N) ι)
      (hc : torusDist (torusBlockCenter L N c.site) (torusBlockCenter L N z) ≤ L) :
      expField (coarseLogC L N W') c = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (fun z' ↦ u (torusBlockCenter L N z'))
          (expField (coarseLogC L N W)) c := by
    apply Units.ext
    have h := coe_expField_coarseLogC_eq_of_gauge hlog hρc hCl W W' u c hE hr0 h₁ h₂ hW hW'
      (hu _ hc) fun l hl ↦ hread l (by
        linarith [torusDist_triangle l.site (torusBlockCenter L N c.site) (torusBlockCenter L N z)])
    rw [h]
    simp only [gaugeTransform, LatticeLink.target, torusBlockCenter_add_single, Units.val_mul]
  have hd0 : torusDist (torusBlockCenter L N z) (torusBlockCenter L N z) ≤ L := by
    rw [torusDist_self]
    positivity
  have hdμ : torusDist (torusBlockCenter L N (z + Pi.single μ 1)) (torusBlockCenter L N z) ≤ L := by
    rw [torusBlockCenter_add_single]
    exact Abelian.torusDist_add_nsmul_single_le _ L μ
  have hdν : torusDist (torusBlockCenter L N (z + Pi.single ν 1)) (torusBlockCenter L N z) ≤ L := by
    rw [torusBlockCenter_add_single]
    exact Abelian.torusDist_add_nsmul_single_le _ L ν
  have h₁' : plaquetteHolonomy (Pi.single · 1) (expField (coarseLogC L N W')) ⟨z, μ, ν, hμν⟩ =
      plaquetteHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (fun z' ↦ u (torusBlockCenter L N z'))
          (expField (coarseLogC L N W))) ⟨z, μ, ν, hμν⟩ := by
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [hlink ⟨z, μ⟩ hd0, hlink ⟨z + Pi.single μ 1, ν⟩ hdμ,
      hlink ⟨z + Pi.single ν 1, μ⟩ hdν, hlink ⟨z, ν⟩ hd0]
  rw [h₁', plaquetteHolonomy_gaugeTransform]
  simp only [hu1, one_mul, inv_one, mul_one]

variable (A L) in
/-- **Holomorphic CMP 98 Proposition 1, one step**: see the module documentation. -/
theorem exists_norm_plaquetteHolonomy_coarseLogC_sub_one_le :
    ∃ ρ₀ > 0, ∃ δ₀ > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N]
      (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (z : ι → ZMod N) (μ ν : ι) (hμν : μ < ν)
      (ρ δ : ℝ), 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → 0 ≤ ρ → 0 ≤ δ → ρ ≤ ρ₀ →
      δ ≤ δ₀ → (∀ l, ‖Z l‖ ≤ ρ) →
      (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
        torusDist p.site (torusBlockCenter L N z) ≤ coarsePlaquetteRadius ι L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ ≤ δ) →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField (coarseLogC L N Z)) ⟨z, μ, ν, hμν⟩ :
          Aˣ) : A) - 1‖ ≤
        L ^ 2 * Real.exp (2 * coarsePlaquetteRadius ι L * ρ) * δ + C * δ ^ 2 := by
  classical
  obtain ⟨ρc, hρc, Cl, hCl, hlogc⟩ := exists_localLog_conj A
  obtain ⟨rD, hrD, CD, hCD, hD⟩ := exists_norm_coarsePlaquetteC_sub_le (ι := ι) A L
  set R : ℕ := coarsePlaquetteRadius ι L with hR
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hLd : (0 : ℝ) ≤ Fintype.card ι * L := by positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (2 * R) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by
    rw [hE]
    exact Real.one_le_exp (by positivity)
  have hE0 : 0 < E := zero_lt_one.trans_le hE1
  obtain ⟨cV, hcV⟩ : ∃ c : ℝ, c = R * Real.exp (2 * R + 13) := ⟨_, rfl⟩
  have hcV0 : 0 ≤ cV := by
    rw [hcV]
    positivity
  obtain ⟨r₁, hr₁, hr₁φ⟩ := exists_pos_forall_lt_of_tendsto
    (φ := fun r ↦ max (Real.exp ((2 * Fintype.card ι * L + 2 * L) * r) - 1)
      (Real.exp (Cl * (Real.exp ((2 * Fintype.card ι * L + 2 * L) * r) - 1) +
        (2 * Fintype.card ι * L + 2 * L) * r) - 1))
    (Continuous.max (by fun_prop) (by fun_prop)).continuousAt (by simp) (div_pos hρc hE0)
  have hφ := hr₁φ r₁ hr₁.le le_rfl
  beta_reduce at hφ
  obtain ⟨cR, hcR⟩ : ∃ c : ℝ, c = Cl * cV + 1 := ⟨_, rfl⟩
  have hcR0 : 0 < cR := by
    rw [hcR]
    linarith [mul_nonneg hCl hcV0]
  refine ⟨min 1 r₁, lt_min one_pos hr₁,
    min (ρc / (2 * (cV + 1))) (min (rD / cR) (min (1 / 4 / cR) (r₁ / cR))),
    lt_min (div_pos hρc (by linarith)) (lt_min (div_pos hrD hcR0)
      (lt_min (div_pos (by norm_num) hcR0) (div_pos hr₁ hcR0))),
    (12 * L ^ 2 + CD) * (Cl * cV) ^ 2, mul_nonneg (add_nonneg (by positivity) hCD) (sq_nonneg _),
    fun N _ Z z μ ν hμν ρ δ hN hρ0 hδ0 hρ hδ hZ hp ↦ ?_⟩
  have hρ1 : ρ ≤ 1 := hρ.trans (min_le_left _ _)
  have hρr : ρ ≤ r₁ := hρ.trans (min_le_right _ _)
  have hδc : δ ≤ ρc / (2 * (cV + 1)) := hδ.trans (min_le_left _ _)
  have hδD : δ ≤ rD / cR := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ 1 / 4 / cR :=
    hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδr : δ ≤ r₁ / cR :=
    hδ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcVδ : cV * δ < ρc := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (cV + 1))).1 hδc
    nlinarith [mul_nonneg hcV0 hδ0]
  -- the logarithm of the axial gauge from the centre of the block
  obtain ⟨ZV, hZVn, hZV⟩ := exists_axialLog (fun a ha ↦ ⟨(hlogc a ha).1, (hlogc a ha).2.1⟩) hCl
    Z hρ0 hρ1 hδ0 hZ (torusBlockCenter L N z) hN hp (by rw [← hcV]; exact hcVδ)
  rw [← hcV] at hZVn
  have hrV0 : 0 ≤ ‖ZV‖ := norm_nonneg _
  have hrVc : ‖ZV‖ ≤ cR * δ := hZVn.trans (by rw [hcR, add_mul, one_mul]; linarith)
  have hrVD : ‖ZV‖ ≤ rD := hrVc.trans (by have := (le_div_iff₀ hcR0).1 hδD; linarith)
  have hrV4 : 4 * ‖ZV‖ ≤ 1 := by
    have := (le_div_iff₀ hcR0).1 hδ4
    linarith
  have hrVr : ‖ZV‖ ≤ r₁ := hrVc.trans (by have := (le_div_iff₀ hcR0).1 hδr; linarith)
  -- its coarse plaquette is that of `Z`
  have hLR : (L : ℝ) ≤ R := by
    simp only [hR, coarsePlaquetteRadius]
    push_cast
    linarith
  have huy : baseFrame (expField Z) (torusBlockCenter L N z) (torusBlockCenter L N z) = 1 := by
    simp [baseFrame, Abelian.torusOffset_self, axialWord_zero]
  have hplaq := plaquetteHolonomy_coarseLogC_eq_of_gauge hlogc hρc hCl Z ZV
    (baseFrame (expField Z) (torusBlockCenter L N z)) z μ ν hμν hE1 hr₁.le
    ((le_max_left _ _).trans_lt hφ) ((le_max_right _ _).trans_lt hφ)
    (fun l ↦ (hZ l).trans hρr) (fun l ↦ (norm_le_pi_norm ZV l).trans hrVr) huy
    (fun x hx ↦ (norm_baseFrame_expField_mul_le Z hρ0 hZ _ x (hx.trans hLR)).trans
      (by rw [hE]; exact Real.exp_le_exp.2 (by nlinarith [Nat.cast_nonneg (α := ℝ) R])))
    (fun l hl ↦ hZV l hl)
  -- the curls of the axial logarithm on the squares of the block
  have hsq : ∀ n ∈ blockOffsets L, ∀ s ∈ Finset.range L, ∀ t ∈ Finset.range L,
      ‖curlC (Pi.single · 1) ZV ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 +
        s • Pi.single μ 1 + t • Pi.single ν 1, μ, ν, hμν⟩‖ ≤
          Real.exp (2 * R * ρ) * δ + 3 / 4 * (4 * ‖ZV‖) ^ 2 := by
    intro n hn s hs t ht
    have h := torusDist_blockOffset_add_le (torusBlockCenter L N z) hn s t μ ν
    have hs' : (s : ℝ) ≤ L := by exact_mod_cast (Finset.mem_range.1 hs).le
    have ht' : (t : ℝ) ≤ L := by exact_mod_cast (Finset.mem_range.1 ht).le
    have hRq : (Fintype.card ι * L + 2 * L : ℝ) + 1 ≤ R := by
      simp only [hR, coarsePlaquetteRadius]
      push_cast
      linarith
    generalize torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 + s • Pi.single μ 1 +
      t • Pi.single ν 1 = x₀ at h ⊢
    have hx : torusDist x₀ (torusBlockCenter L N z) + 1 ≤ R := by linarith
    have hx' : torusDist x₀ (torusBlockCenter L N z) ≤ R + 1 := by linarith
    exact norm_curlC_le_of_eq_baseAxial Z ZV hρ0 hZ _ hZV hrV4 hμν hx (hp ⟨x₀, μ, ν, hμν⟩ hx')
  -- assembly
  have hcurl := norm_curlC_linearAverageC_le_of_forall ZV z hμν hsq
  have hcau := hD N ⟨z, μ, ν, hμν⟩ ZV hrVD
  rw [← hplaq]
  have htri := norm_add_le (((plaquetteHolonomy (Pi.single · 1) (expField (coarseLogC L N ZV))
      ⟨z, μ, ν, hμν⟩ : Aˣ) : A) - 1 -
      I • curlC (Pi.single · 1) (linearAverageC L N ZV) ⟨z, μ, ν, hμν⟩)
    (I • curlC (Pi.single · 1) (linearAverageC L N ZV) ⟨z, μ, ν, hμν⟩)
  rw [sub_add_cancel, norm_smul, Complex.norm_I, one_mul] at htri
  have hC0 : 0 ≤ 12 * (L : ℝ) ^ 2 + CD := by positivity
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrV0 hZVn 2) hC0
  linarith

end Step

end LatticeGauge
