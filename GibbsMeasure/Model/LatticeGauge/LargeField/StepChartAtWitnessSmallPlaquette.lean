/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeWitnessCurved

/-!
# A background whose plaquettes are much smaller than its links, at the one-step bound (139)

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 98 (1985) 17, §D, (109), (139)–(140) (extract D l.9, l.263): the one-step kernel
bound of the bundle `IsStepChartAt` carries the remainder `C₁′ α Q″|w|`, `α` a bound of the
plaquettes of the background with corners in the double block. Here it is applied at the step of
CMP 109 (0.4) at a background whose plaquettes are of the size `a` of one link curvature while its
links are of the size of the jumps of a gauge function: the pure gauge along one Hermitian
direction `H` times a single-link curvature `a H`, all values multiples of `H` (so the plaquette is
`exp (i curl Y)` exactly).

* `exp_smul_mul_exp_smul_eq_exp_add_smul` — `exp (s H) exp (s′ H) = exp ((s + s′) H)`.
* `coe_plaquetteHolonomy_expField_ofReal_smul` — for a field of real multiples of one element the
  plaquette is the exponential of its curl.
* `exists_norm_fderiv_stepChartAt_le_of_pureGauge_add_single` — **the witness**.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **Exponentials of multiples of one element multiply as scalars**:
`exp (s H) exp (s′ H) = exp ((s + s′) H)` (the multiples of `H` commute). -/
theorem exp_smul_mul_exp_smul_eq_exp_add_smul (s s' : ℂ) (H : A) :
    exp (s • H) * exp (s' • H) = exp ((s + s') • H) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [add_smul, NormedSpace.exp_add_of_commute (((Commute.refl H).smul_left s).smul_right s')]

omit [Fintype ι] in
/-- **The plaquette of a field of real multiples of one element is the exponential of its curl**
(CMP 98 (109) for commuting values): for `Y l = t(l) H`, `t` real,
`exp (i Y)(∂p) = exp (i (t₁ + t₂ − t₃ − t₄) H)`, `tᵢ` the values on the four links of `p` in the
order of the plaquette. -/
theorem coe_plaquetteHolonomy_expField_ofReal_smul {M : ℕ}
    (t : LatticeLink (ι → ZMod M) ι → ℝ) (H : A) (p : LatticePlaquette (ι → ZMod M) ι) :
    ((plaquetteHolonomy (Pi.single · 1) (expField fun l ↦ ((t l : ℝ) : ℂ) • H) p : Aˣ) : A) =
      exp ((I * ((t ⟨p.site, p.dir1⟩ + t ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
        t ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - t ⟨p.site, p.dir2⟩ : ℝ) : ℂ)) • H) := by
  simp only [plaquetteHolonomy, squareHolonomy, Units.val_mul, coe_expField, coe_expField_inv,
    smul_smul, ← neg_smul, exp_smul_mul_exp_smul_eq_exp_add_smul]
  congr 2
  push_cast
  ring

variable (A) in
/-- **A background whose plaquettes are much smaller than its links, at the one-step bound (139)
of the step of (0.4)** (CMP 98 (109), (139)–(140), extract D l.9, l.263; AT LINK-SMALL
BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all
`V₀` with the plaquette bound (109); the regular-background form is owed). WEAKER THAN THE PRINT:
one step, at a background along one Hermitian direction `H` (all values commute); the constants
`r₀`, `C₁′` are those of the (0.4) bundle (of `d`, `L` and the algebra, a READING). A WITNESS:
the background `Y l = (θ(l₋) − θ(l₊) + a [l = ⟨0, μ⟩]) H` — the pure gauge of
`u(x) = exp (i θ(x) H)` times the curvature `a H` on the one link `⟨0, μ⟩` — is Hermitian with
`‖Y‖ ≤ r₀`; its link `⟨0, ν⟩` has the size `|θ(0) − θ(e_ν)| ‖H‖` of a jump of `θ`; every one of
its plaquettes is within `α = 4 a ‖H‖` of `1`, whatever `θ`; its plaquette `⟨0, μ, ν⟩` is
`exp (i a H) ≠ 1`; and the bound (139) of the bundle holds at every coarse link `c` with the
remainder `C₁′ α Q″|w|` at that `α`. So for `a ‖H‖` small against a jump of `θ` the plaquette
bound `α > 0` is much smaller than the links (`0 < α < 8 ‖Y‖`). BINDERS: `r₀`, `C₁′`, `τ` are
chosen first, then the threshold `M₀`, the torus `M`, the directions, `H`, `θ`, `a`. DOES NOT
SHOW: that `C₁′ > 0` is needed (for this commuting background the chart need not depend on it);
a non-commuting background; the composite at such a background. -/
theorem exists_norm_fderiv_stepChartAt_le_of_pureGauge_add_single [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r₀ > 0, ∃ C₁' ≥ 0, ∃ τ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
      ∀ (μ ν : ι) (hμν : μ < ν) (H : selfAdjoint A), H ≠ 0 →
      ∀ (θ : (ι → ZMod (L * M)) → ℝ), (∀ x, |θ x| * ‖(H : A)‖ ≤ τ) →
      ∀ a : ℝ, 0 < a → a * ‖(H : A)‖ ≤ τ →
      ∀ Y : LatticeLink (ι → ZMod (L * M)) ι → A,
      (∀ l, Y l = ((θ l.site - θ (l.site + Pi.single l.dir 1) +
        (if l = ⟨0, μ⟩ then a else 0) : ℝ) : ℂ) • (H : A)) →
      fieldStar Y = Y ∧ ‖Y‖ ≤ r₀ ∧
      ‖Y ⟨0, ν⟩‖ = |θ 0 - θ (0 + Pi.single ν 1)| * ‖(H : A)‖ ∧
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (expField Y) p : Aˣ) : A) - 1‖ ≤
          4 * a * ‖(H : A)‖) ∧
      plaquetteHolonomy (Pi.single · 1) (expField Y) ⟨0, μ, ν, hμν⟩ ≠ 1 ∧
      ∀ (c : LatticeLink (ι → ZMod M) ι) (w : LatticeLink (ι → ZMod (L * M)) ι → A),
        ‖fderiv ℂ (stepChartAt (stepNewAverageUnits contourFamily L) M Y) 0 w c‖ ≤
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
            ∑ t ∈ range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
          C₁' * (4 * a * ‖(H : A)‖) *
            (((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖) := by
  obtain ⟨r, -, B, -, r₀, hr₀, C₁', hC₁', HS⟩ :=
    isStepChartAt_stepNewAverageUnits (ι := ι) A L hL
  refine ⟨r₀, hr₀, C₁', hC₁', min (r₀ / 3) (1 / 4), lt_min (by linarith) (by norm_num),
    fun M₀ hM₀ hM₀4 M _ hM μ ν hμν G hG θ hθ a ha haτ Y hY ↦ ?_⟩
  have hτ1 : min (r₀ / 3) (1 / 4) ≤ r₀ / 3 := min_le_left _ _
  have hτ2 : min (r₀ / 3) (1 / 4) ≤ 1 / 4 := min_le_right _ _
  have hG0 : 0 ≤ ‖(G : A)‖ := norm_nonneg _
  obtain ⟨t, ht⟩ : ∃ t : LatticeLink (ι → ZMod (L * M)) ι → ℝ, t = fun l ↦
      θ l.site - θ (l.site + Pi.single l.dir 1) + (if l = ⟨0, μ⟩ then a else 0) := ⟨_, rfl⟩
  have hYt : Y = fun l ↦ ((t l : ℝ) : ℂ) • (G : A) := funext fun l ↦ by rw [hY l, ht]
  have hite : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      0 ≤ (if l = ⟨0, μ⟩ then a else 0) ∧ (if l = ⟨0, μ⟩ then a else 0) ≤ a := fun l ↦ by
    split_ifs
    · exact ⟨ha.le, le_rfl⟩
    · exact ⟨le_rfl, ha.le⟩
  -- Hermitian
  have hYst : fieldStar Y = Y := by
    funext l
    rw [fieldStar_apply, hY l, star_smul, selfAdjoint.star_val_eq, Complex.star_def,
      Complex.conj_ofReal]
  -- the links
  have hYl : ∀ l, ‖Y l‖ = |t l| * ‖(G : A)‖ := fun l ↦ by
    rw [hYt]
    dsimp only
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hYr : ‖Y‖ ≤ r₀ := by
    refine (pi_norm_le_iff_of_nonneg hr₀.le).2 fun l ↦ ?_
    rw [hYl]
    have h1 : |t l| ≤ |θ l.site| + |θ (l.site + Pi.single l.dir 1)| + a := by
      rw [ht]
      dsimp only
      have e1 := le_abs_self (θ l.site)
      have e2 := neg_abs_le (θ l.site)
      have e3 := le_abs_self (θ (l.site + Pi.single l.dir 1))
      have e4 := neg_abs_le (θ (l.site + Pi.single l.dir 1))
      obtain ⟨i1, i2⟩ := hite l
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h2 := mul_le_mul_of_nonneg_right h1 hG0
    have h3 := hθ l.site
    have h4 := hθ (l.site + Pi.single l.dir 1)
    linarith
  -- the plaquettes
  have hS : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      t ⟨p.site, p.dir1⟩ + t ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
        t ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - t ⟨p.site, p.dir2⟩ =
      (if (⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (L * M)) ι) = ⟨0, μ⟩ then a else 0) +
        (if (⟨p.site + Pi.single p.dir1 1, p.dir2⟩ : LatticeLink (ι → ZMod (L * M)) ι) =
          ⟨0, μ⟩ then a else 0) -
        (if (⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : LatticeLink (ι → ZMod (L * M)) ι) =
          ⟨0, μ⟩ then a else 0) -
        (if (⟨p.site, p.dir2⟩ : LatticeLink (ι → ZMod (L * M)) ι) = ⟨0, μ⟩ then a else 0) :=
    fun p ↦ by
      rw [ht]
      dsimp only
      rw [add_right_comm p.site (Pi.single p.dir2 1) (Pi.single p.dir1 1)]
      ring
  have hplaq : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (expField Y) p : Aˣ) : A) - 1‖ ≤
        4 * a * ‖(G : A)‖ := fun p ↦ by
    rw [hYt, coe_plaquetteHolonomy_expField_ofReal_smul, hS p]
    obtain ⟨i1, j1⟩ := hite ⟨p.site, p.dir1⟩
    obtain ⟨i2, j2⟩ := hite ⟨p.site + Pi.single p.dir1 1, p.dir2⟩
    obtain ⟨i3, j3⟩ := hite ⟨p.site + Pi.single p.dir2 1, p.dir1⟩
    obtain ⟨i4, j4⟩ := hite ⟨p.site, p.dir2⟩
    set s := (if (⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (L * M)) ι) = ⟨0, μ⟩ then a else 0) +
        (if (⟨p.site + Pi.single p.dir1 1, p.dir2⟩ : LatticeLink (ι → ZMod (L * M)) ι) =
          ⟨0, μ⟩ then a else 0) -
        (if (⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : LatticeLink (ι → ZMod (L * M)) ι) =
          ⟨0, μ⟩ then a else 0) -
        (if (⟨p.site, p.dir2⟩ : LatticeLink (ι → ZMod (L * M)) ι) = ⟨0, μ⟩ then a else 0)
      with hs
    have hsa : |s| ≤ 2 * a := abs_le.2 ⟨by linarith, by linarith⟩
    have hn : ‖(I * (s : ℂ)) • (G : A)‖ = |s| * ‖(G : A)‖ := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hn2 : |s| * ‖(G : A)‖ ≤ 2 * a * ‖(G : A)‖ := mul_le_mul_of_nonneg_right hsa hG0
    have hn1 : ‖(I * (s : ℂ)) • (G : A)‖ ≤ 1 := by
      rw [hn]
      nlinarith
    calc ‖exp ((I * (s : ℂ)) • (G : A)) - 1‖ ≤ 2 * ‖(I * (s : ℂ)) • (G : A)‖ :=
          NormedSpace.norm_exp_sub_one_le_two_mul hn1
      _ ≤ 4 * a * ‖(G : A)‖ := by rw [hn]; linarith
  -- the plaquette `⟨0, μ, ν⟩` is not `1`
  have hLM : 2 ≤ L * M := le_trans hL (Nat.le_mul_of_pos_right L (by omega))
  have hne2 : (⟨0 + Pi.single μ 1, ν⟩ : LatticeLink (ι → ZMod (L * M)) ι) ≠ ⟨0, μ⟩ :=
    fun h ↦ hμν.ne' (congrArg LatticeLink.dir h)
  have hne3 : (⟨0 + Pi.single ν 1, μ⟩ : LatticeLink (ι → ZMod (L * M)) ι) ≠ ⟨0, μ⟩ := fun h ↦ by
    have h' := congrFun (congrArg LatticeLink.site h) ν
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Pi.single_eq_same] at h'
    have h1 := ZMod.one_eq_zero_iff.1 h'
    rw [h1] at hLM
    norm_num at hLM
  have hne4 : (⟨0, ν⟩ : LatticeLink (ι → ZMod (L * M)) ι) ≠ ⟨0, μ⟩ :=
    fun h ↦ hμν.ne' (congrArg LatticeLink.dir h)
  have hS0 := hS ⟨0, μ, ν, hμν⟩
  simp only [ite_eq_right hne2, ite_eq_right hne3, ite_eq_right hne4, add_zero, sub_zero] at hS0
  have hflat : plaquetteHolonomy (Pi.single · 1) (expField Y) ⟨0, μ, ν, hμν⟩ ≠ 1 := by
    intro h1
    have h2 := congrArg Units.val h1
    rw [hYt, coe_plaquetteHolonomy_expField_ofReal_smul, Units.val_one] at h2
    change exp ((I * ((t ⟨0, μ⟩ + t ⟨0 + Pi.single μ 1, ν⟩ - t ⟨0 + Pi.single ν 1, μ⟩ -
      t ⟨0, ν⟩ : ℝ) : ℂ)) • (G : A)) = 1 at h2
    rw [hS0] at h2
    have h2' : exp (I • ((a • G : selfAdjoint A) : A)) = 1 := by
      rw [selfAdjoint.val_smul, ← Complex.coe_smul, smul_smul]
      exact h2
    have h3 : selfAdjoint.expUnitary (a • G) = 1 :=
      Subtype.ext (by rw [selfAdjoint.expUnitary_coe]; exact h2')
    have hnorm : ‖a • G‖ = a * ‖(G : A)‖ := by
      change ‖((a • G : selfAdjoint A) : A)‖ = a * ‖(G : A)‖
      rw [selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg ha.le]
    have harg := _root_.argSelfAdjoint_expUnitary
      (hnorm.trans_lt (by nlinarith [Real.pi_gt_three]))
    rw [h3, ← selfAdjoint.expUnitary_zero,
      _root_.argSelfAdjoint_expUnitary (A := A) (x := 0) (by simpa using Real.pi_pos)] at harg
    rw [← harg, norm_zero] at hnorm
    have hGpos : 0 < ‖(G : A)‖ := norm_pos_iff.2 fun h ↦ hG (Subtype.ext h)
    nlinarith
  refine ⟨hYst, hYr, ?_, hplaq, hflat, fun c w ↦ ?_⟩
  · rw [hYl, ht]
    dsimp only
    rw [ite_eq_right hne4, add_zero]
  · exact (HS M₀ hM₀ hM₀4).norm_fderiv_le M hM Y hYst hYr c (4 * a * ‖(G : A)‖)
      (mul_nonneg (mul_nonneg (by norm_num) ha.le) hG0) (fun p _ ↦ hplaq p) w

end LatticeGauge
