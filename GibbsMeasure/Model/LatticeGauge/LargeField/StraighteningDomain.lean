/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.Straightening
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexDomain

/-!
# The one-step straightened average is defined near the identity

YM3/YM3_main.tex @5d883a6, lem:one-step-straightening (L18871–18884): "For `W = e^{ib}`,
`‖b‖_∞, ‖a‖_∞ < r_st`, the maps in eq:straightening-maps and `i⁻¹ log 𝗏(W, a)` are defined".
This file proves the definedness part at an explicit radius, uniformly in the torus and the
coarse link:

* `straighteningStepDefined_of_norm_le`: if the links of `W` and their inverses are within `δ`
  of `1`, `‖a‖_∞ ≤ ρ` and `(e^ρ (1 + δ))^{2(dL + L)} ≤ 1 + 10⁻⁴` (`d` the number of
  directions), then `straighteningStepDefined L N W a c` for every coarse link `c`: both fields
  lie in `𝒪'_c`, the arguments of the angle logarithms are within `10⁻³` of `1`, and the argument
  of the logarithm of `𝒬¹` is within distance `1` of `1`;
* `exists_pos_straighteningStepDefined`: hence a radius `r > 0` depending only on `d` and `L`
  such that `‖W - 1‖, ‖W⁻¹ - 1‖, ‖a‖ ≤ r` on every link gives the domain.

* `straighteningAngle_zero_of_isUnit`, `straighteningVertex_zero_of_isUnit`,
  `straighteningStep_zero`: `ζ(W, 0) = 0`, `𝗏(W, 0) = 1` where the contour means are units, and
  `𝒬¹(W, 0) = 0` for every field of units (every contour mean is a unit,
  `isUnit_complexContourMean_of_units`);
* `norm_straighteningStep_le`: `‖𝒬¹(W, a)(c)‖ ≤ ‖toTraceless‖ / 200 / ρ₀ · ‖a‖_∞` on the ball
  `‖a‖_∞ < ρ₀` of the domain (Schwarz's lemma; the source's `κ_st`-bound);
* `norm_straighteningStep_sub_fderiv_le`: the quadratic remainder `C¹ = 𝒬¹ - 𝐐(W) a` is at most
  `‖toTraceless‖ / 100 / ρ₀² · ‖a‖²_∞` (the source's `H_st`-bound);
* `analyticAt_straighteningStep`: along holomorphic families of fields and forms, the one-step
  straightened average is holomorphic at every point of its domain (the lemma's "jointly
  holomorphic").

The `κ_st`-bounds of `ζ` and `i⁻¹ log 𝗏`, the `𝔤ᶜ`-values and real slice, the covariance
eq:straightening-covariance, the kernel bound `‖𝐐(e^{ib}) - 𝐒‖ ≤ K_st ‖b‖_∞` and the derivative
bound `|∂C¹| ≤ H_st ‖a‖_∞` of the lemma are not proved here.
-/

@[expose] public section

open NormedSpace Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (L : ℕ)

/-- **The one-step straightened average is defined near the identity, with its logarithm's
argument within `(999/998)⁴ (1 + 10⁻⁴) - 1 < 1/200` of `1`** (YM3 lem:one-step-straightening,
definedness): links of `W` and their inverses within `δ` of `1`, `‖a‖_∞ ≤ ρ` and
`(e^ρ (1 + δ))^{2(dL + L)} ≤ 1 + 10⁻⁴`. -/
theorem straighteningStepDefined_and_norm_sub_one_le {N : ℕ}
    {W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {a : Form ι n (ι → ZMod (L * N))}
    {δ ρ : ℝ} (hW : ∀ l, ‖(W l : Matrix n n ℂ) - 1‖ ≤ δ ∧ ‖(↑(W l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (ha : ∀ l, ‖(a l : Matrix n n ℂ)‖ ≤ ρ)
    (hq : (Real.exp ρ * (1 + δ)) ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000)
    (c : LatticeLink (ι → ZMod N) ι) : straighteningStepDefined L N W a c ∧
      ‖(((straighteningVertex L N W a c.site)⁻¹ *
        complexBlockAverage L N (expField (fun l ↦ (a l : Matrix n n ℂ)) * W) c *
          straighteningVertex L N W a (c.site + Pi.single c.dir 1) *
            (complexBlockAverage L N W c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
        (999 / 998) ^ 4 * (1 + 1 / 10000) - 1 := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hW ⟨0, c.dir⟩).1
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (ha ⟨0, c.dir⟩)
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = Real.exp ρ * (1 + δ) - 1 := ⟨_, rfl⟩
  have hP : 1 ≤ 1 + δ := by linarith
  have hδδ' : 1 + δ ≤ 1 + δ' := by
    rw [hδ']
    nlinarith [Real.one_le_exp hρ0]
  have hP' : 1 ≤ 1 + δ' := hP.trans hδδ'
  have hδ0' : 0 ≤ δ' := by linarith
  have hq' : (1 + δ') ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000 := by
    rw [hδ', add_sub_cancel]
    exact hq
  have hW' : ∀ l, ‖((expField (fun l ↦ (a l : Matrix n n ℂ)) * W) l : Matrix n n ℂ) - 1‖ ≤ δ' ∧
      ‖(↑((expField (fun l ↦ (a l : Matrix n n ℂ)) * W) l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ' := by
    rw [hδ']
    exact norm_coe_expField_mul_sub_one_le hW ha
  have hpow {j : ℕ} (hj : j ≤ 2 * (Fintype.card ι * L + L)) : (1 + δ) ^ j ≤ 1 + 1 / 10000 ∧
      (1 + δ') ^ j ≤ 1 + 1 / 10000 := by
    have h1 := pow_le_pow_right₀ hP' hj
    have h2 := pow_le_pow_left₀ (by linarith) hδδ' j
    exact ⟨h2.trans (h1.trans hq'), h1.trans hq'⟩
  have hlt {j : ℕ} (hj : j ≤ 2 * (Fintype.card ι * L + L)) : (1 + δ) ^ j < 41 / 40 ∧
      (1 + δ') ^ j < 41 / 40 := by
    have := hpow hj
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  -- (1), (2): both fields lie in `𝒪'_c`
  have hdom := mem_complexBlockAverageDomain_of_norm_sub_one_le hW (hlt le_rfl).1 c
  have hdom' := mem_complexBlockAverageDomain_of_norm_sub_one_le hW' (hlt le_rfl).2 c
  -- the relative contour means
  have h2K : 2 * (Fintype.card ι * L) ≤ 2 * (Fintype.card ι * L + L) := by omega
  have hd := (hpow h2K).1
  have hd' := (hpow h2K).2
  have hd1 : 1 ≤ (1 + δ) ^ (2 * (Fintype.card ι * L)) := one_le_pow₀ hP
  have hd1' : 1 ≤ (1 + δ') ^ (2 * (Fintype.card ι * L)) := one_le_pow₀ hP'
  have hrel (y : ι → ZMod N) (m : ι → ℤ) (hm : m ∈ blockOffsets L) :
      ‖complexContourMean (Pi.single · 1)
          (expField (fun l ↦ (a l : Matrix n n ℂ)) * W) (torusBlockCenter L N y) m *
        Ring.inverse (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) m) - 1‖ ≤
          1 / 1000 := by
    refine (norm_complexContourMean_mul_inverse_sub_one_le (Pi.single · 1) hW hW' hδ0 hδ0'
      (fun Γ hΓ ↦ length_le_of_mem_contourFamily_blockOffsets hm hΓ) (by linarith)
      (by linarith) _).trans ?_
    have hKK : (1 + δ') ^ (Fintype.card ι * L) * (1 + δ) ^ (Fintype.card ι * L) ≤
        1 + 1 / 10000 := by
      have h1 := pow_le_pow_left₀ (by linarith) hδδ' (Fintype.card ι * L)
      have h2 : (1 + δ') ^ (Fintype.card ι * L) * (1 + δ') ^ (Fintype.card ι * L) =
          (1 + δ') ^ (2 * (Fintype.card ι * L)) := by
        rw [← pow_add, two_mul]
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 + δ') ^ (Fintype.card ι * L))
      linarith
    have hKK0 : 0 ≤ (1 + δ') ^ (Fintype.card ι * L) * (1 + δ) ^ (Fintype.card ι * L) := by
      positivity
    rw [sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hrel' : ∀ y ∈ ({c.site, c.site + Pi.single c.dir 1} : Set (ι → ZMod N)),
      ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        ‖complexContourMean (Pi.single · 1)
            (expField (fun l ↦ (a l : Matrix n n ℂ)) * W) (torusBlockCenter L N y) m *
          Ring.inverse (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) m) - 1‖ <
            1 := fun y _ m hm ↦ (hrel y m hm).trans_lt (by norm_num)
  -- (4): the vertices and the two averages are near `1`
  have hangle (y : ι → ZMod N) (m : ι → ℤ) (hm : m ∈ blockOffsets L) :
      ‖straighteningAngle L N W a y m‖ ≤ 1 / 999 := by
    have h := hrel y m hm
    unfold straighteningAngle
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_seriesLog_le (𝕂 := ℂ) (h.trans_lt (by norm_num))).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hvert (y : ι → ZMod N) :
      ‖(straighteningVertex L N W a y : Matrix n n ℂ) - 1‖ ≤ Real.exp (1 / 999) - 1 ∧
        ‖(↑(straighteningVertex L N W a y)⁻¹ : Matrix n n ℂ) - 1‖ ≤
          Real.exp (1 / 999) - 1 := by
    have hZ : ‖Complex.I • (((L : ℝ) ^ Fintype.card ι)⁻¹ •
        ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), straighteningAngle L N W a y m)‖ ≤
          1 / 999 := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact norm_inv_pow_smul_sum_blockOffsets_le (by norm_num) (hangle y)
    unfold straighteningVertex
    rw [coe_expUnit, coe_expUnit_inv]
    exact ⟨(norm_exp_sub_one_le _).trans (by linarith [Real.exp_le_exp.2 hZ]),
      (norm_exp_sub_one_le _).trans (by rw [norm_neg]; linarith [Real.exp_le_exp.2 hZ])⟩
  have hloopt (δ₀ : ℝ) (h0 : 0 ≤ δ₀)
      (hb : (1 + δ₀) ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000) :
      (1 + 4 * ((1 + δ₀) ^ (2 * (Fintype.card ι * L)) - 1)) /
        (1 - 4 * ((1 + δ₀) ^ (2 * (Fintype.card ι * L)) - 1)) *
        (1 + δ₀) ^ (2 * (Fintype.card ι * L + L)) - 1 ≤ 1 / 1000 := by
    have h1 : 1 ≤ (1 + δ₀) ^ (2 * (Fintype.card ι * L)) := one_le_pow₀ (by linarith)
    have h2 := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + δ₀) h2K
    have h3 : 0 ≤ (1 + δ₀) ^ (2 * (Fintype.card ι * L + L)) := by positivity
    rw [sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hM := norm_coe_complexBlockAverage_sub_one_le hW (by linarith [(hpow le_rfl).1])
    (hloopt δ hδ0 (hpow le_rfl).1) (by norm_num) c
  have hM' := norm_coe_complexBlockAverage_sub_one_le hW' (by linarith [(hpow le_rfl).2])
    (hloopt δ' hδ0' (hpow le_rfl).2) (by norm_num) c
  have hτ : (1 / 1000 : ℝ) / (1 - 1 / 1000) = 1 / 999 := by norm_num
  rw [hτ] at hM hM'
  suffices hb : ‖(((straighteningVertex L N W a c.site)⁻¹ *
      complexBlockAverage L N (expField (fun l ↦ (a l : Matrix n n ℂ)) * W) c *
        straighteningVertex L N W a (c.site + Pi.single c.dir 1) *
          (complexBlockAverage L N W c)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
      (999 / 998) ^ 4 * (1 + 1 / 10000) - 1 from
    ⟨⟨hdom, hdom', hrel', hb.trans_lt (by norm_num)⟩, hb⟩
  rw [Units.val_mul, Units.val_mul, Units.val_mul]
  have c1 := norm_mul_sub_one_le_mul_one_add (hvert c.site).2 hM'.1
  have c2 := norm_mul_sub_one_le_mul_one_add c1 (hvert (c.site + Pi.single c.dir 1)).1
  have c3 := norm_mul_sub_one_le_mul_one_add c2 hM.2
  refine c3.trans ?_
  set E := Real.exp (1 / 999) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by norm_num)
  have hE2 : E ≤ 999 / 998 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  have hLL : (1 + δ') ^ L * (1 + δ) ^ L ≤ 1 + 1 / 10000 := by
    have h1 := pow_le_pow_left₀ (by linarith) hδδ' L
    have h2 : (1 + δ') ^ L * (1 + δ') ^ L = (1 + δ') ^ (2 * L) := by rw [← pow_add, two_mul]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (1 + δ') ^ L)
    have h4 := (hpow (show 2 * L ≤ 2 * (Fintype.card ι * L + L) by omega)).2
    linarith
  have hLL0 : 0 ≤ (1 + δ') ^ L * (1 + δ) ^ L := by positivity
  have hE4 : E * E * E * E ≤ (999 / 998) ^ 4 := by
    have := pow_le_pow_left₀ (by linarith) hE2 4
    rw [pow_succ, pow_succ, pow_succ, pow_one] at this
    exact this
  have hfin : E * E * E * E * ((1 + δ') ^ L * (1 + δ) ^ L) ≤
      (999 / 998) ^ 4 * (1 + 1 / 10000) :=
    mul_le_mul hE4 hLL hLL0 (by positivity)
  calc (1 + ((1 + ((1 + (E - 1)) * (1 + (E * (1 + δ') ^ L - 1)) - 1)) * (1 + (E - 1)) - 1)) *
        (1 + (E * (1 + δ) ^ L - 1)) - 1
      = E * E * E * E * ((1 + δ') ^ L * (1 + δ) ^ L) - 1 := by ring
    _ ≤ (999 / 998) ^ 4 * (1 + 1 / 10000) - 1 := by linarith

/-- **The one-step straightened average is defined near the identity** (YM3
lem:one-step-straightening, definedness): links of `W` and their inverses within `δ` of `1`,
`‖a‖_∞ ≤ ρ` and `(e^ρ (1 + δ))^{2(dL + L)} ≤ 1 + 10⁻⁴`. -/
theorem straighteningStepDefined_of_norm_le {N : ℕ}
    {W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {a : Form ι n (ι → ZMod (L * N))}
    {δ ρ : ℝ} (hW : ∀ l, ‖(W l : Matrix n n ℂ) - 1‖ ≤ δ ∧ ‖(↑(W l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (ha : ∀ l, ‖(a l : Matrix n n ℂ)‖ ≤ ρ)
    (hq : (Real.exp ρ * (1 + δ)) ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000)
    (c : LatticeLink (ι → ZMod N) ι) : straighteningStepDefined L N W a c :=
  (straighteningStepDefined_and_norm_sub_one_le L hW ha hq c).1

/-- **A radius for the one-step straightened average** (YM3 lem:one-step-straightening,
definedness): there is `r > 0`, depending only on the number of directions and on `L`, such
that for every torus, every field `W` whose links and their inverses are within `r` of `1` and
every form `a` with `‖a‖_∞ ≤ r`, the one-step straightened average is defined at every coarse
link. -/
theorem exists_pos_straighteningStepDefined :
    ∃ r > 0, ∀ (N : ℕ) (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
      (a : Form ι n (ι → ZMod (L * N))),
      (∀ l, ‖(W l : Matrix n n ℂ) - 1‖ ≤ r ∧ ‖(↑(W l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ r) →
      (∀ l, ‖(a l : Matrix n n ℂ)‖ ≤ r) → ∀ c, straighteningStepDefined L N W a c := by
  refine ⟨1 / (40000 * (((2 * (Fintype.card ι * L + L) : ℕ) : ℝ) + 1)), by positivity,
    fun N W a hW ha c ↦ straighteningStepDefined_of_norm_le L hW ha ?_ c⟩
  generalize hM : 2 * (Fintype.card ι * L + L) = M
  generalize hr : (1 : ℝ) / (40000 * ((M : ℝ) + 1)) = r
  have hr0 : 0 ≤ r := by rw [← hr]; positivity
  have h1 : Real.exp r * (1 + r) ≤ Real.exp (2 * r) := by
    rw [two_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp r]) (Real.exp_pos r).le
  have h2 : (Real.exp r * (1 + r)) ^ M ≤ Real.exp (M * (2 * r)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) h1 M
  have h3 : (M : ℝ) * (2 * r) ≤ 1 / 20000 := by
    rw [← hr]
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    rw [show (M : ℝ) * (2 * (1 / (40000 * ((M : ℝ) + 1)))) = M / (20000 * ((M : ℝ) + 1)) by
      field_simp
      ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact h2.trans ((Real.exp_le_exp.2 h3).trans
    ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)))

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {N : ℕ} [NeZero L] [NeZero N]

/-- **The one-step straightened average is holomorphic on its domain** (YM3
lem:one-step-straightening, "jointly holomorphic"): along holomorphic families of unit fields
`W` and forms `a`, at every point where `straighteningStepDefined` holds. -/
theorem analyticAt_straighteningStep
    (W : E → LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (a : E → Form ι n (ι → ZMod (L * N))) {p : E}
    (hW : ∀ l, AnalyticAt ℂ (fun q ↦ (W q l : Matrix n n ℂ)) p)
    (ha : ∀ l, AnalyticAt ℂ (fun q ↦ (a q l : Matrix n n ℂ)) p)
    {c : LatticeLink (ι → ZMod N) ι} (hdef : straighteningStepDefined L N (W p) (a p) c) :
    AnalyticAt ℂ (fun q ↦ straighteningStep L N (W q) (a q) c) p := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  obtain ⟨hd, hd', harg, hlast⟩ := hdef
  let W' : E → LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ :=
    fun q ↦ expField (fun l ↦ (a q l : Matrix n n ℂ)) * W q
  have hW' (l : LatticeLink (ι → ZMod (L * N)) ι) :
      AnalyticAt ℂ (fun q ↦ (W' q l : Matrix n n ℂ)) p := by
    have h1 : AnalyticAt ℂ (fun q ↦ exp (Complex.I • (a q l : Matrix n n ℂ))) p :=
      (exp_analytic (𝕂 := ℂ) _).comp ((ha l).fun_const_smul (c := Complex.I))
    refine (h1.mul (hW l)).congr (Filter.Eventually.of_forall fun q ↦ ?_)
    simp only [W', Pi.mul_apply, Units.val_mul, coe_expField]
  -- the contour means at both coarse end points, from the strict diameters of the domain
  have hend (y : ι → ZMod N) (hy : y = c.site ∨ y = c.site + Pi.single c.dir 1)
      (m : ι → ℤ) (hm : m ∈ blockOffsets L) :
      AnalyticAt ℂ (fun q ↦ complexContourMean (Pi.single · 1) (W q)
          (torusBlockCenter L N y) m) p ∧
        AnalyticAt ℂ (fun q ↦ complexContourMean (Pi.single · 1) (W' q)
          (torusBlockCenter L N y) m) p := by
    rcases hy with rfl | rfl
    · exact ⟨analyticAt_complexContourMean _ W hW _ m (hd m hm).1,
        analyticAt_complexContourMean _ W' hW' _ m (hd' m hm).1⟩
    · rw [torusBlockCenter_add_single]
      exact ⟨analyticAt_complexContourMean _ W hW _ m (hd m hm).2.1,
        analyticAt_complexContourMean _ W' hW' _ m (hd' m hm).2.1⟩
  have hinvAt {f : E → Matrix n n ℂ} (hf : AnalyticAt ℂ f p) (hu : IsUnit (f p)) :
      AnalyticAt ℂ (fun q ↦ Ring.inverse (f q)) p := by
    obtain ⟨u, hu⟩ := hu
    exact (analyticAt_inverse (𝕜 := ℂ) u).comp_of_eq hf hu.symm
  have hangle (y : ι → ZMod N) (hy : y = c.site ∨ y = c.site + Pi.single c.dir 1)
      (m : ι → ℤ) (hm : m ∈ blockOffsets L) :
      AnalyticAt ℂ (fun q ↦ straighteningAngle L N (W q) (a q) y m) p := by
    obtain ⟨h1, h2⟩ := hend y hy m hm
    have hunit :
        IsUnit (complexContourMean (Pi.single · 1) (W p) (torusBlockCenter L N y) m) := by
      rcases hy with rfl | rfl
      · exact isUnit_complexContourMean_of_units _ _ _ m
      · rw [torusBlockCenter_add_single]
        exact isUnit_complexContourMean_of_units _ _ _ m
    have hprod := h2.fun_mul (hinvAt h1 hunit)
    have hlog := (analyticOnNhd_seriesLog ℂ _ (by
      rw [Metric.mem_ball, dist_eq_norm]
      exact harg y (by rcases hy with rfl | rfl <;> simp) m hm)).comp hprod
    exact (hlog.fun_const_smul (c := -Complex.I)).congr
      (Filter.Eventually.of_forall fun q ↦ rfl)
  have hvert (y : ι → ZMod N) (hy : y = c.site ∨ y = c.site + Pi.single c.dir 1) :
      AnalyticAt ℂ (fun q ↦ (straighteningVertex L N (W q) (a q) y : Matrix n n ℂ)) p ∧
        AnalyticAt ℂ (fun q ↦ (↑(straighteningVertex L N (W q) (a q) y)⁻¹ : Matrix n n ℂ))
          p := by
    have hsum : AnalyticAt ℂ (fun q ↦ Complex.I • (((L : ℝ) ^ Fintype.card ι)⁻¹ •
        ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), straighteningAngle L N (W q) (a q) y m)) p :=
      ((Finset.analyticAt_fun_sum _ fun m hm ↦ hangle y hy m hm).fun_const_smul
        (c := ((L : ℝ) ^ Fintype.card ι)⁻¹)).fun_const_smul (c := Complex.I)
    refine ⟨((exp_analytic (𝕂 := ℂ) _).comp hsum).congr ?_,
      ((exp_analytic (𝕂 := ℂ) _).comp hsum.neg).congr ?_⟩
    · exact Filter.Eventually.of_forall fun q ↦ by simp only [straighteningVertex, coe_expUnit,
        Function.comp_apply]
    · exact Filter.Eventually.of_forall fun q ↦ by simp only [straighteningVertex,
        coe_expUnit_inv, Function.comp_apply, Pi.neg_apply]
  have hvm := (hvert c.site (Or.inl rfl)).2
  have hvp := (hvert (c.site + Pi.single c.dir 1) (Or.inr rfl)).1
  have hM' := analyticAt_coe_complexBlockAverage W' hW' hd'
  have hM := analyticAt_coe_complexBlockAverage W hW hd
  have hMi := hinvAt hM (complexBlockAverage L N (W p) c).isUnit
  have hprod := ((hvm.fun_mul hM').fun_mul hvp).fun_mul hMi
  have hlog := (analyticOnNhd_seriesLog ℂ _ (by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa only [Units.val_mul, Ring.inverse_unit] using hlast)).comp hprod
  refine ((toTraceless n).analyticAt _ |>.comp (hlog.fun_const_smul (c := -Complex.I))).congr
    (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [straighteningStep, Units.val_mul, Ring.inverse_unit, Function.comp_apply, W']

end Analytic

section Zero

variable {N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [Nonempty n] [NeZero L] [NeZero N] in
/-- The perturbed field at `a = 0` is the field itself. -/
theorem expField_zero_form_mul (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) :
    expField (fun l ↦ ((0 : Form ι n (ι → ZMod (L * N))) l : Matrix n n ℂ)) * W = W := by
  have h : (fun l ↦ ((0 : Form ι n (ι → ZMod (L * N))) l : Matrix n n ℂ)) = 0 := by
    funext l
    simp
  rw [h, expField_zero, one_mul]

omit [Nonempty n] [NeZero L] [NeZero N] in
/-- **`ζ(W, 0) = 0`** (YM3 lem:one-step-straightening, L18891) wherever the contour mean is a
unit. -/
theorem straighteningAngle_zero_of_isUnit (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (y : ι → ZMod N) (m : ι → ℤ)
    (hu : IsUnit (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) m)) :
    straighteningAngle L N W 0 y m = 0 := by
  unfold straighteningAngle
  rw [expField_zero_form_mul, Ring.mul_inverse_cancel _ hu, seriesLog_one, smul_zero]

omit [Nonempty n] [NeZero L] [NeZero N] in
/-- **`𝗏(W, 0) = 1`** (YM3 lem:one-step-straightening, L18891) wherever the contour means of the
block are units. -/
theorem straighteningVertex_zero_of_isUnit
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (y : ι → ZMod N)
    (hu : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      IsUnit (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) m)) :
    straighteningVertex L N W 0 y = 1 := by
  unfold straighteningVertex
  rw [Finset.sum_eq_zero fun m hm ↦ straighteningAngle_zero_of_isUnit L W y m (hu m hm),
    smul_zero, smul_zero, expUnit_zero]

omit [Nonempty n] [NeZero L] [NeZero N] in
/-- **`𝒬¹(W, 0) = 0`** (YM3 lem:one-step-straightening, L18891) at every field of units (the
source states it on the domain `𝒪'_c`; every contour mean is a unit,
`isUnit_complexContourMean_of_units`). -/
theorem straighteningStep_zero
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (c : LatticeLink (ι → ZMod N) ι) :
    straighteningStep L N W 0 c = 0 := by
  have h₁ : straighteningVertex L N W 0 c.site = 1 :=
    straighteningVertex_zero_of_isUnit L W c.site fun m _ ↦
      isUnit_complexContourMean_of_units _ _ _ m
  have h₂ : straighteningVertex L N W 0 (c.site + Pi.single c.dir 1) = 1 :=
    straighteningVertex_zero_of_isUnit L W _ fun m _ ↦
      isUnit_complexContourMean_of_units _ _ _ m
  unfold straighteningStep
  rw [expField_zero_form_mul, h₁, h₂, inv_one, one_mul, mul_one, mul_inv_cancel, Units.val_one,
    seriesLog_one, smul_zero, map_zero]

end Zero

section Bound

variable {N : ℕ} [NeZero L] [NeZero N]

/-- On the ball `‖a‖_∞ < ρ₀` of the domain (`(e^{ρ₀} (1 + δ))^{2(dL + L)} ≤ 1 + 10⁻⁴`), the map
`a ↦ 𝒬¹(W, a)(c)` is holomorphic and bounded by `‖toTraceless‖ / 200`. -/
theorem analyticAt_and_norm_straighteningStep_le_of_mem_ball
    {W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {δ ρ₀ : ℝ}
    (hW : ∀ l, ‖(W l : Matrix n n ℂ) - 1‖ ≤ δ ∧ ‖(↑(W l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (hq : (Real.exp ρ₀ * (1 + δ)) ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000)
    (c : LatticeLink (ι → ZMod N) ι) {a' : Form ι n (ι → ZMod (L * N))}
    (ha' : a' ∈ Metric.ball 0 ρ₀) :
    AnalyticAt ℂ (fun a ↦ straighteningStep L N W a c) a' ∧
      ‖straighteningStep L N W a' c‖ ≤ ‖toTraceless n‖ / 200 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hW ⟨0, c.dir⟩).1
  rw [mem_ball_zero_iff] at ha'
  have hball := straighteningStepDefined_and_norm_sub_one_le L hW (ρ := ‖a'‖)
    (fun l ↦ norm_le_pi_norm a' l) (le_trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ha'.le) (by linarith)) _) hq) c
  have hlin (l : LatticeLink (ι → ZMod (L * N)) ι) :
      AnalyticAt ℂ (fun q : Form ι n (ι → ZMod (L * N)) ↦ (q l : Matrix n n ℂ)) a' :=
    ((tracelessSubmodule n).subtypeL.comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ tracelessSubmodule n) l)).analyticAt a'
  refine ⟨analyticAt_straighteningStep L (fun _ ↦ W) id (fun _ ↦ analyticAt_const) hlin
    hball.1, ?_⟩
  have hb := hball.2
  have hs : (999 / 998 : ℝ) ^ 4 * (1 + 1 / 10000) - 1 < 1 / 201 := by norm_num
  have hlog := norm_seriesLog_le (𝕂 := ℂ) (hb.trans_lt (by linarith))
  unfold straighteningStep
  refine ((toTraceless n).le_opNorm _).trans ?_
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (mul_le_mul_of_nonneg_left (hlog.trans (?_ : _ ≤ (1 / 200 : ℝ)))
    (norm_nonneg _)).trans_eq (by ring)
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **The one-step straightened average is small in `a`** (YM3 lem:one-step-straightening, the
bound `‖𝒬¹(W, a)‖_∞ ≤ κ_st ‖a‖_∞`, here with `κ = ‖toTraceless‖ / (200 ρ₀)`): if the links of `W`
and their inverses are within `δ` of `1` and `(e^{ρ₀} (1 + δ))^{2(dL + L)} ≤ 1 + 10⁻⁴`, then for
every form with `‖a‖_∞ < ρ₀`, `‖𝒬¹(W, a)(c)‖ ≤ ‖toTraceless‖ / 200 / ρ₀ · ‖a‖_∞`, by Schwarz's
bound on the ball `‖a‖_∞ < ρ₀`, where the map is holomorphic, vanishes at `0` and is bounded
by `‖toTraceless‖ / 200`. -/
theorem norm_straighteningStep_le
    {W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {δ ρ₀ : ℝ}
    (hW : ∀ l, ‖(W l : Matrix n n ℂ) - 1‖ ≤ δ ∧ ‖(↑(W l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (hq : (Real.exp ρ₀ * (1 + δ)) ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000)
    (c : LatticeLink (ι → ZMod N) ι) {a : Form ι n (ι → ZMod (L * N))} (ha : ‖a‖ < ρ₀) :
    ‖straighteningStep L N W a c‖ ≤ ‖toTraceless n‖ / 200 / ρ₀ * ‖a‖ := by
  have hfacts := fun a' (ha' : a' ∈ Metric.ball (0 : Form ι n (ι → ZMod (L * N))) ρ₀) ↦
    analyticAt_and_norm_straighteningStep_le_of_mem_ball L hW hq c ha'
  have h0 : straighteningStep L N W 0 c = 0 := straighteningStep_zero L W c
  have hd : DifferentiableOn ℂ (fun a' ↦ straighteningStep L N W a' c) (Metric.ball 0 ρ₀) :=
    fun a' ha' ↦ (hfacts a' ha').1.differentiableAt.differentiableWithinAt
  have hmaps : Set.MapsTo (fun a' ↦ straighteningStep L N W a' c) (Metric.ball 0 ρ₀)
      (Metric.closedBall (straighteningStep L N W 0 c) (‖toTraceless n‖ / 200)) := by
    intro a' ha'
    rw [Metric.mem_closedBall, h0, dist_zero_right]
    exact (hfacts a' ha').2
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps (mem_ball_zero_iff.2 ha)
  rwa [h0, dist_zero_right, dist_zero_right] at h

/-- **The quadratic remainder of the one-step straightened average** (YM3
lem:one-step-straightening, `|C¹(e^{ib}, a)(c)| ≤ H_st ‖a‖²_∞` with `C¹ = 𝒬¹ - 𝐐(W) a`,
`𝐐(W) = d_a 𝒬¹(W, 0)`, here with `H = ‖toTraceless‖ / (100 ρ₀²)`): under the hypotheses of
`norm_straighteningStep_le`, for `‖a‖_∞ < ρ₀`. Schwarz's bound of order two for the remainder,
which is holomorphic on the ball, vanishes to second order at `0` and is bounded by
`‖toTraceless‖ / 100`. -/
theorem norm_straighteningStep_sub_fderiv_le
    {W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {δ ρ₀ : ℝ}
    (hW : ∀ l, ‖(W l : Matrix n n ℂ) - 1‖ ≤ δ ∧ ‖(↑(W l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (hq : (Real.exp ρ₀ * (1 + δ)) ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000)
    (c : LatticeLink (ι → ZMod N) ι) {a : Form ι n (ι → ZMod (L * N))} (ha : ‖a‖ < ρ₀) :
    ‖straighteningStep L N W a c -
        fderiv ℂ (fun a' ↦ straighteningStep L N W a' c) 0 a‖ ≤
      ‖toTraceless n‖ / 100 / ρ₀ ^ 2 * ‖a‖ ^ 2 := by
  have hρ₀ : 0 < ρ₀ := (norm_nonneg a).trans_lt ha
  set g : Form ι n (ι → ZMod (L * N)) → tracelessSubmodule n :=
    fun a' ↦ straighteningStep L N W a' c with hg
  set D := fderiv ℂ g 0 with hD
  have hfacts := fun a' (ha' : a' ∈ Metric.ball (0 : Form ι n (ι → ZMod (L * N))) ρ₀) ↦
    analyticAt_and_norm_straighteningStep_le_of_mem_ball L hW hq c ha'
  have hM0 : 0 ≤ ‖toTraceless n‖ / 200 := by positivity
  have hgD : HasFDerivAt g D 0 :=
    (hfacts 0 (Metric.mem_ball_self hρ₀)).1.differentiableAt.hasFDerivAt
  have hz : straighteningStep L N W 0 c = 0 := by
    have := norm_straighteningStep_le L hW hq c (a := 0) (by simpa using hρ₀)
    rw [norm_zero, mul_zero] at this
    exact norm_le_zero_iff.1 this
  have hDle : ‖D‖ ≤ ‖toTraceless n‖ / 200 / ρ₀ := by
    refine hgD.le_of_lip' (by positivity) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Form ι n (ι → ZMod (L * N))) hρ₀] with x hx
    have hx' := norm_straighteningStep_le L hW hq c (mem_ball_zero_iff.1 hx)
    change ‖straighteningStep L N W x c - straighteningStep L N W 0 c‖ ≤ _ * ‖x - 0‖
    rw [hz, sub_zero, sub_zero]
    exact hx'
  set h : Form ι n (ι → ZMod (L * N)) → tracelessSubmodule n := fun a' ↦ g a' - D a' with hh
  have hh0 : h 0 = 0 := by
    change straighteningStep L N W 0 c - D 0 = 0
    rw [hz, map_zero, sub_zero]
  have hd : DifferentiableOn ℂ h (Metric.ball 0 ρ₀) := fun a' ha' ↦
    ((hfacts a' ha').1.differentiableAt.sub D.differentiableAt).differentiableWithinAt
  have hmaps : Set.MapsTo h (Metric.ball 0 ρ₀)
      (Metric.closedBall (h 0) (‖toTraceless n‖ / 100)) := by
    intro a' ha'
    rw [Metric.mem_closedBall, hh0, dist_zero_right]
    have h1 := (hfacts a' ha').2
    have h2 : ‖D a'‖ ≤ ‖toTraceless n‖ / 200 := by
      refine (D.le_opNorm a').trans ?_
      have := mul_le_mul hDle (mem_ball_zero_iff.1 ha').le (norm_nonneg _)
        (by positivity)
      rwa [div_mul_cancel₀ _ hρ₀.ne'] at this
    calc ‖h a'‖ ≤ ‖g a'‖ + ‖D a'‖ := norm_sub_le _ _
      _ ≤ ‖toTraceless n‖ / 100 := by linarith
  have hhD : HasFDerivAt h (0 : Form ι n (ι → ZMod (L * N)) →L[ℂ] tracelessSubmodule n) 0 := by
    have := hgD.sub D.hasFDerivAt
    rwa [sub_self] at this
  have ho : (h · - h 0) =o[nhds 0] fun w ↦ ‖w - 0‖ ^ 1 := by
    have := hhD.isLittleO
    simp only [hh0, sub_zero, _root_.zero_apply] at this
    simpa only [pow_one, sub_zero, hh0] using this.norm_right
  have hres := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hmaps ho
    (mem_ball_zero_iff.2 ha)
  rw [hh0, dist_zero_right, dist_zero_right, div_pow] at hres
  refine hres.trans (le_of_eq ?_)
  ring

end Bound


section Angle

variable {N : ℕ}

omit [Nonempty n] in
/-- **The contour families of a block offset are small at every site**: links of `U` and their
inverses within `δ ≥ 0` of `1` and `(1 + δ)^{2(dL + L)} ≤ 1 + 10⁻⁴` give diameter `< 1/40`. -/
theorem norm_contourFamily_mul_inv_sub_one_lt
    {U : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {δ : ℝ}
    (hU : ∀ l, ‖(U l : Matrix n n ℂ) - 1‖ ≤ δ ∧ ‖(↑(U l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) (hq : (1 + δ) ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000)
    (x : ι → ZMod (L * N)) {m : ι → ℤ} (hm : m ∈ blockOffsets L) {Γ Γ' : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily m) (hΓ' : Γ' ∈ contourFamily m) :
    ‖((pathHolonomy (Pi.single · 1) U x Γ * (pathHolonomy (Pi.single · 1) U x Γ')⁻¹ :
      (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40 := by
  refine (norm_coe_pathHolonomy_units_mul_inv_sub_one_le _ U hU x Γ Γ').trans_lt ?_
  have h1 := length_le_of_mem_contourFamily_blockOffsets hm hΓ
  have h2 := length_le_of_mem_contourFamily_blockOffsets hm hΓ'
  have h3 := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + δ)
    (show Γ.length + Γ'.length ≤ 2 * (Fintype.card ι * L + L) by omega)
  linarith

omit [LinearOrder ι] [Nonempty n] in
/-- **The loop bound at the one-step radius**: if `δ₀ ≥ 0` and `(1 + δ₀)^{2(dL + L)} ≤ 1 + 10⁻⁴`,
the bound `(1 + 4d₀)/(1 - 4d₀) · (1 + δ₀)^{2(dL + L)} - 1` of the loops `W_x`
(`norm_complexBlockLoop_sub_one_le`, `d₀ = (1 + δ₀)^{2dL} - 1`) is at most `10⁻³`. -/
theorem loopBound_le_of_pow_le {δ₀ : ℝ} (h0 : 0 ≤ δ₀)
    (hb : (1 + δ₀) ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000) :
    (1 + 4 * ((1 + δ₀) ^ (2 * (Fintype.card ι * L)) - 1)) /
      (1 - 4 * ((1 + δ₀) ^ (2 * (Fintype.card ι * L)) - 1)) *
      (1 + δ₀) ^ (2 * (Fintype.card ι * L + L)) - 1 ≤ 1 / 1000 := by
  have h1 : 1 ≤ (1 + δ₀) ^ (2 * (Fintype.card ι * L)) := one_le_pow₀ (by linarith)
  have h2 := pow_le_pow_right₀ (by linarith : 1 ≤ 1 + δ₀)
    (show 2 * (Fintype.card ι * L) ≤ 2 * (Fintype.card ι * L + L) by omega)
  have h3 : 0 ≤ (1 + δ₀) ^ (2 * (Fintype.card ι * L + L)) := by positivity
  rw [sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- **The straightening angle at an explicit radius** (YM3 lem:one-step-straightening, at every
coarse site): links of `W` and their inverses within `δ ≥ 0` of `1`, `‖a‖_∞ ≤ ρ` (`ρ ≥ 0`) and
`(e^ρ (1 + δ))^{2(dL + L)} ≤ 1 + 10⁻⁴` give, at the centre of every coarse site `y` and every block
offset `m`: the contour families of `W` and of `W̃ = e^{ia} W` have diameter `< 1/40`, the
argument of the logarithm of `ζ(W, a)(y, x)` is within `10⁻³` of `1`, and
`‖ζ(W, a)(y, x)‖ ≤ 1/999`. -/
theorem straighteningAngle_domain
    {W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {a : Form ι n (ι → ZMod (L * N))}
    {δ ρ : ℝ} (hW : ∀ l, ‖(W l : Matrix n n ℂ) - 1‖ ≤ δ ∧ ‖(↑(W l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (ha : ∀ l, ‖(a l : Matrix n n ℂ)‖ ≤ ρ) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hq : (Real.exp ρ * (1 + δ)) ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000)
    (y : ι → ZMod N) {m : ι → ℤ} (hm : m ∈ blockOffsets L) :
    (∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) W (torusBlockCenter L N y) Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40) ∧
    (∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
          (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
          (torusBlockCenter L N y) Γ')⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40) ∧
    ‖complexContourMean (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
        (torusBlockCenter L N y) m *
      Ring.inverse (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) m) - 1‖ ≤
        1 / 1000 ∧
    ‖straighteningAngle L N W a y m‖ ≤ 1 / 999 := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  obtain ⟨δ', hδ'⟩ : ∃ δ', δ' = Real.exp ρ * (1 + δ) - 1 := ⟨_, rfl⟩
  have hP : 1 ≤ 1 + δ := by linarith
  have hδδ' : 1 + δ ≤ 1 + δ' := by
    rw [hδ']
    nlinarith [Real.one_le_exp hρ]
  have hP' : 1 ≤ 1 + δ' := hP.trans hδδ'
  have hδ0' : 0 ≤ δ' := by linarith
  have hq' : (1 + δ') ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000 := by
    rw [hδ', add_sub_cancel]
    exact hq
  have hqδ : (1 + δ) ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000 :=
    (pow_le_pow_left₀ (by linarith) hδδ' _).trans hq'
  have hW' : ∀ l, ‖((expField (fun l ↦ (a l : Matrix n n ℂ)) * W) l : Matrix n n ℂ) - 1‖ ≤ δ' ∧
      ‖(↑((expField (fun l ↦ (a l : Matrix n n ℂ)) * W) l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ' := by
    rw [hδ']
    exact norm_coe_expField_mul_sub_one_le hW ha
  refine ⟨fun Γ hΓ Γ' hΓ' ↦ norm_contourFamily_mul_inv_sub_one_lt L hW hδ hqδ _ hm hΓ hΓ',
    fun Γ hΓ Γ' hΓ' ↦ norm_contourFamily_mul_inv_sub_one_lt L hW' hδ0' hq' _ hm hΓ hΓ', ?_⟩
  have h2K : 2 * (Fintype.card ι * L) ≤ 2 * (Fintype.card ι * L + L) := by omega
  have hd := (pow_le_pow_right₀ hP h2K).trans hqδ
  have hd' := (pow_le_pow_right₀ hP' h2K).trans hq'
  have hd1 : 1 ≤ (1 + δ) ^ (2 * (Fintype.card ι * L)) := one_le_pow₀ hP
  have hd1' : 1 ≤ (1 + δ') ^ (2 * (Fintype.card ι * L)) := one_le_pow₀ hP'
  have hrel : ‖complexContourMean (Pi.single · 1)
      (expField (fun l ↦ (a l : Matrix n n ℂ)) * W) (torusBlockCenter L N y) m *
        Ring.inverse (complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) m) - 1‖ ≤
          1 / 1000 := by
    refine (norm_complexContourMean_mul_inverse_sub_one_le (Pi.single · 1) hW hW' hδ hδ0'
      (fun Γ hΓ ↦ length_le_of_mem_contourFamily_blockOffsets hm hΓ) (by linarith)
      (by linarith) _).trans ?_
    have hKK : (1 + δ') ^ (Fintype.card ι * L) * (1 + δ) ^ (Fintype.card ι * L) ≤
        1 + 1 / 10000 := by
      have h1 := pow_le_pow_left₀ (by linarith) hδδ' (Fintype.card ι * L)
      have h2 : (1 + δ') ^ (Fintype.card ι * L) * (1 + δ') ^ (Fintype.card ι * L) =
          (1 + δ') ^ (2 * (Fintype.card ι * L)) := by
        rw [← pow_add, two_mul]
      have h3 := mul_le_mul_of_nonneg_left h1
        (by positivity : 0 ≤ (1 + δ') ^ (Fintype.card ι * L))
      linarith
    have hKK0 : 0 ≤ (1 + δ') ^ (Fintype.card ι * L) * (1 + δ) ^ (Fintype.card ι * L) := by
      positivity
    rw [sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨hrel, ?_⟩
  unfold straighteningAngle
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  refine (norm_seriesLog_le (𝕂 := ℂ) (hrel.trans_lt (by norm_num))).trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- Along holomorphic families of unit fields `W` and forms `a`, the links of the perturbed field
`e^{ia} W` are holomorphic. -/
theorem analyticAt_coe_expField_form_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : E → LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (a : E → Form ι n (ι → ZMod (L * N))) {p : E}
    (hW : ∀ l, AnalyticAt ℂ (fun q ↦ (W q l : Matrix n n ℂ)) p)
    (ha : ∀ l, AnalyticAt ℂ (fun q ↦ (a q l : Matrix n n ℂ)) p)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    AnalyticAt ℂ (fun q ↦ ((expField (fun l ↦ (a q l : Matrix n n ℂ)) * W q) l :
      Matrix n n ℂ)) p := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have h1 : AnalyticAt ℂ (fun q ↦ exp (Complex.I • (a q l : Matrix n n ℂ))) p :=
    (exp_analytic (𝕂 := ℂ) _).comp ((ha l).fun_const_smul (c := Complex.I))
  refine (h1.mul (hW l)).congr (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [Pi.mul_apply, Units.val_mul, coe_expField]

/-- **The straightening angle is holomorphic** (YM3 lem:one-step-straightening, "jointly
holomorphic"): along holomorphic families of unit fields `W` and forms `a`, at every point where
the contour families of `W` and `W̃ = e^{ia} W` at the centre of `y` have diameter `< 1/40` and the
argument of the logarithm is within distance `1` of `1`. -/
theorem analyticAt_straighteningAngle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : E → LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (a : E → Form ι n (ι → ZMod (L * N))) {p : E}
    (hW : ∀ l, AnalyticAt ℂ (fun q ↦ (W q l : Matrix n n ℂ)) p)
    (ha : ∀ l, AnalyticAt ℂ (fun q ↦ (a q l : Matrix n n ℂ)) p) (y : ι → ZMod N) (m : ι → ℤ)
    (hd : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) (W p) (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) (W p) (torusBlockCenter L N y) Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40)
    (hd' : ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) (expField (fun l ↦ (a p l : Matrix n n ℂ)) * W p)
          (torusBlockCenter L N y) Γ *
        (pathHolonomy (Pi.single · 1) (expField (fun l ↦ (a p l : Matrix n n ℂ)) * W p)
          (torusBlockCenter L N y) Γ')⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1 / 40)
    (harg : ‖complexContourMean (Pi.single · 1) (expField (fun l ↦ (a p l : Matrix n n ℂ)) * W p)
        (torusBlockCenter L N y) m *
      Ring.inverse (complexContourMean (Pi.single · 1) (W p) (torusBlockCenter L N y) m) - 1‖ <
        1) :
    AnalyticAt ℂ (fun q ↦ straighteningAngle L N (W q) (a q) y m) p := by
  let W' : E → LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ :=
    fun q ↦ expField (fun l ↦ (a q l : Matrix n n ℂ)) * W q
  have h1 := analyticAt_complexContourMean (Pi.single · 1) W hW (torusBlockCenter L N y) m hd
  have h2 := analyticAt_complexContourMean (Pi.single · 1) W'
    (analyticAt_coe_expField_form_mul L W a hW ha) (torusBlockCenter L N y) m hd'
  obtain ⟨u, hu⟩ :=
    isUnit_complexContourMean_of_units (Pi.single · 1) (W p) (torusBlockCenter L N y) m
  have hinv := (analyticAt_inverse (𝕜 := ℂ) u).comp_of_eq h1 hu.symm
  have hlog := (analyticOnNhd_seriesLog ℂ _ (by
    rw [Metric.mem_ball, dist_eq_norm]
    exact harg)).comp (h2.fun_mul hinv)
  exact (hlog.fun_const_smul (c := -Complex.I)).congr (Filter.Eventually.of_forall fun q ↦ rfl)

omit [Nonempty n] in
/-- **The straightening vertex is holomorphic** wherever the angles of its block are:
`𝗏(W, a)(y)` and its inverse. -/
theorem analyticAt_straighteningVertex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : E → LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (a : E → Form ι n (ι → ZMod (L * N))) {p : E} (y : ι → ZMod N)
    (h : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      AnalyticAt ℂ (fun q ↦ straighteningAngle L N (W q) (a q) y m) p) :
    AnalyticAt ℂ (fun q ↦ (straighteningVertex L N (W q) (a q) y : Matrix n n ℂ)) p ∧
      AnalyticAt ℂ (fun q ↦ (↑(straighteningVertex L N (W q) (a q) y)⁻¹ : Matrix n n ℂ)) p := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hsum : AnalyticAt ℂ (fun q ↦ Complex.I • (((L : ℝ) ^ Fintype.card ι)⁻¹ •
      ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), straighteningAngle L N (W q) (a q) y m)) p :=
    ((Finset.analyticAt_fun_sum _ h).fun_const_smul
      (c := ((L : ℝ) ^ Fintype.card ι)⁻¹)).fun_const_smul (c := Complex.I)
  refine ⟨((exp_analytic (𝕂 := ℂ) _).comp hsum).congr ?_,
    ((exp_analytic (𝕂 := ℂ) _).comp hsum.neg).congr ?_⟩
  · exact Filter.Eventually.of_forall fun q ↦ by simp only [straighteningVertex, coe_expUnit,
      Function.comp_apply]
  · exact Filter.Eventually.of_forall fun q ↦ by simp only [straighteningVertex,
      coe_expUnit_inv, Function.comp_apply, Pi.neg_apply]

/-- **`i⁻¹ log 𝗏(W, a)(y)` is the block average of the angles** (YM3 eq:straightening-maps,
second line, inverted by the series logarithm): if `‖L^{-d} ∑ ζ(W, a)(y, ·)‖ < log 2`, then
`i⁻¹ log 𝗏(W, a)(y) = L^{-d} ∑_{x ∈ B(y)} ζ(W, a)(y, x)`. -/
theorem neg_I_smul_seriesLog_straighteningVertex
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (a : Form ι n (ι → ZMod (L * N)))
    (y : ι → ZMod N)
    (h : ‖((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      straighteningAngle L N W a y m‖ < Real.log 2) :
    (-Complex.I) • seriesLog ℂ (straighteningVertex L N W a y : Matrix n n ℂ) =
      ((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
        straighteningAngle L N W a y m := by
  unfold straighteningVertex
  rw [coe_expUnit, seriesLog_exp (𝕂 := ℂ) (by rwa [norm_smul, Complex.norm_I, one_mul]),
    smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- **The straightening angle is small in `a`** (YM3 lem:one-step-straightening, the bound
`‖ζ(W, a)‖_∞ ≤ κ_st ‖a‖_∞`, here with `κ = 1/(999 ρ₀)`): if the links of `W` and their inverses
are within `δ ≥ 0` of `1` and `(e^{ρ₀} (1 + δ))^{2(dL + L)} ≤ 1 + 10⁻⁴`, then for every coarse site
`y`, block offset `m` and form with `‖a‖_∞ < ρ₀`, `‖ζ(W, a)(y, x)‖ ≤ 1/999/ρ₀ · ‖a‖_∞`, by
Schwarz's bound on the ball `‖a‖_∞ < ρ₀`, where `a ↦ ζ(W, a)(y, x)` is holomorphic, vanishes at
`0` and is bounded by `1/999`. -/
theorem norm_straighteningAngle_le [NeZero L] [NeZero N]
    {W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ} {δ ρ₀ : ℝ}
    (hW : ∀ l, ‖(W l : Matrix n n ℂ) - 1‖ ≤ δ ∧ ‖(↑(W l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ)
    (hq : (Real.exp ρ₀ * (1 + δ)) ^ (2 * (Fintype.card ι * L + L)) ≤ 1 + 1 / 10000)
    (y : ι → ZMod N) {m : ι → ℤ} (hm : m ∈ blockOffsets L) {a : Form ι n (ι → ZMod (L * N))}
    (ha : ‖a‖ < ρ₀) :
    ‖straighteningAngle L N W a y m‖ ≤ 1 / 999 / ρ₀ * ‖a‖ := by
  have hfacts := fun (a' : Form ι n (ι → ZMod (L * N)))
      (ha' : a' ∈ Metric.ball (0 : Form ι n (ι → ZMod (L * N))) ρ₀) ↦
    straighteningAngle_domain L hW (ρ := ‖a'‖) (fun l ↦ norm_le_pi_norm a' l) hδ (norm_nonneg _)
      (le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mem_ball_zero_iff.1 ha').le) (by linarith)) _) hq) y hm
  have hlin (a' : Form ι n (ι → ZMod (L * N))) (l : LatticeLink (ι → ZMod (L * N)) ι) :
      AnalyticAt ℂ (fun q : Form ι n (ι → ZMod (L * N)) ↦ (q l : Matrix n n ℂ)) a' :=
    ((tracelessSubmodule n).subtypeL.comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ tracelessSubmodule n) l)).analyticAt a'
  have hd : DifferentiableOn ℂ (fun a' ↦ straighteningAngle L N W a' y m)
      (Metric.ball 0 ρ₀) := by
    intro a' ha'
    obtain ⟨h1, h2, h3, -⟩ := hfacts a' ha'
    exact (analyticAt_straighteningAngle L (fun _ ↦ W) id (fun _ ↦ analyticAt_const) (hlin a')
      y m h1 h2 (h3.trans_lt (by norm_num))).differentiableAt.differentiableWithinAt
  have h0 : straighteningAngle L N W 0 y m = 0 :=
    straighteningAngle_zero_of_isUnit L W y m (isUnit_complexContourMean_of_units _ _ _ m)
  have hmaps : Set.MapsTo (fun a' ↦ straighteningAngle L N W a' y m) (Metric.ball 0 ρ₀)
      (Metric.closedBall (straighteningAngle L N W 0 y m) (1 / 999)) := by
    intro a' ha'
    rw [Metric.mem_closedBall, h0, dist_zero_right]
    exact (hfacts a' ha').2.2.2
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmaps (mem_ball_zero_iff.2 ha)
  rwa [h0, dist_zero_right, dist_zero_right] at h

end Angle

end LatticeGauge.LargeField
