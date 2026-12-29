/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeTransform
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionProduct
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpSubOne

/-!
# The gauge transformation of CMP 98 (106) near `1`: the first line of CMP 99a (1.70)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The bounds proved here use no regularity of the backgrounds: they hold at every family `W₀` of
unitary backgrounds of the levels.

T. Bałaban, CMP 99 (1985), 75 (CMP 99a), the proof of Theorem 4, PDF p. 88: "From (105) and (106)
we have for `x ∈ Bʲ(Λ_j)`,
`|u₁(x) − 1| ≦ Σ_{n=j−1}^{0} (|(R̄ⁿ_{0,x_{n+1}}Ū₁ⁿ)‾ − 1|
+ |(R̄ⁿ_{0,x_{n+1}}Ū₁ⁿ)(Γ_{x_{n+1},x_n}) − 1|)
≦ 2 Σ_{n=0}^{j−1} max_{x∈B(x_{n+1})} |(1/i) log(R̄ⁿ_{0,x_{n+1}}Ū₁ⁿ)(Γ_{x_{n+1},x})|`   (1.70)".
On the carrier the gauge of CMP 98 (106) is `chartGaugeLevel` (one axial word per offset), built
level by level from the brackets `c(x) = g(x₁)⁻¹ r(x)` (`chartGaugeFactor`): `g` the exponential of
the logarithmic average (105) at the centre `x₁` of the block of `x`, `r(x)` the relative contour
variable from `x₁` to `x`.

**Weaker than the print, said first.** The first line of (1.70) in product form,
`1 + ‖u − 1‖ ≤ ∏ (1 + εₘ)` (the print's sum, to second order in the `εₘ`); the bound of a level is
uniform over its sites (the print reads the ancestry `x_n` of `x` only); the term of `g` is
`‖g⁻¹ − 1‖ ≤ e^{‖X‖} − 1` with `X` the (105) average (the carrier's `g` is a unit, not shown to be
unitary); the second line of (1.70), the bound by the logarithms, is not here; the whole torus;
single axial words (CMP 98 (52)), not the contour families of the chart built on (0.4).

* `norm_coe_toUnits_conj_sub_one`: conjugation by a unitary keeps the distance to `1`.
* `norm_chartGaugeFactor_sub_one_le`: the bracket of (106),
  `‖c(x) − 1‖ ≤ (e^{‖X‖} − 1) + ‖r(x) − 1‖`.
* `norm_chartGaugeLevel_succ_sub_one_le`: one level, `‖P_{i+1}(x) − 1‖ ≤ a + b + a b`.
* `norm_chartGaugeLevel_sub_one_le_prod`: all levels, `‖P_i(x) − 1‖ ≤ ∏_{m<i} (1 + εₘ) − 1`.
* `norm_chartGaugeLevel_sub_one_le`: **the first line of (1.70)**, from bounds `sₘ` of the
  averages (105) and `tₘ` of the relative contour variables on each level:
  `‖P_i(x) − 1‖ ≤ ∏_{m<i} (e^{sₘ} + tₘ) − 1`.
* Witness: `norm_chartGaugeLevel_self_hypotheses`: at `W = W₀` the hypotheses hold with
  `sₘ = tₘ = 0` and the bound is `0`, attained.
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**Conjugation by a unitary keeps the distance to `1`**: `‖T⁻¹ Y T − 1‖ = ‖Y − 1‖`. -/
theorem norm_coe_toUnits_conj_sub_one (T : unitary A) (Y : Aˣ) :
    ‖(((Unitary.toUnits T)⁻¹ * Y * Unitary.toUnits T : Aˣ) : A) - 1‖ = ‖(Y : A) - 1‖ := by
  have hinv : (((Unitary.toUnits T)⁻¹ : Aˣ) : A) = ((T⁻¹ : unitary A) : A) := rfl
  have hval : ((Unitary.toUnits T : Aˣ) : A) = (T : A) := rfl
  have e : (((Unitary.toUnits T)⁻¹ * Y * Unitary.toUnits T : Aˣ) : A) - 1 =
      ((T⁻¹ : unitary A) : A) * ((Y : A) - 1) * (T : A) := by
    rw [Units.val_mul, Units.val_mul, ← hinv, ← hval, mul_sub, sub_mul, mul_one, Units.inv_mul]
  rw [e, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

/-! ### The bracket of (106) -/

section Block

variable (L : ℕ) (o : List ι) {M : ℕ}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. A
THEOREM, certified on its statement and binders (proofs not read). The first line of CMP 99a (1.70)
(PDF p. 88) for the gauge of CMP 98 (106), in PRODUCT form `∏ (e^{sₘ} + tₘ) − 1` (the print: the
sum), with bounds uniform over each level; the statement is for `P_i` on every level `i`. The second
line of (1.70) and (1.71)–(1.73) are not here. No average of fields enters (`W₀`, `W` arbitrary
unitary families); one axial word per offset; the whole torus. Witness: `W = W₀` only (the gauge is
`1`, all bounds `0`). **The bracket of CMP 98 (106)** (`chartGaugeFactor`, the two terms of the
first line of CMP 99a (1.70)): `‖c(x) − 1‖ ≤ (e^{‖X‖} − 1) + ‖r(x) − 1‖`, `X` the logarithmic
average (105) at the centre of the block of `x` and `r(x) = V(Γ) V₀(Γ)⁻¹` the relative contour
variable from the centre to `x` along its axial word. Weaker than the print: the term of `g` is
`‖g⁻¹ − 1‖` bounded by `e^{‖X‖} − 1`. -/
theorem norm_chartGaugeFactor_sub_one_le (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (x : ι → ZMod (L * M)) :
    ‖(chartGaugeFactor L o V₀ V x : A) - 1‖ ≤
      (Real.exp ‖relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) V₀ V
          (torusBlockCenter L M (torusBlockIndex L M x))‖ - 1) +
        ‖((blockTransport L o V x * (blockTransport L o V₀ x)⁻¹ : unitary A) : A) - 1‖ := by
  have hc : (chartGaugeFactor L o V₀ V x : A) =
      NormedSpace.exp (-relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) V₀ V
          (torusBlockCenter L M (torusBlockIndex L M x))) *
        ((blockTransport L o V x * (blockTransport L o V₀ x)⁻¹ : unitary A) : A) := by
    rw [chartGaugeFactor, Units.val_mul, coe_expUnit_inv]
    rfl
  rw [hc]
  have e : ∀ (E : A) (r : unitary A), E * (r : A) - 1 = (E - 1) * (r : A) + ((r : A) - 1) :=
    fun E r ↦ by noncomm_ring
  rw [e]
  have hexp := NormedSpace.norm_exp_sub_one_le
    (-relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) V₀ V
      (torusBlockCenter L M (torusBlockIndex L M x)))
  rw [norm_neg] at hexp
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_coe_unitary]
  linarith

end Block

/-! ### The levels -/

section Tower

variable {L N : ℕ} (o : List ι)
  {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**One level of the gauge of (106)**: with `a = ‖P_i(x₁) − 1‖` (`x₁` the block of `x`) and
`b = ‖c(x) − 1‖` the bracket, `‖P_{i+1}(x) − 1‖ ≤ a + b + a b` (the transport by the background
from the centre is unitary and drops out). -/
theorem norm_chartGaugeLevel_succ_sub_one_le (i : ℕ) (x : ι → ZMod (towerSize L N (i + 1))) :
    ‖(chartGaugeLevel A L N o W₀ W (i + 1) x : A) - 1‖ ≤
      ‖(chartGaugeLevel A L N o W₀ W i (torusBlockIndex L (towerSize L N i) x) : A) - 1‖ +
        ‖(chartGaugeFactor L o (M := towerSize L N i) (W₀ (i + 1)) (W (i + 1)) x : A) - 1‖ +
        ‖(chartGaugeLevel A L N o W₀ W i (torusBlockIndex L (towerSize L N i) x) : A) - 1‖ *
          ‖(chartGaugeFactor L o (M := towerSize L N i) (W₀ (i + 1)) (W (i + 1)) x : A) - 1‖ := by
  rw [chartGaugeLevel_succ, norm_coe_toUnits_conj_sub_one, Units.val_mul]
  exact norm_mul_sub_one_le_of_le le_rfl le_rfl

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**The gauge of (106) from bounds of its brackets** (the first line of CMP 99a (1.70), product
form): if every bracket of level `m + 1` is within `εₘ` of `1`, then
`‖P_i(x) − 1‖ ≤ ∏_{m<i} (1 + εₘ) − 1` on every level `i`. Weaker than the print: the product
(second order in the `εₘ`) and a bound uniform over the sites of each level. -/
theorem norm_chartGaugeLevel_sub_one_le_prod (ε : ℕ → ℝ)
    (hε : ∀ m (y : ι → ZMod (towerSize L N (m + 1))),
      ‖(chartGaugeFactor L o (M := towerSize L N m) (W₀ (m + 1)) (W (m + 1)) y : A) - 1‖ ≤ ε m) :
    ∀ i (x : ι → ZMod (towerSize L N i)),
      ‖(chartGaugeLevel A L N o W₀ W i x : A) - 1‖ ≤ ∏ m ∈ Finset.range i, (1 + ε m) - 1 := by
  have hε0 : ∀ m, 0 ≤ ε m := fun m ↦ (norm_nonneg _).trans (hε m 0)
  intro i
  induction i with
  | zero => intro x; simp
  | succ i ih =>
    intro x
    have h := norm_chartGaugeLevel_succ_sub_one_le (W₀ := W₀) (W := W) o i x
    have ha := ih (torusBlockIndex L (towerSize L N i) x)
    have hb := hε i x
    have hP : 0 ≤ ∏ m ∈ Finset.range i, (1 + ε m) - 1 := (norm_nonneg _).trans ha
    have hab := mul_le_mul ha hb (norm_nonneg _) hP
    rw [Finset.prod_range_succ]
    nlinarith [h, ha, hb, hab, hε0 i]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. A
THEOREM, certified on its statement and binders (proofs not read). The first line of CMP 99a (1.70)
(PDF p. 88) for the gauge of CMP 98 (106), in PRODUCT form `∏ (e^{sₘ} + tₘ) − 1` (the print: the
sum), with bounds uniform over each level; the statement is for `P_i` on every level `i`. The second
line of (1.70) and (1.71)–(1.73) are not here. No average of fields enters (`W₀`, `W` arbitrary
unitary families); one axial word per offset; the whole torus. Witness: `W = W₀` only (the gauge is
`1`, all bounds `0`). **The first line of CMP 99a (1.70)** at the gauge of CMP 98 (106), product
form: if on every level `m + 1` the logarithmic averages (105) at the block centres are at most `sₘ`
and the relative contour variables from the centres are within `tₘ` of `1`, then on every level `i`
`‖P_i(x) − 1‖ ≤ ∏_{m<i} (e^{sₘ} + tₘ) − 1`. Weaker than the print: the product form (second order),
bounds uniform over each level, the term of `g` through `e^{sₘ} − 1`; the second line of (1.70) (the
logarithms) is not here; the whole torus; single axial words. -/
theorem norm_chartGaugeLevel_sub_one_le (s t : ℕ → ℝ)
    (hs : ∀ m (y : ι → ZMod (towerSize L N (m + 1))),
      ‖relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) (W₀ (m + 1)) (W (m + 1))
          (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) y))‖ ≤ s m)
    (ht : ∀ m (y : ι → ZMod (towerSize L N (m + 1))),
      ‖((blockTransport L o (M := towerSize L N m) (W (m + 1)) y *
          (blockTransport L o (M := towerSize L N m) (W₀ (m + 1)) y)⁻¹ : unitary A) : A) - 1‖ ≤
        t m) :
    ∀ i (x : ι → ZMod (towerSize L N i)),
      ‖(chartGaugeLevel A L N o W₀ W i x : A) - 1‖ ≤
        ∏ m ∈ Finset.range i, (Real.exp (s m) + t m) - 1 := by
  have h := norm_chartGaugeLevel_sub_one_le_prod (W₀ := W₀) (W := W) o
    (fun m ↦ Real.exp (s m) - 1 + t m) fun m y ↦
      (norm_chartGaugeFactor_sub_one_le L o (M := towerSize L N m) (W₀ (m + 1)) (W (m + 1)) y).trans
        (add_le_add (sub_le_sub_right (Real.exp_le_exp.2 (hs m y)) 1) (ht m y))
  intro i x
  refine (h i x).trans_eq ?_
  congr 1
  exact Finset.prod_congr rfl fun m _ ↦ by ring

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
**Witness: the bound is attained at the background** — at `W = W₀` the averages (105) vanish and
the relative contour variables are `1`, so the hypotheses of `norm_chartGaugeLevel_sub_one_le` hold
with `sₘ = tₘ = 0`, the gauge is `1` and the bound `∏ (e⁰ + 0) − 1` is `0`: attained. -/
theorem norm_chartGaugeLevel_self_hypotheses :
    (∀ m (y : ι → ZMod (towerSize L N (m + 1))),
      ‖relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) (W (m + 1)) (W (m + 1))
          (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) y))‖ ≤ 0) ∧
    (∀ m (y : ι → ZMod (towerSize L N (m + 1))),
      ‖((blockTransport L o (M := towerSize L N m) (W (m + 1)) y *
          (blockTransport L o (M := towerSize L N m) (W (m + 1)) y)⁻¹ : unitary A) : A) - 1‖ ≤
        0) ∧
    ∀ i (x : ι → ZMod (towerSize L N i)),
      ‖(chartGaugeLevel A L N o W W i x : A) - 1‖ = 0 ∧
        ∏ m ∈ Finset.range i, (Real.exp ((0 : ℕ → ℝ) m) + (0 : ℕ → ℝ) m) - 1 = 0 := by
  refine ⟨fun m y ↦ (norm_eq_zero.2 (relativeLogAverage_self _ _ _ _ _)).le, fun m y ↦ by simp,
    fun i x ↦ ⟨by simp, by simp⟩⟩

end Tower

end LatticeGauge
