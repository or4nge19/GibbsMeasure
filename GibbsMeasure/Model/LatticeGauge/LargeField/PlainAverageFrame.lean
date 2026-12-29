/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PlainAverageFactorization
public import GibbsMeasure.Mathlib.Analysis.Normed.Ring.UnitsConj

/-!
# The centered iteration of the plain average in the comb frame

YM3/YM3_main.tex @5d883a6, proof of Proposition I-27-78 (L38802–38816): "Use the centered
iteration of I-39-36, I-39-43 and its one-step factorization. Decreasing `a_plain, c_plain`, the
reference curvatures and centered perturbations at every intermediate stage remain in the one-step
mean chart. The accumulated factors `v_i` are sufficiently close to the identity that their
conjugations preserve the strict logarithm domains. On these domains, the series logarithm
commutes with conjugation, so the one-step factorization remains valid for the accumulated complex
gauges. Induction in the factorization therefore gives the complex plain average
`𝓜^j(e^{ia₀} U₀)(c) = v_j(c₋) e^{ia_j(c)} W_j(c) v_j(c₊)⁻¹`, `W_j = 𝓜^j U₀`. The centered estimates
give `|a_j(c)| ≤ 2τ` and `|v_j(c_±)^{±1} - 1| ≤ C_v(L) τ`."

The iteration is run in the comb frame of the base (`PlainAverage`: the comb gauge of `U₀` on the
finest level of the tower, Lemma I-10-51, makes the base a flat field `e^{iβ}`): every reference
iterate is a flat base `e^{iβ_k}` gauged by the accumulated vertex gauge `g_k` of
prop:flat-complex-averaging (`straightenedIterate` at the identity, `straighteningGauge`), and the
perturbed iterate is `(e^{ia_k} e^{iβ_k})^{w_k g_k}` with a second accumulated gauge `w_k`:

* `norm_units_mul_sub_one_le_exp`, `norm_le_exp_of_norm_sub_one_le`,
  `norm_units_conj_sub_one_le_exp`, `norm_expField_mul_expField_sub_one_le`: the elementary bounds
  of products and conjugates (with the staged `Units.norm_mul_mul_inv_sub_one_le`);
* `complexBlockAverage_frame`: **one step of the factorization at a flat base under the accumulated
  complex gauges**: the complex branch is covariant under `w g` (their conjugations preserve
  `𝒪'_c`, `complexBlockAverage_gaugeTransform_of_norm_sub_one_le`), eq:straightening-factorization
  at the bases `e^{iβ}` and `1` (`straightening_factorization`), and the series logarithm commutes
  with the conjugation by `𝗏(1, β)(c₋)`:
  `𝓜((e^{ia} e^{iβ})^{w g}) = (e^{ia'} e^{iβ'})^{w' g'}`, `β' = 𝒬¹(1, β)`,
  `a'(c) = Ad(𝗏(1, β)(c₋))⁻¹ 𝒬¹(e^{iβ}, a)(c)`, `g'(y) = g(y_c) 𝗏(1, β)(y)`,
  `w'(y) = w(y_c) · g(y_c) 𝗏(e^{iβ}, a)(y) g(y_c)⁻¹`;
* `frameStep_bounds`: `|a'| ≤ e^{2 κ_st |β|} ((L + K_st |β|) |a| + H_st |a|²)` and
  `|(g 𝗏(e^{iβ}, a) g⁻¹)^{±1} - 1| ≤ e^{2 κ_st |a|} - 1` for `e^{2 s_g} ≤ 2`;
* `complexLevelAverage_frame`: **the induction in the factorization** ("`k` remaining steps from
  scale `θ`", as `complexLevelAverage_gaugeTransform_expField`): the complex iterates of
  `(e^{ia} e^{iβ})^{w g}` are defined at every link and equal `(e^{ia_k} e^{iβ_k})^{w_k g_k}` with
  `|a_k| ≤ θ L^k τ₀ e^{e + E θ ∑_{j<k} L^j}` (`E = 4 κ_st u₀ + 2 K_st u₀/L + 2 H_st τ₀/L`) and
  `|w_k^{±1} - 1| ≤ e^{s_w + 4 κ_st τ₀ θ ∑_{j<k} L^j} - 1`, together with the bounds of the flat
  bases `β_k` and gauges `g_k`; if `(e^{ia} e^{iβ})^{w g}` is unitary at every link, so is every
  iterate (YM3 L38819–38820: "for real arguments the complex and real means coincide at each
  stage"; one step: `coe_complexBlockAverage_mem_unitary_of_norm_sub_one_le`);
* `complexBlockAverage_gaugeTransform_frame`, `complexLevelAverage_gaugeTransform_frame`: **the
  iterates are covariant under a further complex gauge `v` near the identity** (L38806–38812, "the
  one-step factorization remains valid for the accumulated complex gauges"; I-3-55 for complex
  gauges along `𝓜^k`): under the budgets of `complexLevelAverage_frame` and
  `4 (s_v + s_w + 4 κ_st τ₀ θ ∑_{j<k} L^j) ≤ r_st`, `𝓜^k(F^v)(c) = v(x₋) 𝓜^k(F)(c) v(x₊)⁻¹`,
  `x_±` the iterated block centres (`levelEmbedN`) of the end points of `c`.
-/

@[expose] public section

open NormedSpace Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]

/-! ### Products and conjugates of units near the identity -/

section Units

omit [Nonempty n] in
/-- A product of units within `e^s - 1` and `e^t - 1` of `1` (with their inverses) is within
`e^{s + t} - 1` of `1`, and so is its inverse. -/
theorem norm_units_mul_sub_one_le_exp {u v : (Matrix n n ℂ)ˣ} {s t : ℝ}
    (hu : ‖(u : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
      ‖(↑u⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1)
    (hv : ‖(v : Matrix n n ℂ) - 1‖ ≤ Real.exp t - 1 ∧
      ‖(↑v⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp t - 1) :
    ‖((u * v : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ Real.exp (s + t) - 1 ∧
      ‖(↑(u * v)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp (s + t) - 1 := by
  have he : Real.exp (s + t) - 1 = (1 + (Real.exp s - 1)) * (1 + (Real.exp t - 1)) - 1 := by
    rw [Real.exp_add]; ring
  have he' : Real.exp (s + t) - 1 = (1 + (Real.exp t - 1)) * (1 + (Real.exp s - 1)) - 1 := by
    rw [Real.exp_add]; ring
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]
  exact ⟨he ▸ norm_mul_sub_one_le_mul_one_add hu.1 hv.1,
    he' ▸ norm_mul_sub_one_le_mul_one_add hv.2 hu.2⟩

/-- A matrix within `e^s - 1` of `1` has norm at most `e^s`. -/
theorem norm_le_exp_of_norm_sub_one_le {A : Matrix n n ℂ} {s : ℝ}
    (h : ‖A - 1‖ ≤ Real.exp s - 1) : ‖A‖ ≤ Real.exp s := by
  have := norm_le_norm_sub_add A 1
  rw [norm_one] at this
  linarith

/-- The conjugate `g 𝗏 g⁻¹` of a unit `𝗏` within `e^x - 1` of `1` by a unit `g` within `e^s - 1`
of `1` (with their inverses), `e^{2s} ≤ 2`, is within `e^{2x} - 1` of `1`, and so is its
inverse. -/
theorem norm_units_conj_sub_one_le_exp {g v : (Matrix n n ℂ)ˣ} {s x : ℝ} (hx : 0 ≤ x)
    (hs2 : Real.exp (2 * s) ≤ 2)
    (hg : ‖(g : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
      ‖(↑g⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1)
    (hv : ‖(v : Matrix n n ℂ) - 1‖ ≤ Real.exp x - 1 ∧
      ‖(↑v⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp x - 1) :
    ‖((g * v * g⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ Real.exp (2 * x) - 1 ∧
      ‖(↑(g * v * g⁻¹)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp (2 * x) - 1 := by
  have hκ : ‖(g : Matrix n n ℂ)‖ * ‖((g⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ 2 := by
    have h1 := norm_le_exp_of_norm_sub_one_le hg.1
    have h2 := norm_le_exp_of_norm_sub_one_le hg.2
    have h3 : Real.exp s * Real.exp s = Real.exp (2 * s) := by rw [← Real.exp_add]; ring_nf
    calc ‖(g : Matrix n n ℂ)‖ * ‖((g⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖
        ≤ Real.exp s * Real.exp s := mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ 2 := h3 ▸ hs2
  have hx2 : 2 * (Real.exp x - 1) ≤ Real.exp (2 * x) - 1 := by
    have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
    have h2 : 1 ≤ Real.exp x := Real.one_le_exp hx
    rw [h1]
    nlinarith
  have hx0 : 0 ≤ Real.exp x - 1 := by linarith [Real.one_le_exp hx]
  have hb {A : Matrix n n ℂ} (hA : ‖A - 1‖ ≤ Real.exp x - 1) :
      ‖(g : Matrix n n ℂ) * A * ((g⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
        Real.exp (2 * x) - 1 :=
    (Units.norm_mul_mul_inv_sub_one_le g A).trans
      ((mul_le_mul hκ hA (norm_nonneg _) zero_le_two).trans hx2)
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact hb hv.1
  · rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, Units.val_mul, Units.val_mul]
    exact hb hv.2

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- The links of `e^{ia} e^{iβ}` and their inverses are within `e^{ρ + ρ'} - 1` of `1` when
`‖a‖_∞ ≤ ρ`, `‖β‖_∞ ≤ ρ'`. -/
theorem norm_expField_mul_expField_sub_one_le {X : Type*}
    {a b : LatticeLink X ι → Matrix n n ℂ} {ρ ρ' : ℝ} (ha : ∀ l, ‖a l‖ ≤ ρ)
    (hb : ∀ l, ‖b l‖ ≤ ρ') (l : LatticeLink X ι) :
    ‖((expField a * expField b) l : Matrix n n ℂ) - 1‖ ≤ Real.exp (ρ + ρ') - 1 ∧
      ‖(↑((expField a * expField b) l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp (ρ + ρ') - 1 :=
  norm_units_mul_sub_one_le_exp (norm_coe_expField_sub_one_le ha l)
    (norm_coe_expField_sub_one_le hb l)

end Units

/-! ### One step -/

section Step

variable (L : ℕ) [NeZero L]

/-- **One step of the factorization at a flat base under the accumulated complex gauges** (YM3
L38806–38812; `#n ≤ 3`): for `‖a‖_∞, ‖β‖_∞ < r_st`, `‖a‖_∞ + ‖β‖_∞ ≤ r_*` and gauges `w, g`
within `e^{s_w} - 1`, `e^{s_g} - 1` of `1`, `2 (s_w + s_g) ≤ r_*`, the field `(e^{ia} e^{iβ})^{w g}`
lies in `𝒪'_c` and `𝓜((e^{ia} e^{iβ})^{w g})(c) = (e^{ia'} e^{iβ'})^{w' g'}(c)` with
`β' = 𝒬¹(1, β)`, `a'(c) = Ad(𝗏(1, β)(c₋))⁻¹ 𝒬¹(e^{iβ}, a)(c)`, `g'(y) = g(y_c) 𝗏(1, β)(y)` and
`w'(y) = w(y_c) · g(y_c) 𝗏(e^{iβ}, a)(y) g(y_c)⁻¹`; if `(e^{ia} e^{iβ})^{w g}` is unitary, so is
its average at `c` (`coe_complexBlockAverage_mem_unitary_of_norm_sub_one_le`). -/
theorem complexBlockAverage_frame (hn : Fintype.card n < 4) {N' : ℕ} [NeZero N']
    {a β : Form ι n (ι → ZMod (L * N'))} {w g : (ι → ZMod (L * N')) → (Matrix n n ℂ)ˣ}
    {sw sg : ℝ} (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L)
    (hβ : ‖β‖ < straighteningRadius (Fintype.card ι) L)
    (haβ : ‖a‖ + ‖β‖ ≤ averageLogRadius (Fintype.card ι) L) (hsw : 0 ≤ sw) (hsg : 0 ≤ sg)
    (hs2 : 2 * (sw + sg) ≤ averageLogRadius (Fintype.card ι) L)
    (hw : ∀ y, ‖(w y : Matrix n n ℂ) - 1‖ ≤ Real.exp sw - 1 ∧
      ‖(↑(w y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sw - 1)
    (hg : ∀ y, ‖(g y : Matrix n n ℂ) - 1‖ ≤ Real.exp sg - 1 ∧
      ‖(↑(g y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sg - 1)
    (c : LatticeLink (ι → ZMod N') ι) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (w * g)
        (expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (β l : Matrix n n ℂ)) ∈
      complexBlockAverageDomain (Matrix n n ℂ) L N' c ∧
    complexBlockAverage L N' (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (w * g) (expField (fun l ↦ (a l : Matrix n n ℂ)) *
          expField fun l ↦ (β l : Matrix n n ℂ))) c =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        ((fun y ↦ w (torusBlockCenter L N' y) * (g (torusBlockCenter L N' y) *
            straighteningVertex L N' (expField fun l ↦ (β l : Matrix n n ℂ)) a y *
              (g (torusBlockCenter L N' y))⁻¹)) *
          fun y ↦ g (torusBlockCenter L N' y) * straighteningVertex L N' 1 β y)
        (expField (fun l ↦ (tracelessConj n
            (((straighteningVertex L N' 1 β l.site)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)
            (straighteningStep L N' (expField fun l ↦ (β l : Matrix n n ℂ)) a l) :
              Matrix n n ℂ)) *
          expField fun l ↦ (straighteningStep L N' 1 β l : Matrix n n ℂ)) c ∧
    ((∀ l, ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (w * g)
        (expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (β l : Matrix n n ℂ)) l :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) →
      ((complexBlockAverage L N' (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (w * g) (expField (fun l ↦ (a l : Matrix n n ℂ)) *
          expField fun l ↦ (β l : Matrix n n ℂ))) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
            unitary (Matrix n n ℂ)) := by
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hX := norm_expField_mul_expField_sub_one_le (n := n)
    (a := fun l ↦ (a l : Matrix n n ℂ)) (b := fun l ↦ (β l : Matrix n n ℂ))
    (fun l ↦ norm_le_pi_norm a l) (fun l ↦ norm_le_pi_norm β l)
  have hv (y : ι → ZMod (L * N')) :
      ‖(((w * g) y : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ Real.exp (sw + sg) - 1 ∧
        ‖(↑((w * g) y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp (sw + sg) - 1 :=
    norm_units_mul_sub_one_le_exp (hw y) (hg y)
  obtain ⟨hdom, hcov, hunit⟩ := complexBlockAverage_gaugeTransform_of_norm_sub_one_le L
    (add_nonneg (norm_nonneg a) (norm_nonneg β)) haβ (add_nonneg hsw hsg) hs2 hX hv c
  refine ⟨hdom, ?_, hunit⟩
  rw [hcov]
  have hf := straightening_factorization L hn hβ ha c
  have hf0 := straightening_factorization L hn (b := 0) (a := β)
    (by rw [norm_zero]; exact hr0) hβ c
  have h1 : (expField fun l ↦ ((0 : Form ι n (ι → ZMod (L * N'))) l : Matrix n n ℂ)) = 1 := by
    simpa using expField_zero_form_mul L (n := n) (N := N') 1
  rw [h1, mul_one, complexBlockAverage_one_eq, Pi.one_apply, mul_one] at hf0
  -- the conjugated exponential
  obtain ⟨s, hs⟩ : ∃ s, s = straighteningVertex L N' 1 β c.site := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Matrix n n ℂ,
      q = (straighteningStep L N' (expField fun l ↦ (β l : Matrix n n ℂ)) a c : Matrix n n ℂ) :=
    ⟨_, rfl⟩
  have hE : expUnit (Complex.I • (tracelessConj n ((s⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)
      (straighteningStep L N' (expField fun l ↦ (β l : Matrix n n ℂ)) a c) : Matrix n n ℂ)) =
        s⁻¹ * expUnit (Complex.I • q) * s := by
    let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
    have key (u : (Matrix n n ℂ)ˣ) (x : Matrix n n ℂ) :
        expUnit ((u : Matrix n n ℂ) * x * ((u⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) =
          u * expUnit x * u⁻¹ :=
      Units.ext (by simp only [coe_expUnit, Units.val_mul, NormedSpace.exp_units_conj])
    rw [coe_tracelessConj_apply, Ring.inverse_unit, inv_inv, ← hq]
    have hsm : Complex.I • (((s⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * (q * (s : Matrix n n ℂ))) =
        ((s⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * (Complex.I • q) * (s : Matrix n n ℂ) := by
      rw [mul_assoc, smul_mul_assoc, mul_smul_comm]
    have hk := key s⁻¹ (Complex.I • q)
    rw [inv_inv] at hk
    rw [hsm, hk]
  have hEc : expField (fun l ↦ (tracelessConj n
      (((straighteningVertex L N' 1 β l.site)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)
      (straighteningStep L N' (expField fun l ↦ (β l : Matrix n n ℂ)) a l) :
        Matrix n n ℂ)) c = s⁻¹ * expUnit (Complex.I • q) * s := by
    rw [← hE]
    subst hs
    rfl
  simp only [gaugeTransform_apply, Pi.mul_apply]
  rw [hEc, hf, hf0, ← hs, ← hq]
  simp only [expField, LatticeLink.target]
  group

/-- **The bounds of one step in the comb frame** (lem:one-step-straightening at the base `e^{iβ}`,
`norm_straighteningStep_le_of_lt`, `straighteningVertex_bounds`, `straighteningVertex_one_bounds`;
`#n ≤ 3`): for `‖a‖_∞, ‖β‖_∞ < r_st`, the next perturbation
`a'(c) = Ad(𝗏(1, β)(c₋))⁻¹ 𝒬¹(e^{iβ}, a)(c)` satisfies
`‖a'‖_∞ ≤ e^{2 κ_st ‖β‖_∞} ((L + K_st ‖β‖_∞) ‖a‖_∞ + H_st ‖a‖²_∞)`, and for a gauge `g` within
`e^{s_g} - 1` of `1`, `e^{2 s_g} ≤ 2`, the conjugated vertex `g(y_c) 𝗏(e^{iβ}, a)(y) g(y_c)⁻¹` and
its inverse are within `e^{2 κ_st ‖a‖_∞} - 1` of `1`. -/
theorem frameStep_bounds (hn : Fintype.card n < 4) {N' : ℕ} [NeZero N']
    {a β : Form ι n (ι → ZMod (L * N'))} {g : (ι → ZMod (L * N')) → (Matrix n n ℂ)ˣ} {sg : ℝ}
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L)
    (hβ : ‖β‖ < straighteningRadius (Fintype.card ι) L) (hsg2 : Real.exp (2 * sg) ≤ 2)
    (hg : ∀ y, ‖(g y : Matrix n n ℂ) - 1‖ ≤ Real.exp sg - 1 ∧
      ‖(↑(g y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sg - 1) :
    ‖(fun c ↦ tracelessConj n
        (((straighteningVertex L N' 1 β c.site)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)
        (straighteningStep L N' (expField fun l ↦ (β l : Matrix n n ℂ)) a c) :
          Form ι n (ι → ZMod N'))‖ ≤
      Real.exp (2 * (straighteningKappa (Fintype.card ι) L * ‖β‖)) *
        ((L + straighteningKernelConstant (Fintype.card ι) L * ‖β‖) * ‖a‖ +
          straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2) ∧
    ∀ y : ι → ZMod N',
      ‖((g (torusBlockCenter L N' y) *
          straighteningVertex L N' (expField fun l ↦ (β l : Matrix n n ℂ)) a y *
            (g (torusBlockCenter L N' y))⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
        Real.exp (2 * (straighteningKappa (Fintype.card ι) L * ‖a‖)) - 1 ∧
      ‖(↑(g (torusBlockCenter L N' y) *
          straighteningVertex L N' (expField fun l ↦ (β l : Matrix n n ℂ)) a y *
            (g (torusBlockCenter L N' y))⁻¹)⁻¹ : Matrix n n ℂ) - 1‖ ≤
        Real.exp (2 * (straighteningKappa (Fintype.card ι) L * ‖a‖)) - 1 := by
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := inv_nonneg.2 hr0.le
  have hQ := norm_straighteningStep_le_of_lt L (N := N') hβ ha
  have hB0 : 0 ≤ (L + straighteningKernelConstant (Fintype.card ι) L * ‖β‖) * ‖a‖ +
      straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2 := by
    unfold straighteningRemainderConstant straighteningKernelConstant
    positivity
  refine ⟨(pi_norm_le_iff_of_nonneg (mul_nonneg (Real.exp_pos _).le hB0)).2 fun c ↦ ?_,
    fun y ↦ ?_⟩
  · obtain ⟨⟨hs1, hs2⟩, -⟩ := straighteningVertex_one_bounds L hn (N' := N') hβ c.site
    have hn1 := norm_le_exp_of_norm_sub_one_le hs1
    have hn2 := norm_le_exp_of_norm_sub_one_le hs2
    have hq : ‖(straighteningStep L N' (expField fun l ↦ (β l : Matrix n n ℂ)) a c :
        Matrix n n ℂ)‖ ≤ (L + straighteningKernelConstant (Fintype.card ι) L * ‖β‖) * ‖a‖ +
          straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2 :=
      (norm_le_pi_norm _ c).trans hQ
    change ‖(tracelessConj n
        (((straighteningVertex L N' 1 β c.site)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)
        (straighteningStep L N' (expField fun l ↦ (β l : Matrix n n ℂ)) a c) :
          Matrix n n ℂ)‖ ≤ _
    rw [coe_tracelessConj_apply, Ring.inverse_unit, inv_inv]
    have he : Real.exp (2 * (straighteningKappa (Fintype.card ι) L * ‖β‖)) =
        Real.exp (straighteningKappa (Fintype.card ι) L * ‖β‖) *
          Real.exp (straighteningKappa (Fintype.card ι) L * ‖β‖) := by
      rw [← Real.exp_add]; ring_nf
    rw [he]
    calc ‖(((straighteningVertex L N' 1 β c.site)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
          ((straighteningStep L N' (expField fun l ↦ (β l : Matrix n n ℂ)) a c :
            Matrix n n ℂ) * (straighteningVertex L N' 1 β c.site : Matrix n n ℂ))‖
        ≤ ‖(((straighteningVertex L N' 1 β c.site)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ *
          (‖(straighteningStep L N' (expField fun l ↦ (β l : Matrix n n ℂ)) a c :
            Matrix n n ℂ)‖ * ‖(straighteningVertex L N' 1 β c.site : Matrix n n ℂ)‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp (straighteningKappa (Fintype.card ι) L * ‖β‖) *
          (((L + straighteningKernelConstant (Fintype.card ι) L * ‖β‖) * ‖a‖ +
            straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2) *
              Real.exp (straighteningKappa (Fintype.card ι) L * ‖β‖)) :=
          mul_le_mul hn2 (mul_le_mul hq hn1 (norm_nonneg _) hB0) (by positivity)
            (Real.exp_pos _).le
      _ = _ := by ring
  · obtain ⟨hv, -⟩ := straighteningVertex_bounds L hn (N' := N') hβ ha y
    exact norm_units_conj_sub_one_le_exp (mul_nonneg hκ (norm_nonneg a)) hsg2
      (hg (torusBlockCenter L N' y)) hv

/-- **One step in the comb frame, with its bounds** (`complexBlockAverage_frame`,
`frameStep_bounds`, `straighteningVertex_one_bounds`; `#n ≤ 3`): under the hypotheses of
`complexBlockAverage_frame` and `e^{2 s_g} ≤ 2`, the field `(e^{ia} e^{iβ})^{w g}` lies in every
`𝒪'_c` and `𝓜((e^{ia} e^{iβ})^{w g}) = (e^{ia'} e^{i𝒬¹(1, β)})^{w' g'}`,
`g'(y) = g(y_c) 𝗏(1, β)(y)`, with
`‖a'‖_∞ ≤ e^{2 κ_st ‖β‖_∞} ((L + K_st ‖β‖_∞) ‖a‖_∞ + H_st ‖a‖²_∞)`,
`|w'^{±1} - 1| ≤ e^{s_w + 2 κ_st ‖a‖_∞} - 1` and `|g'^{±1} - 1| ≤ e^{s_g + κ_st ‖β‖_∞} - 1`; if
`(e^{ia} e^{iβ})^{w g}` is unitary, so are its averages. -/
theorem exists_complexBlockAverage_frame (hn : Fintype.card n < 4) {N' : ℕ} [NeZero N']
    {a β : Form ι n (ι → ZMod (L * N'))} {w g : (ι → ZMod (L * N')) → (Matrix n n ℂ)ˣ}
    {sw sg : ℝ} (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L)
    (hβ : ‖β‖ < straighteningRadius (Fintype.card ι) L)
    (haβ : ‖a‖ + ‖β‖ ≤ averageLogRadius (Fintype.card ι) L) (hsw : 0 ≤ sw) (hsg : 0 ≤ sg)
    (hs2 : 2 * (sw + sg) ≤ averageLogRadius (Fintype.card ι) L) (hsg2 : Real.exp (2 * sg) ≤ 2)
    (hw : ∀ y, ‖(w y : Matrix n n ℂ) - 1‖ ≤ Real.exp sw - 1 ∧
      ‖(↑(w y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sw - 1)
    (hg : ∀ y, ‖(g y : Matrix n n ℂ) - 1‖ ≤ Real.exp sg - 1 ∧
      ‖(↑(g y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sg - 1) :
    (∀ c, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (w * g)
        (expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (β l : Matrix n n ℂ)) ∈
      complexBlockAverageDomain (Matrix n n ℂ) L N' c) ∧
    ((∀ l, ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (w * g)
        (expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (β l : Matrix n n ℂ)) l :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) →
      ∀ c', ((complexBlockAverage L N' (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (w * g) (expField (fun l ↦ (a l : Matrix n n ℂ)) *
          expField fun l ↦ (β l : Matrix n n ℂ))) c' : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
            unitary (Matrix n n ℂ)) ∧
    ∃ (a' : Form ι n (ι → ZMod N')) (w' : (ι → ZMod N') → (Matrix n n ℂ)ˣ),
      complexBlockAverage L N' (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (w * g)
          (expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (β l : Matrix n n ℂ))) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (w' * fun y ↦ g (torusBlockCenter L N' y) * straighteningVertex L N' 1 β y)
          (expField (fun l ↦ (a' l : Matrix n n ℂ)) *
            expField fun l ↦ (straighteningStep L N' 1 β l : Matrix n n ℂ)) ∧
      ‖a'‖ ≤ Real.exp (2 * (straighteningKappa (Fintype.card ι) L * ‖β‖)) *
        ((L + straighteningKernelConstant (Fintype.card ι) L * ‖β‖) * ‖a‖ +
          straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2) ∧
      (∀ y, ‖(w' y : Matrix n n ℂ) - 1‖ ≤
          Real.exp (sw + 2 * (straighteningKappa (Fintype.card ι) L * ‖a‖)) - 1 ∧
        ‖(↑(w' y)⁻¹ : Matrix n n ℂ) - 1‖ ≤
          Real.exp (sw + 2 * (straighteningKappa (Fintype.card ι) L * ‖a‖)) - 1) ∧
      ∀ y, ‖((g (torusBlockCenter L N' y) * straighteningVertex L N' 1 β y :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
          Real.exp (sg + straighteningKappa (Fintype.card ι) L * ‖β‖) - 1 ∧
        ‖(↑(g (torusBlockCenter L N' y) * straighteningVertex L N' 1 β y)⁻¹ : Matrix n n ℂ) -
          1‖ ≤ Real.exp (sg + straighteningKappa (Fintype.card ι) L * ‖β‖) - 1 := by
  have hA := fun c ↦ complexBlockAverage_frame L hn ha hβ haβ hsw hsg hs2 hw hg c
  obtain ⟨hb, hv⟩ := frameStep_bounds L hn (N' := N') (g := g) ha hβ hsg2 hg
  exact ⟨fun c ↦ (hA c).1, fun hU c ↦ (hA c).2.2 hU, _, _, funext fun c ↦ (hA c).2.1, hb,
    fun y ↦ norm_units_mul_sub_one_le_exp (hw _) (hv y),
    fun y ↦ norm_units_mul_sub_one_le_exp (hg _) (straighteningVertex_one_bounds L hn hβ y).1⟩

end Step

/-! ### The arithmetic of one step -/

section Arithmetic

/-- **The next perturbation** (the one-step bound at a flat base, with the conjugation by the
vertex at the identity): if `A = ‖a‖ ≤ θ t`, `A ≤ 2 θ τ₀`, `B = ‖β‖ ≤ 2 θ u₀` and
`X ≤ e^{2 κ B} ((L + K B) A + H A²)`, then `X ≤ (L θ) t e^{E θ}`,
`E = 4 κ u₀ + 2 K u₀/L + 2 H τ₀/L`. -/
theorem frame_next_perturbation_le {L κ K H u₀ τ₀ θ t A B X : ℝ} (hL : 0 < L) (hκ : 0 ≤ κ)
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hu₀ : 0 ≤ u₀) (hτ₀ : 0 ≤ τ₀) (hθ : 0 ≤ θ) (hA0 : 0 ≤ A)
    (hB0 : 0 ≤ B) (hA : A ≤ θ * t)
    (hA2 : A ≤ θ * (2 * τ₀)) (hB : B ≤ θ * (2 * u₀))
    (hX : X ≤ Real.exp (2 * (κ * B)) * ((L + K * B) * A + H * A ^ 2)) :
    X ≤ (L * θ) * (t * Real.exp ((4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ)) := by
  have hb1 : Real.exp (2 * (κ * B)) ≤ Real.exp (4 * κ * u₀ * θ) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hB hκ
    linarith
  have i1 : K * B * A ≤ K * (θ * (2 * u₀)) * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hK) hA0
  have i2 : H * A ^ 2 ≤ H * (θ * (2 * τ₀)) * A := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA2 hH) hA0
  have e1 : L * A + K * (θ * (2 * u₀)) * A + H * (θ * (2 * τ₀)) * A =
      L * A * (1 + (2 * K * u₀ / L + 2 * H * τ₀ / L) * θ) := by
    field_simp
    ring
  have hY0 : 0 ≤ (2 * K * u₀ / L + 2 * H * τ₀ / L) * θ := by positivity
  have ht : 0 ≤ θ * t := hA0.trans hA
  have i4 : L * A * (1 + (2 * K * u₀ / L + 2 * H * τ₀ / L) * θ) ≤
      L * (θ * t) * Real.exp ((2 * K * u₀ / L + 2 * H * τ₀ / L) * θ) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left hA hL.le) ?_ (by linarith) (by positivity)
    linarith [Real.add_one_le_exp ((2 * K * u₀ / L + 2 * H * τ₀ / L) * θ)]
  have hb2 : (L + K * B) * A + H * A ^ 2 ≤
      L * (θ * t) * Real.exp ((2 * K * u₀ / L + 2 * H * τ₀ / L) * θ) := by
    have e2 : (L + K * B) * A + H * A ^ 2 = L * A + K * B * A + H * A ^ 2 := by ring
    rw [e2]
    linarith
  have he3 : Real.exp (4 * κ * u₀ * θ) * Real.exp ((2 * K * u₀ / L + 2 * H * τ₀ / L) * θ) =
      Real.exp ((4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hP : 0 ≤ (L + K * B) * A + H * A ^ 2 := by
    have : 0 ≤ K * B := mul_nonneg hK hB0
    positivity
  calc X ≤ Real.exp (2 * (κ * B)) * ((L + K * B) * A + H * A ^ 2) := hX
    _ ≤ Real.exp (4 * κ * u₀ * θ) *
        (L * (θ * t) * Real.exp ((2 * K * u₀ / L + 2 * H * τ₀ / L) * θ)) :=
      mul_le_mul hb1 hb2 hP (Real.exp_pos _).le
    _ = (L * θ) * (t * (Real.exp (4 * κ * u₀ * θ) *
        Real.exp ((2 * K * u₀ / L + 2 * H * τ₀ / L) * θ))) := by ring
    _ = (L * θ) * (t * Real.exp ((4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ)) := by
      rw [he3]

/-- **The next base** (the one-step bound at the identity, `straighteningStep_one_step`): if
`B = ‖β‖ ≤ θ u`, `u ≤ 2 u₀` and `X ≤ L B + H B²`, then `X ≤ (L θ) u e^{2 H u₀ θ / L}`. -/
theorem frame_next_base_le {L H u₀ θ u B X : ℝ} (hL : 0 < L) (hH : 0 ≤ H) (hθ : 0 ≤ θ)
    (hu0 : 0 ≤ u) (hB0 : 0 ≤ B) (hB : B ≤ θ * u) (hu2 : u ≤ 2 * u₀)
    (hX : X ≤ L * B + H * B ^ 2) :
    X ≤ (L * θ) * (u * Real.exp (2 * H * u₀ / L * θ)) := by
  refine hX.trans ?_
  have hx : H / L * θ * u ≤ 2 * H * u₀ / L * θ := by
    have h1 : H / L * θ * u ≤ H / L * θ * (2 * u₀) :=
      mul_le_mul_of_nonneg_left hu2 (by positivity)
    have h2 : H / L * θ * (2 * u₀) = 2 * H * u₀ / L * θ := by ring
    linarith
  have h1 : L * B + H * B ^ 2 ≤ L * (θ * u) + H * (θ * u) ^ 2 := by
    have h2 : B ^ 2 ≤ (θ * u) ^ 2 := pow_le_pow_left₀ hB0 hB 2
    have h3 := mul_le_mul_of_nonneg_left hB hL.le
    have h4 := mul_le_mul_of_nonneg_left h2 hH
    linarith
  refine h1.trans ?_
  have hexp := (Real.add_one_le_exp (H / L * θ * u)).trans (Real.exp_le_exp.2 hx)
  have hLθu : 0 ≤ L * θ * u := by positivity
  have heq : L * (θ * u) + H * (θ * u) ^ 2 = (L * θ * u) * (H / L * θ * u + 1) := by
    field_simp
    ring
  rw [heq]
  calc (L * θ * u) * (H / L * θ * u + 1)
      ≤ (L * θ * u) * Real.exp (2 * H * u₀ / L * θ) := mul_le_mul_of_nonneg_left hexp hLθu
    _ = (L * θ) * (u * Real.exp (2 * H * u₀ / L * θ)) := by ring

end Arithmetic

/-! ### The induction in the factorization -/

section Tower

variable (L : ℕ) [NeZero L]

/-- **One step of the induction in the comb frame** (YM3 L38810–38815; `#n ≤ 3`): with
`σ ≥ 0` the remaining sum `∑_{j<k+1} L^j` of the budgets of `complexLevelAverage_frame`, the field
`(e^{ia} e^{iβ})^{w g}` lies in every `𝒪'_c`, and
`𝓜((e^{ia} e^{iβ})^{w g}) = (e^{ia'} e^{iβ'})^{w' g'}` (`β' = 𝒬¹(1, β)`,
`g'(y) = g(y_c) 𝗏(1, β)(y)`) with the next bounds `‖β'‖_∞ ≤ (L θ) u e^{2 H_st u₀ θ / L}`,
`‖a'‖_∞ ≤ (L θ) t e^{E θ}`, `|w'^{±1} - 1| ≤ e^{s_w + 4 κ_st τ₀ θ} - 1` and
`|g'^{±1} - 1| ≤ e^{s_g + 2 κ_st u₀ θ} - 1`; a unitary field has unitary averages. -/
theorem frameStep_next (hn : Fintype.card n < 4) {N' : ℕ} [NeZero N']
    {r H K κ u₀ τ₀ : ℝ} (hrd : r = straighteningRadius (Fintype.card ι) L)
    (hHd : H = straighteningRemainderConstant (Fintype.card ι) L)
    (hKd : K = straighteningKernelConstant (Fintype.card ι) L)
    (hκd : κ = straighteningKappa (Fintype.card ι) L) (hu₀ : 0 ≤ u₀) (hτ₀ : 0 ≤ τ₀)
    (hr : 2 * u₀ + 2 * τ₀ < r) {θ u c t e sw sg σ : ℝ} (hσ : 0 ≤ σ)
    {a β : Form ι n (ι → ZMod (L * N'))} {w g : (ι → ZMod (L * N')) → (Matrix n n ℂ)ˣ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hu0 : 0 ≤ u) (hβ : ‖β‖ ≤ θ * u) (hu : u ≤ u₀ * Real.exp c)
    (hc : c + 2 * H * u₀ / L * θ * σ ≤ Real.log 2) (ha : ‖a‖ ≤ θ * t)
    (ht : t ≤ τ₀ * Real.exp e)
    (he : e + (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ * σ ≤ Real.log 2)
    (hsw : 0 ≤ sw) (hsg : 0 ≤ sg)
    (hw : ∀ y, ‖(w y : Matrix n n ℂ) - 1‖ ≤ Real.exp sw - 1 ∧
      ‖(↑(w y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sw - 1)
    (hg : ∀ y, ‖(g y : Matrix n n ℂ) - 1‖ ≤ Real.exp sg - 1 ∧
      ‖(↑(g y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sg - 1)
    (hbg : 4 * (sg + κ * (2 * u₀) * θ * σ) ≤ r) (hbw : 4 * (sw + κ * (4 * τ₀) * θ * σ) ≤ r) :
    (∀ c', gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (w * g)
        (expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (β l : Matrix n n ℂ)) ∈
      complexBlockAverageDomain (Matrix n n ℂ) L N' c') ∧
    ((∀ l, ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (w * g)
        (expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (β l : Matrix n n ℂ)) l :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) →
      ∀ c', ((complexBlockAverage L N' (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (w * g) (expField (fun l ↦ (a l : Matrix n n ℂ)) *
          expField fun l ↦ (β l : Matrix n n ℂ))) c' : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
            unitary (Matrix n n ℂ)) ∧
    ∃ (a' : Form ι n (ι → ZMod N')) (w' : (ι → ZMod N') → (Matrix n n ℂ)ˣ),
      complexBlockAverage L N' (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (w * g)
          (expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (β l : Matrix n n ℂ))) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (w' * fun y ↦ g (torusBlockCenter L N' y) * straighteningVertex L N' 1 β y)
          (expField (fun l ↦ (a' l : Matrix n n ℂ)) *
            expField fun l ↦ (straighteningStep L N' 1 β l : Matrix n n ℂ)) ∧
      ‖straighteningStep (n := n) L N' 1 β‖ ≤ (L * θ) * (u * Real.exp (2 * H * u₀ / L * θ)) ∧
      ‖a'‖ ≤ (L * θ) * (t * Real.exp ((4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ)) ∧
      (∀ y, ‖(w' y : Matrix n n ℂ) - 1‖ ≤ Real.exp (sw + κ * (4 * τ₀) * θ) - 1 ∧
        ‖(↑(w' y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp (sw + κ * (4 * τ₀) * θ) - 1) ∧
      ∀ y, ‖((g (torusBlockCenter L N' y) * straighteningVertex L N' 1 β y :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ Real.exp (sg + κ * (2 * u₀) * θ) - 1 ∧
        ‖(↑(g (torusBlockCenter L N' y) * straighteningVertex L N' 1 β y)⁻¹ : Matrix n n ℂ) -
          1‖ ≤ Real.exp (sg + κ * (2 * u₀) * θ) - 1 := by
  -- the constants
  have hr0 : 0 < r := hrd ▸ straighteningRadius_pos (Fintype.card ι) L
  have hrr : r ≤ averageLogRadius (Fintype.card ι) L :=
    hrd ▸ (straighteningRadius_le_min _ L).1
  have hr16 : r ≤ 1 / 16 := hrr.trans (averageLogRadius_le _ L)
  have hH : 0 ≤ H := by rw [hHd]; unfold straighteningRemainderConstant; positivity
  have hK : 0 ≤ K := by rw [hKd]; unfold straighteningKernelConstant; positivity
  have hκ : 0 ≤ κ := by rw [hκd]; exact inv_nonneg.2 (straighteningRadius_pos _ L).le
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  -- the current norms
  have hexpc : Real.exp c ≤ 2 := by
    have h1 : 0 ≤ 2 * H * u₀ / L * θ * σ := by positivity
    have := Real.exp_le_exp.2 (show c ≤ Real.log 2 by linarith)
    rwa [Real.exp_log two_pos] at this
  have hexpe : Real.exp e ≤ 2 := by
    have h1 : 0 ≤ (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ * σ := by positivity
    have := Real.exp_le_exp.2 (show e ≤ Real.log 2 by linarith)
    rwa [Real.exp_log two_pos] at this
  have hu2 : u ≤ 2 * u₀ := hu.trans (by nlinarith [Real.exp_pos c])
  have ht2 : t ≤ 2 * τ₀ := ht.trans (by nlinarith [Real.exp_pos e])
  have hnβ : ‖β‖ ≤ θ * (2 * u₀) := hβ.trans (mul_le_mul_of_nonneg_left hu2 hθ)
  have hna : ‖a‖ ≤ θ * (2 * τ₀) := ha.trans (mul_le_mul_of_nonneg_left ht2 hθ)
  have hnβ' : ‖β‖ ≤ 2 * u₀ := hnβ.trans (mul_le_of_le_one_left (by positivity) hθ1)
  have hna' : ‖a‖ ≤ 2 * τ₀ := hna.trans (mul_le_of_le_one_left (by positivity) hθ1)
  have hβr : ‖β‖ < straighteningRadius (Fintype.card ι) L :=
    hrd ▸ (show ‖β‖ < r by linarith [norm_nonneg a])
  have har : ‖a‖ < straighteningRadius (Fintype.card ι) L :=
    hrd ▸ (show ‖a‖ < r by linarith [norm_nonneg β])
  have haβ : ‖a‖ + ‖β‖ ≤ averageLogRadius (Fintype.card ι) L := by linarith
  have hsg4 : 4 * sg ≤ r := by
    have : 0 ≤ κ * (2 * u₀) * θ * σ := by positivity
    linarith
  have hsw4 : 4 * sw ≤ r := by
    have : 0 ≤ κ * (4 * τ₀) * θ * σ := by positivity
    linarith
  have hs2 : 2 * (sw + sg) ≤ averageLogRadius (Fintype.card ι) L := by linarith
  have hsg2 : Real.exp (2 * sg) ≤ 2 := by
    have h3 : Real.exp (1 / 32) ≤ 2 := by
      have := Real.exp_le_exp.2 (show (1 / 32 : ℝ) ≤ Real.log 2 by
        have := Real.log_two_gt_d9
        linarith)
      rwa [Real.exp_log two_pos] at this
    linarith [Real.exp_le_exp.2 (show 2 * sg ≤ 1 / 32 by linarith)]
  have hmono {x y : ℝ} (h : x ≤ y) : Real.exp x - 1 ≤ Real.exp y - 1 := by
    linarith [Real.exp_le_exp.2 h]
  -- one step
  obtain ⟨hdom, hunit, a', w', hM, hna'', hw'', hg''⟩ := exists_complexBlockAverage_frame L hn
    (N' := N') har hβr haβ hsw hsg hs2 hsg2 hw hg
  rw [← hκd, ← hKd, ← hHd] at hna''
  rw [← hκd] at hw'' hg''
  have hstep1 := norm_straighteningStep_le_of_lt L (N := N') (b := 0) (a := β)
    (by rw [norm_zero]; exact straighteningRadius_pos _ L) hβr
  have h1 : (expField fun l ↦ ((0 : Form ι n (ι → ZMod (L * N'))) l : Matrix n n ℂ)) = 1 := by
    simpa using expField_zero_form_mul L (n := n) (N := N') 1
  rw [h1, norm_zero, mul_zero, add_zero, ← hHd] at hstep1
  refine ⟨hdom, hunit, a', w', hM, frame_next_base_le hL0 hH hθ hu0 (norm_nonneg _) hβ hu2 hstep1,
    frame_next_perturbation_le hL0 hκ hK hH hu₀ hτ₀ hθ (norm_nonneg _) (norm_nonneg _) ha hna hnβ
      hna'',
    fun y ↦ ?_, fun y ↦ ?_⟩
  · have h : sw + 2 * (κ * ‖a‖) ≤ sw + κ * (4 * τ₀) * θ := by
      have := mul_le_mul_of_nonneg_left hna hκ
      linarith
    exact ⟨(hw'' y).1.trans (hmono h), (hw'' y).2.trans (hmono h)⟩
  · have h : sg + κ * ‖β‖ ≤ sg + κ * (2 * u₀) * θ := by
      have := mul_le_mul_of_nonneg_left hnβ hκ
      linarith
    exact ⟨(hg'' y).1.trans (hmono h), (hg'' y).2.trans (hmono h)⟩

/-- **The induction in the factorization in the comb frame** (YM3 L38810–38815; `#n ≤ 3`), in the
form "`k` remaining steps from scale `θ`": for flat forms `β` (the base) and `a` (the
perturbation) on the level `m + k` with `‖β‖_∞ ≤ θ u`, `u ≤ u₀ e^c`, `‖a‖_∞ ≤ θ t`, `t ≤ τ₀ e^e`,
and gauges `w, g` within `e^{s_w} - 1`, `e^{s_g} - 1` of `1`, under the budgets
`2 u₀ + 2 τ₀ < r_st`, `c + 2 H_st u₀ L⁻¹ θ ∑_{j<k} L^j ≤ log 2`,
`e + E θ ∑_{j<k} L^j ≤ log 2` (`E = 4 κ_st u₀ + 2 K_st u₀/L + 2 H_st τ₀/L`),
`4 (s_g + 2 κ_st u₀ θ ∑_{j<k} L^j) ≤ r_st` and `4 (s_w + 4 κ_st τ₀ θ ∑_{j<k} L^j) ≤ r_st`: the
complex iterates of `(e^{ia} e^{iβ})^{w g}` are defined at every link of level `m` and
`𝓜^k((e^{ia} e^{iβ})^{w g}) = (e^{ia_k} e^{iβ_k})^{w_k g_k}`, with `β_k` the flat iterates
(`straightenedIterate` at the identity) and `g_k` the accumulated vertex gauge
(`straighteningGauge`) of `β`, `‖a_k‖_∞ ≤ θ L^k τ₀ e^{e + E θ ∑_{j<k} L^j}`,
`|w_k^{±1} - 1| ≤ e^{s_w + 4 κ_st τ₀ θ ∑_{j<k} L^j} - 1`,
`‖β_k‖_∞ ≤ θ L^k u₀ e^{c + 2 H_st u₀ L⁻¹ θ ∑_{j<k} L^j}` and
`|g_k^{±1} - 1| ≤ e^{s_g + 2 κ_st u₀ θ ∑_{j<k} L^j} - 1`; if `(e^{ia} e^{iβ})^{w g}` is unitary at
every link, so are its iterates at every link of level `m` (reality, L38819–38820). -/
theorem complexLevelAverage_frame (hn : Fintype.card n < 4) (N : ℕ) [NeZero N] (m : ℕ)
    {r H K κ u₀ τ₀ : ℝ} (hrd : r = straighteningRadius (Fintype.card ι) L)
    (hHd : H = straighteningRemainderConstant (Fintype.card ι) L)
    (hKd : K = straighteningKernelConstant (Fintype.card ι) L)
    (hκd : κ = straighteningKappa (Fintype.card ι) L) (hu₀ : 0 ≤ u₀) (hτ₀ : 0 ≤ τ₀)
    (hr : 2 * u₀ + 2 * τ₀ < r) :
    ∀ (k : ℕ) (θ u c t e sw sg : ℝ) (a β : Form ι n (ι → ZMod (towerSize L N (m + k))))
      (w g : (ι → ZMod (towerSize L N (m + k))) → (Matrix n n ℂ)ˣ),
    0 ≤ θ → θ * L ^ k ≤ 1 → 0 ≤ u → ‖β‖ ≤ θ * u → u ≤ u₀ * Real.exp c →
    c + 2 * H * u₀ / L * θ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ Real.log 2 →
    0 ≤ t → ‖a‖ ≤ θ * t → t ≤ τ₀ * Real.exp e →
    e + (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ * ∑ j ∈ range k, (L : ℝ) ^ j ≤
      Real.log 2 →
    0 ≤ sw → 0 ≤ sg →
    (∀ y, ‖(w y : Matrix n n ℂ) - 1‖ ≤ Real.exp sw - 1 ∧
      ‖(↑(w y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sw - 1) →
    (∀ y, ‖(g y : Matrix n n ℂ) - 1‖ ≤ Real.exp sg - 1 ∧
      ‖(↑(g y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sg - 1) →
    4 * (sg + κ * (2 * u₀) * θ * ∑ j ∈ range k, (L : ℝ) ^ j) ≤ r →
    4 * (sw + κ * (4 * τ₀) * θ * ∑ j ∈ range k, (L : ℝ) ^ j) ≤ r →
    (∀ c₀, complexLevelAverageDefined (Matrix n n ℂ) L N m k
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (w * g)
        (expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (β l : Matrix n n ℂ))) c₀) ∧
    ((∀ l, ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (w * g)
        (expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (β l : Matrix n n ℂ)) l :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) →
      ∀ c₀, ((complexLevelAverage L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (w * g) (expField (fun l ↦ (a l : Matrix n n ℂ)) *
          expField fun l ↦ (β l : Matrix n n ℂ))) c₀ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
            unitary (Matrix n n ℂ)) ∧
    ∃ (a' : Form ι n (ι → ZMod (towerSize L N m)))
      (w' : (ι → ZMod (towerSize L N m)) → (Matrix n n ℂ)ˣ),
      complexLevelAverage L N m k (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (w * g)
          (expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (β l : Matrix n n ℂ))) =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (w' * straighteningGauge L N m k β g)
          (expField (fun l ↦ (a' l : Matrix n n ℂ)) *
            expField fun l ↦ (straightenedIterate L N m k 1 β l : Matrix n n ℂ)) ∧
      ‖a'‖ ≤ θ * L ^ k * (τ₀ * Real.exp (e + (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) *
        θ * ∑ j ∈ range k, (L : ℝ) ^ j)) ∧
      (∀ y, ‖(w' y : Matrix n n ℂ) - 1‖ ≤
          Real.exp (sw + κ * (4 * τ₀) * θ * ∑ j ∈ range k, (L : ℝ) ^ j) - 1 ∧
        ‖(↑(w' y)⁻¹ : Matrix n n ℂ) - 1‖ ≤
          Real.exp (sw + κ * (4 * τ₀) * θ * ∑ j ∈ range k, (L : ℝ) ^ j) - 1) ∧
      ‖straightenedIterate L N m k 1 β‖ ≤
        θ * L ^ k * (u₀ * Real.exp (c + 2 * H * u₀ / L * θ * ∑ j ∈ range k, (L : ℝ) ^ j)) ∧
      ∀ y, ‖(straighteningGauge L N m k β g y : Matrix n n ℂ) - 1‖ ≤
          Real.exp (sg + κ * (2 * u₀) * θ * ∑ j ∈ range k, (L : ℝ) ^ j) - 1 ∧
        ‖(↑(straighteningGauge L N m k β g y)⁻¹ : Matrix n n ℂ) - 1‖ ≤
          Real.exp (sg + κ * (2 * u₀) * θ * ∑ j ∈ range k, (L : ℝ) ^ j) - 1
  | 0, θ, u, c, t, e, sw, sg, a, β, w, g, hθ, _, _, hβ, hu, _, _, ha, ht, _, _, _, hw, hg, _,
      _ => by
    refine ⟨fun _ ↦ trivial, fun hU c₀ ↦ hU c₀, a, w, rfl, ?_, fun y ↦ ?_, ?_, fun y ↦ ?_⟩
    · simp only [pow_zero, mul_one, range_zero, sum_empty, mul_zero, add_zero]
      exact ha.trans (mul_le_mul_of_nonneg_left ht hθ)
    · simp only [range_zero, sum_empty, mul_zero, add_zero]
      exact hw y
    · simp only [pow_zero, mul_one, range_zero, sum_empty, mul_zero, add_zero]
      exact hβ.trans (mul_le_mul_of_nonneg_left hu hθ)
    · simp only [range_zero, sum_empty, mul_zero, add_zero]
      exact hg y
  | k + 1, θ, u, c, t, e, sw, sg, a, β, w, g, hθ, hθk, hu0, hβ, hu, hc, ht0, ha, ht, he, hsw,
      hsg, hw, hg, hbg, hbw => by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    have hθ1 : θ ≤ 1 := by
      have : (1 : ℝ) ≤ (L : ℝ) ^ (k + 1) := one_le_pow₀ hL1
      nlinarith
    have hκ : 0 ≤ κ := by rw [hκd]; exact inv_nonneg.2 (straighteningRadius_pos _ L).le
    have hsum0 : 0 ≤ ∑ j ∈ range (k + 1), (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
    have hsplit : ∑ j ∈ range (k + 1), (L : ℝ) ^ j = 1 + L * ∑ j ∈ range k, (L : ℝ) ^ j := by
      rw [sum_range_succ', pow_zero, mul_sum, add_comm]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ, mul_comm]
    obtain ⟨hdom, hunit, a'', w'', hM, hβ', hna'', hw'', hg''⟩ := frameStep_next L hn
      (N' := towerSize L N (m + k)) hrd hHd hKd hκd hu₀ hτ₀ hr hsum0 hθ hθ1 hu0 hβ hu hc ha
      ht he hsw hsg hw hg hbg hbw
    -- the budgets of the remaining steps
    have hc' : c + 2 * H * u₀ / L * θ + 2 * H * u₀ / L * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j =
        c + 2 * H * u₀ / L * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have he' : e + (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ +
        (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j =
          e + (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ *
            ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have hsg' : sg + κ * (2 * u₀) * θ + κ * (2 * u₀) * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j =
        sg + κ * (2 * u₀) * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have hsw' : sw + κ * (4 * τ₀) * θ + κ * (4 * τ₀) * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j =
        sw + κ * (4 * τ₀) * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have hθL : L * θ * (L : ℝ) ^ k = θ * L ^ (k + 1) := by ring
    -- the remaining steps
    obtain ⟨hdef, hunitk, a', w', hid, hna', hw', hβk, hgk⟩ := complexLevelAverage_frame hn N m
      hrd hHd hKd hκd hu₀ hτ₀ hr k (L * θ) (u * Real.exp (2 * H * u₀ / L * θ))
      (c + 2 * H * u₀ / L * θ)
      (t * Real.exp ((4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ))
      (e + (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ)
      (sw + κ * (4 * τ₀) * θ) (sg + κ * (2 * u₀) * θ) a''
      (straighteningStep L (towerSize L N (m + k)) 1 β) w''
      (fun y ↦ g (torusBlockCenter L (towerSize L N (m + k)) y) *
        straighteningVertex L (towerSize L N (m + k)) 1 β y)
      (mul_nonneg (Nat.cast_nonneg L) hθ) (hθL.trans_le hθk)
      (mul_nonneg hu0 (Real.exp_pos _).le) hβ'
      (by rw [Real.exp_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
      (by rw [hc']; exact hc) (mul_nonneg ht0 (Real.exp_pos _).le) hna''
      (by rw [Real.exp_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)
      (by rw [he']; exact he)
      (add_nonneg hsw (mul_nonneg (mul_nonneg hκ (by positivity)) hθ))
      (add_nonneg hsg (mul_nonneg (mul_nonneg hκ (by positivity)) hθ)) hw'' hg''
      (by rw [hsg']; exact hbg) (by rw [hsw']; exact hbw)
    rw [hθL, he'] at hna'
    rw [hsw'] at hw'
    rw [hθL, hc'] at hβk
    rw [hsg'] at hgk
    have hsi : straightenedIterate L N m (k + 1) 1 β =
        straightenedIterate L N m k 1 (straighteningStep L (towerSize L N (m + k)) 1 β) := by
      change straightenedIterate L N m k (complexBlockAverage L (towerSize L N (m + k)) 1)
        (straighteningStep L (towerSize L N (m + k)) 1 β) = _
      rw [complexBlockAverage_one_eq]
    simp only [straighteningGauge_succ_one]
    refine ⟨fun c₀ ↦ (complexLevelAverageDefined_succ _ _ _ _).2 ⟨fun l _ ↦ hdom l,
      (congrArg (fun U ↦ complexLevelAverageDefined (Matrix n n ℂ) L N m k U c₀) hM).mpr
        (hdef c₀)⟩, fun hU c₀ ↦ ?_, a', w', ?_, hna', hw', ?_, hgk⟩
    · have h1 := hunit hU
      rw [hM] at h1
      rw [complexLevelAverage_succ]
      exact (congrArg (fun F : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι →
        (Matrix n n ℂ)ˣ ↦ ((complexLevelAverage L N m k F c₀ : (Matrix n n ℂ)ˣ) :
          Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) hM).mpr (hunitk h1 c₀)
    · rw [complexLevelAverage_succ]
      refine (congrArg (complexLevelAverage L N m k) hM).trans (hid.trans ?_)
      rw [hsi]
    · rw [hsi]
      exact hβk

/-- **One step of the covariance under a further gauge near the identity** (YM3 L38806–38812;
the step of `complexLevelAverage_gaugeTransform_frame`): under the hypotheses of `frameStep_next`,
for a gauge `v` within `e^{s_v} - 1` of `1` with `4 (s_v + s_w + 4 κ_st τ₀ θ σ) ≤ r_st`,
`𝓜(F^v) = (𝓜 F)^{v'}`, `F = (e^{ia} e^{iβ})^{w g}`, `v'(y) = v(y_c)` the gauge at the block centres
(`complexBlockAverage_gaugeTransform_of_norm_sub_one_le` at the gauges `v w g` and `w g`). -/
theorem complexBlockAverage_gaugeTransform_frame {N' : ℕ} [NeZero N']
    {r H K κ u₀ τ₀ : ℝ} (hrd : r = straighteningRadius (Fintype.card ι) L)
    (hHd : H = straighteningRemainderConstant (Fintype.card ι) L)
    (hKd : K = straighteningKernelConstant (Fintype.card ι) L)
    (hκd : κ = straighteningKappa (Fintype.card ι) L) (hu₀ : 0 ≤ u₀) (hτ₀ : 0 ≤ τ₀)
    (hr : 2 * u₀ + 2 * τ₀ < r) {θ u c t e sw sg sv σ : ℝ} (hσ : 0 ≤ σ)
    {a β : Form ι n (ι → ZMod (L * N'))} {w g v : (ι → ZMod (L * N')) → (Matrix n n ℂ)ˣ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hβ : ‖β‖ ≤ θ * u) (hu : u ≤ u₀ * Real.exp c)
    (hc : c + 2 * H * u₀ / L * θ * σ ≤ Real.log 2) (ha : ‖a‖ ≤ θ * t)
    (ht : t ≤ τ₀ * Real.exp e)
    (he : e + (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ * σ ≤ Real.log 2)
    (hsw : 0 ≤ sw) (hsg : 0 ≤ sg) (hsv : 0 ≤ sv)
    (hw : ∀ y, ‖(w y : Matrix n n ℂ) - 1‖ ≤ Real.exp sw - 1 ∧
      ‖(↑(w y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sw - 1)
    (hg : ∀ y, ‖(g y : Matrix n n ℂ) - 1‖ ≤ Real.exp sg - 1 ∧
      ‖(↑(g y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sg - 1)
    (hv : ∀ y, ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp sv - 1 ∧
      ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sv - 1)
    (hbg : 4 * (sg + κ * (2 * u₀) * θ * σ) ≤ r)
    (hbv : 4 * (sv + sw + κ * (4 * τ₀) * θ * σ) ≤ r) :
    complexBlockAverage L N' (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (w * g) (expField (fun l ↦ (a l : Matrix n n ℂ)) *
            expField fun l ↦ (β l : Matrix n n ℂ)))) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun y ↦ v (torusBlockCenter L N' y))
        (complexBlockAverage L N' (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (w * g) (expField (fun l ↦ (a l : Matrix n n ℂ)) *
            expField fun l ↦ (β l : Matrix n n ℂ)))) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hκ : 0 ≤ κ := by rw [hκd]; exact inv_nonneg.2 (straighteningRadius_pos _ L).le
  have hH : 0 ≤ H := by rw [hHd]; unfold straighteningRemainderConstant; positivity
  have hK : 0 ≤ K := by rw [hKd]; unfold straighteningKernelConstant; positivity
  have hrr : r ≤ averageLogRadius (Fintype.card ι) L :=
    hrd ▸ (straighteningRadius_le_min _ L).1
  -- the current norms
  have hexpc : Real.exp c ≤ 2 := by
    have h1 : 0 ≤ 2 * H * u₀ / L * θ * σ := by positivity
    have := Real.exp_le_exp.2 (show c ≤ Real.log 2 by linarith)
    rwa [Real.exp_log two_pos] at this
  have hexpe : Real.exp e ≤ 2 := by
    have h1 : 0 ≤ (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ *
        σ := by positivity
    have := Real.exp_le_exp.2 (show e ≤ Real.log 2 by linarith)
    rwa [Real.exp_log two_pos] at this
  have hu2 : u ≤ 2 * u₀ := hu.trans (by nlinarith [Real.exp_pos c])
  have ht2 : t ≤ 2 * τ₀ := ht.trans (by nlinarith [Real.exp_pos e])
  have hnβ : ‖β‖ ≤ 2 * u₀ :=
    (hβ.trans (mul_le_mul_of_nonneg_left hu2 hθ)).trans (mul_le_of_le_one_left (by positivity) hθ1)
  have hna : ‖a‖ ≤ 2 * τ₀ :=
    (ha.trans (mul_le_mul_of_nonneg_left ht2 hθ)).trans (mul_le_of_le_one_left (by positivity) hθ1)
  have haβ : ‖a‖ + ‖β‖ ≤ averageLogRadius (Fintype.card ι) L := by linarith
  have hsg4 : 4 * sg ≤ r := by
    have : 0 ≤ κ * (2 * u₀) * θ * σ := by positivity
    linarith
  have hτθ : 0 ≤ κ * (4 * τ₀) * θ * σ := by positivity
  have hs2 : 2 * (sv + (sw + sg)) ≤ averageLogRadius (Fintype.card ι) L := by linarith
  have hs2' : 2 * (sw + sg) ≤ averageLogRadius (Fintype.card ι) L := by linarith
  -- one step
  have hX := norm_expField_mul_expField_sub_one_le (n := n)
    (a := fun l ↦ (a l : Matrix n n ℂ)) (b := fun l ↦ (β l : Matrix n n ℂ))
    (fun l ↦ norm_le_pi_norm a l) (fun l ↦ norm_le_pi_norm β l)
  have hcov (s' : ℝ) (G : (ι → ZMod (L * N')) → (Matrix n n ℂ)ˣ)
      (hs' : 0 ≤ s') (h2s : 2 * s' ≤ averageLogRadius (Fintype.card ι) L)
      (hG : ∀ y, ‖(G y : Matrix n n ℂ) - 1‖ ≤ Real.exp s' - 1 ∧
        ‖(↑(G y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s' - 1) :
      complexBlockAverage L N' (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) G (expField (fun l ↦ (a l : Matrix n n ℂ)) *
          expField fun l ↦ (β l : Matrix n n ℂ))) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun y ↦ G (torusBlockCenter L N' y))
        (complexBlockAverage L N'
          (expField (fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦ (β l : Matrix n n ℂ))) :=
    funext fun c' ↦ (complexBlockAverage_gaugeTransform_of_norm_sub_one_le L
      (N' := N') (add_nonneg (norm_nonneg a) (norm_nonneg β)) haβ hs' h2s
      hX hG c').2.1
  have hvwg : ∀ y, ‖(((v * (w * g)) y : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
      Real.exp (sv + (sw + sg)) - 1 ∧
      ‖(↑((v * (w * g)) y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp (sv + (sw + sg)) - 1 :=
    fun y ↦ norm_units_mul_sub_one_le_exp (hv y) (norm_units_mul_sub_one_le_exp (hw y) (hg y))
  have hwg : ∀ y, ‖(((w * g) y : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
      Real.exp (sw + sg) - 1 ∧ ‖(↑((w * g) y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp (sw + sg) - 1 :=
    fun y ↦ norm_units_mul_sub_one_le_exp (hw y) (hg y)
  have h1 := hcov _ (v * (w * g)) (add_nonneg hsv (add_nonneg hsw hsg)) hs2 hvwg
  have h2 := hcov _ (w * g) (add_nonneg hsw hsg) hs2' hwg
  refine (congrArg (complexBlockAverage L N')
    (gaugeTransform_mul _ _ _ _ _).symm).trans (h1.trans ?_)
  refine (gaugeTransform_mul _ _ (fun y ↦ v (torusBlockCenter L N' y))
    (fun y ↦ (w * g) (torusBlockCenter L N' y)) _).trans ?_
  exact congrArg (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
    (fun y ↦ v (torusBlockCenter L N' y))) h2.symm

/-- **The complex iterates are covariant under a further complex gauge near the identity** (YM3
L38806–38812: "The accumulated factors `v_i` are sufficiently close to the identity that their
conjugations preserve the strict logarithm domains. On these domains, the series logarithm
commutes with conjugation"; I-3-55 for complex gauges at every step of `𝓜^k`; `#n ≤ 3`): under the
hypotheses of `complexLevelAverage_frame`, for a gauge `v` within `e^{s_v} - 1` of `1` with
`4 (s_v + s_w + 4 κ_st τ₀ θ ∑_{j<k} L^j) ≤ r_st`, at every link `c₀` of level `m`,
`𝓜^k(F^v)(c₀) = v(x₋) 𝓜^k(F)(c₀) v(x₊)⁻¹`, `F = (e^{ia} e^{iβ})^{w g}`, `x_±` the iterated block
centres of the end points of `c₀` (`levelEmbedN`). Each step is
`complexBlockAverage_gaugeTransform_of_norm_sub_one_le` at the gauges `v w g` and `w g`; the next
field is `frameStep_next`. -/
theorem complexLevelAverage_gaugeTransform_frame (hn : Fintype.card n < 4) (N : ℕ) [NeZero N]
    (m : ℕ) {r H K κ u₀ τ₀ : ℝ} (hrd : r = straighteningRadius (Fintype.card ι) L)
    (hHd : H = straighteningRemainderConstant (Fintype.card ι) L)
    (hKd : K = straighteningKernelConstant (Fintype.card ι) L)
    (hκd : κ = straighteningKappa (Fintype.card ι) L) (hu₀ : 0 ≤ u₀) (hτ₀ : 0 ≤ τ₀)
    (hr : 2 * u₀ + 2 * τ₀ < r) :
    ∀ (k : ℕ) (θ u c t e sw sg sv : ℝ) (a β : Form ι n (ι → ZMod (towerSize L N (m + k))))
      (w g v : (ι → ZMod (towerSize L N (m + k))) → (Matrix n n ℂ)ˣ),
    0 ≤ θ → θ * L ^ k ≤ 1 → 0 ≤ u → ‖β‖ ≤ θ * u → u ≤ u₀ * Real.exp c →
    c + 2 * H * u₀ / L * θ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ Real.log 2 →
    0 ≤ t → ‖a‖ ≤ θ * t → t ≤ τ₀ * Real.exp e →
    e + (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ * ∑ j ∈ range k, (L : ℝ) ^ j ≤
      Real.log 2 →
    0 ≤ sw → 0 ≤ sg → 0 ≤ sv →
    (∀ y, ‖(w y : Matrix n n ℂ) - 1‖ ≤ Real.exp sw - 1 ∧
      ‖(↑(w y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sw - 1) →
    (∀ y, ‖(g y : Matrix n n ℂ) - 1‖ ≤ Real.exp sg - 1 ∧
      ‖(↑(g y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sg - 1) →
    (∀ y, ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp sv - 1 ∧
      ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp sv - 1) →
    4 * (sg + κ * (2 * u₀) * θ * ∑ j ∈ range k, (L : ℝ) ^ j) ≤ r →
    4 * (sv + sw + κ * (4 * τ₀) * θ * ∑ j ∈ range k, (L : ℝ) ^ j) ≤ r →
    ∀ c₀, complexLevelAverage L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (w * g) (expField (fun l ↦ (a l : Matrix n n ℂ)) *
            expField fun l ↦ (β l : Matrix n n ℂ)))) c₀ =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun y ↦ v (levelEmbedN L N (m + k) m y)) (complexLevelAverage L N m k
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (w * g)
            (expField (fun l ↦ (a l : Matrix n n ℂ)) *
              expField fun l ↦ (β l : Matrix n n ℂ)))) c₀
  | 0, θ, u, c, t, e, sw, sg, sv, a, β, w, g, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, c₀ => by
    have h0 (y : ι → ZMod (towerSize L N m)) : levelEmbedN L N (m + 0) m y = y :=
      levelEmbedN_self y
    simp only [complexLevelAverage_zero, gaugeTransform_apply, h0]
  | k + 1, θ, u, c, t, e, sw, sg, sv, a, β, w, g, v, hθ, hθk, hu0, hβ, hu, hc, ht0, ha, ht, he,
      hsw, hsg, hsv, hw, hg, hv, hbg, hbv, c₀ => by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    have hθ1 : θ ≤ 1 := by
      have : (1 : ℝ) ≤ (L : ℝ) ^ (k + 1) := one_le_pow₀ hL1
      nlinarith
    have hκ : 0 ≤ κ := by rw [hκd]; exact inv_nonneg.2 (straighteningRadius_pos _ L).le
    have hsum0 : 0 ≤ ∑ j ∈ range (k + 1), (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
    have hsplit : ∑ j ∈ range (k + 1), (L : ℝ) ^ j = 1 + L * ∑ j ∈ range k, (L : ℝ) ^ j := by
      rw [sum_range_succ', pow_zero, mul_sum, add_comm]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ, mul_comm]
    have hτθ : 0 ≤ κ * (4 * τ₀) * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by positivity
    have hbw : 4 * (sw + κ * (4 * τ₀) * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j) ≤ r := by
      linarith
    obtain ⟨-, -, a'', w'', hM, hβ', hna'', hw'', hg''⟩ := frameStep_next L hn
      (N' := towerSize L N (m + k)) hrd hHd hKd hκd hu₀ hτ₀ hr hsum0 hθ hθ1 hu0 hβ hu hc ha
      ht he hsw hsg hw hg hbg hbw
    have hstep := complexBlockAverage_gaugeTransform_frame L (N' := towerSize L N (m + k)) hrd hHd
      hKd hκd hu₀ hτ₀ hr hsum0 hθ hθ1 hβ hu hc ha ht he hsw hsg hsv hw hg hv hbg hbv
    -- the budgets of the remaining steps
    have hc' : c + 2 * H * u₀ / L * θ + 2 * H * u₀ / L * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j =
        c + 2 * H * u₀ / L * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have he' : e + (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ +
        (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j =
          e + (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ *
            ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have hsg' : sg + κ * (2 * u₀) * θ + κ * (2 * u₀) * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j =
        sg + κ * (2 * u₀) * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have hsw' : sw + κ * (4 * τ₀) * θ + κ * (4 * τ₀) * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j =
        sw + κ * (4 * τ₀) * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have hθL : L * θ * (L : ℝ) ^ k = θ * L ^ (k + 1) := by ring
    have hbv' : 4 * (sv + (sw + κ * (4 * τ₀) * θ) +
        κ * (4 * τ₀) * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j) ≤ r := by
      linarith [hsw', hbv]
    -- the remaining steps
    have ih := complexLevelAverage_gaugeTransform_frame hn N m hrd hHd hKd hκd hu₀ hτ₀ hr k
      (L * θ) (u * Real.exp (2 * H * u₀ / L * θ)) (c + 2 * H * u₀ / L * θ)
      (t * Real.exp ((4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ))
      (e + (4 * κ * u₀ + 2 * K * u₀ / L + 2 * H * τ₀ / L) * θ)
      (sw + κ * (4 * τ₀) * θ) (sg + κ * (2 * u₀) * θ) sv a''
      (straighteningStep L (towerSize L N (m + k)) 1 β) w''
      (fun y ↦ g (torusBlockCenter L (towerSize L N (m + k)) y) *
        straighteningVertex L (towerSize L N (m + k)) 1 β y)
      (fun y ↦ v (torusBlockCenter L (towerSize L N (m + k)) y))
      (mul_nonneg (Nat.cast_nonneg L) hθ) (hθL.trans_le hθk)
      (mul_nonneg hu0 (Real.exp_pos _).le) hβ'
      (by rw [Real.exp_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
      (by rw [hc']; exact hc) (mul_nonneg ht0 (Real.exp_pos _).le) hna''
      (by rw [Real.exp_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le)
      (by rw [he']; exact he)
      (add_nonneg hsw (mul_nonneg (mul_nonneg hκ (by positivity)) hθ))
      (add_nonneg hsg (mul_nonneg (mul_nonneg hκ (by positivity)) hθ)) hsv hw'' hg''
      (fun y ↦ hv _) (by rw [hsg']; exact hbg) hbv' c₀
    have hF : complexLevelAverage L N m (k + 1) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (w * g) (expField (fun l ↦ (a l : Matrix n n ℂ)) *
          expField fun l ↦ (β l : Matrix n n ℂ))) =
        complexLevelAverage L N m k (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (w'' * fun y ↦
            g (torusBlockCenter L (towerSize L N (m + k)) y) *
              straighteningVertex L (towerSize L N (m + k)) 1 β y)
          (expField (fun l ↦ (a'' l : Matrix n n ℂ)) * expField fun l ↦
            (straighteningStep L (towerSize L N (m + k)) 1 β l : Matrix n n ℂ))) :=
      congrArg (complexLevelAverage L N m k) hM
    have hFv := congrArg (fun F ↦ complexLevelAverage L N m k F c₀) (hstep.trans
      (congrArg (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun y ↦ v (torusBlockCenter L (towerSize L N (m + k)) y))) hM))
    refine hFv.trans (ih.trans ?_)
    rw [← hF]
    simp only [gaugeTransform_apply, levelEmbedN_add_succ]

end Tower

end LatticeGauge.LargeField
