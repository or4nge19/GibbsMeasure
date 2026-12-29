/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPairKernel
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtDerivative

/-!
# The one-step bounds (139) and (148) at a background with the plaquette bound (109)

AT A BACKGROUND WITH THE PLAQUETTE BOUND (109) ON THE DOUBLE BLOCK: the hypothesis of the one-step
bounds that CMP 98 Proposition 5 uses at the averaged backgrounds `V₀ = Ū₀ʲ` (T. Bałaban, CMP 98
(1985) 17, (109) PDF p. 34, (121) PDF p. 36, (148) PDF p. 40). The background `V₀` is any unitary
field whose plaquettes with all corners in `B(c₋) ∪ B(c₊)` are within `α` of `1` — no
link-smallness, no logarithm of the background. This is one step of the print's route to (157);
it is not (149)–(157) (the induction over the composite at the level backgrounds is not here).

The chart is the print's (121), `Q(V₀, z, c) = -i log (V̿₁)_c` with `V₁ = e^{iz}`, at the step of
CMP 109 (0.4) (`stepNewAverageUnits contourFamily L`), written inline:
`-i localLog (S(V₀, e^{iz} V₀)_c S(V₀, V₀)_c⁻¹)`.

* `exists_stepNewAverageUnits_pairChart_eq_conj_of_plaquette_le` — THE TRANSPORT: the comb gauge `h`
  of the double block (`exp_argSelfAdjoint_gaugeTransform_combGauge_of_mem_doubleBlockLinks`) makes
  `V₀^h = e^{iY}` there with `‖Y‖ ≤ (π / 2) (d - 1) (2 L - 1) α`, and on a ball of fields
  `Q(V₀, z, c) = h(c₋′)⁻¹ Q(e^{iY}, z^h, c) h(c₋′)`, `z^h(l) = h(l₋) z(l) h(l₋)⁻¹`: the covariance
  of the step (`stepNewAverageUnits_pairChart_gaugeTransform`) at the link-small side, then the
  locality of the step (`stepNewAverageUnits_contourFamily_congr_doubleBlockLinks`).
* `exists_norm_fderiv_stepNewAverageUnits_pairChart_sub_fderiv_zero_apply_le_of_plaquette_le` —
  (148) at such a background: `‖(D_z − D_0) δ‖ ≤ C ‖z‖ ∑_{b ⊂ B(c₋) ∪ B(c₊)} ‖δ_b‖`.
* `exists_norm_fderiv_stepNewAverageUnits_pairChart_apply_le_of_plaquette_le` — (139)–(140) in
  summed form at such a background, for the derivative of the chart at `0`.
-/

@[expose] public section

open Complex Metric NormedSpace
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The chart of one step at a background with the plaquette bound (109) is conjugate to the
chart at a link-small background** (CMP 98 §D: (109), PDF p. 34; (121), PDF p. 36; the covariance
of the step and its locality, §D first paragraph; the axial gauge of Sect. B as a device inside
ONE step, PDF p. 24, here the comb gauge of the double block). WEAKER THAN THE PRINT, said first:
`α` small through `(π / 2) (d - 1) (2 L - 1) α ≤ r₀`, `r₀` depending on `d`, `L` and the algebra;
the step is the carrier's reading of the new average (the root average CMP 109 (0.4) with the mean
over its contour family, where CMP 98 has (15) and one contour per block point). For every `L`
there is `r₀ > 0` such that for every coarse side `M ≥ 4`, coarse link `c`, unitary background
`V₀` and `α ≥ 0` with that smallness, if every plaquette of `V₀` with all corners in
`B(c₋) ∪ B(c₊)` is within `α` of `1`, then there are a gauge `h` and a Hermitian field `Y` with
`‖Y‖ ≤ (π / 2) (d - 1) (2 L - 1) α` and `e^{iY} = V₀^h` on the double block such that for every
field `z` with `‖z‖ < r₀`
`Q(V₀, z, c) = h(c₋′)⁻¹ Q(e^{iY}, z^h, c) h(c₋′)`, `c₋′` the centre of the block of `c₋` and
`z^h(l) = h(l₋) z(l) h(l₋)⁻¹`. -/
theorem exists_stepNewAverageUnits_pairChart_eq_conj_of_plaquette_le (L : ℕ) [NeZero L] :
    ∃ r₀ > 0, ∀ (M : ℕ) [NeZero M], 4 ≤ M → ∀ (c : LatticeLink (ι → ZMod M) ι)
      (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (α : ℝ), 0 ≤ α →
      π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ≤ r₀ →
      (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
          torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
      ∃ (h : (ι → ZMod (L * M)) → unitary A) (Y : LatticeLink (ι → ZMod (L * M)) ι → A),
        fieldStar Y = Y ∧ ‖Y‖ ≤ π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ∧
        (∀ l ∈ LargeField.doubleBlockLinks L M c, exp (I • Y l) =
          ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V₀ l :
            unitary A) : A)) ∧
        ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r₀,
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (expField z * (Unitary.toUnits ∘ V₀)) c *
            (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
              (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)) =
          ((star (h (torusBlockCenter L M c.site)) : unitary A) : A) *
            -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
                (expField (fun l ↦ (h l.site : A) * z l * ((star (h l.site) : unitary A) : A)) *
                  expField Y) c *
              (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) :
                A)) *
            (h (torusBlockCenter L M c.site) : A) := by
  obtain ⟨ρc, hρc, _C, -, hconj⟩ := exists_localLog_conj A
  obtain ⟨ρL, hρL, -, hlogL⟩ := exists_ball_localLog A
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min ρc ρL := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ lt_min hρc hρL
  have hρc' : ρ ≤ ρc := hρ ▸ min_le_left _ _
  have hρL' : ρ ≤ ρL := hρ ▸ min_le_right _ _
  have hlog : ∀ a : A, ‖a - 1‖ < ρ → ‖localLog ℂ A a‖ ≤ 2 / ρ * ‖a - 1‖ := fun a ha ↦
    ((hlogL a (ha.trans_le hρL')).2).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) hρ0 hρL') (norm_nonneg _))
  have hcov : ∀ a : A, ‖a - 1‖ < ρ → ∀ u : Aˣ, ‖(u : A)‖ * ‖((u⁻¹ : Aˣ) : A)‖ * ‖a - 1‖ < ρ →
      localLog ℂ A (u * a * ((u⁻¹ : Aˣ) : A)) = u * localLog ℂ A a * ((u⁻¹ : Aˣ) : A) :=
    fun a ha u hu ↦ (hconj a (ha.trans_le hρc')).2.2 u (hu.trans_le hρc')
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = 2 * (Fintype.card ι + 1) * L + 2 * (Fintype.card ι * L) + L :=
    ⟨_, rfl⟩
  obtain ⟨r₁, hr₁, hfr₁⟩ := exists_pos_lt_of_continuous
    (f := fun s : ℝ ↦ Real.exp (2 / ρ * ((1 + (Real.exp s * Real.exp s - 1)) ^ D - 1)) ^ 4 *
      (1 + ((1 + (Real.exp s * Real.exp s - 1)) ^ D - 1)) ^ 2 - 1)
    (by fun_prop) (by simp) (half_pos hρ0)
  refine ⟨min r₁ 1, lt_min hr₁ one_pos, fun M _ hM4 c V₀ α hα hsmall hplaq ↦ ?_⟩
  classical
  obtain ⟨ρα, hρα⟩ : ∃ ρα : ℝ, ρα = π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) :=
    ⟨_, rfl⟩
  have hKα : 0 ≤ (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) * α :=
    mul_nonneg (Nat.cast_nonneg _) hα
  have hρα0 : 0 ≤ ρα := by
    rw [hρα]
    exact mul_nonneg (by positivity) hKα
  have hρα1 : ρα ≤ min r₁ 1 := hρα ▸ hsmall
  have h2 : (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) * α < 2 := by
    have h1 : π / 2 * ((((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) * α) ≤ 1 :=
      hsmall.trans (min_le_right _ _)
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.2 Real.pi_gt_three.le) hKα]
  have ho : (Finset.univ : Finset ι).toList.Nodup := Finset.nodup_toList _
  have ho' : ∀ μ, μ ∈ (Finset.univ : Finset ι).toList :=
    fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)
  have hc := fun (b : LatticeLink (ι → ZMod (L * M)) ι)
      (hb : b ∈ LargeField.doubleBlockLinks L M c) ↦
    exp_argSelfAdjoint_gaugeTransform_combGauge_of_mem_doubleBlockLinks hM4 ho ho' V₀ c hα hplaq
      h2 hb
  generalize combGauge (Finset.univ : Finset ι).toList
    (ZMod.torusCast (L * M) fun κ ↦ (L : ℤ) * (c.site κ).val) V₀ = h at hc
  obtain ⟨Y, hY⟩ : ∃ Y : LatticeLink (ι → ZMod (L * M)) ι → A, ∀ l, Y l =
      if l ∈ LargeField.doubleBlockLinks L M c then
        (Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) h V₀ l) : A) else 0 :=
    ⟨fun l ↦ if l ∈ LargeField.doubleBlockLinks L M c then
      (Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) h V₀ l) : A) else 0, fun l ↦ rfl⟩
  have hYn : ‖Y‖ ≤ ρα := (pi_norm_le_iff_of_nonneg hρα0).2 fun l ↦ by
    by_cases hl : l ∈ LargeField.doubleBlockLinks L M c
    · rw [hY l, ite_eq_left hl, hρα]
      exact (hc l hl).2
    · rw [hY l, ite_eq_right hl, norm_zero]
      exact hρα0
  have hYs : fieldStar Y = Y := funext fun l ↦ by
    rw [fieldStar_apply, hY l]
    split_ifs
    · exact selfAdjoint.mem_iff.1 (Unitary.argSelfAdjoint _).2
    · exact star_zero A
  have hYdb : ∀ l ∈ LargeField.doubleBlockLinks L M c, exp (I • Y l) =
      ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V₀ l :
        unitary A) : A) :=
    fun l hl ↦ by
      rw [hY l, ite_eq_left hl]
      exact (hc l hl).1
  refine ⟨h, Y, hYs, hρα ▸ hYn, hYdb, fun z hz ↦ ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : (ι → ZMod (L * M)) → Aˣ, u = fun x ↦ (Unitary.toUnits (h x))⁻¹ :=
    ⟨_, rfl⟩
  have hu1 : ∀ V : unitary A, ‖(V : A)‖ ≤ 1 := fun V ↦ by
    by_cases hA : Nontrivial A
    · exact (CStarRing.norm_coe_unitary V).le
    · have hs : Subsingleton A := not_nontrivial_iff_subsingleton.1 hA
      rw [Subsingleton.elim (V : A) 0, norm_zero]
      exact zero_le_one
  have hucoe : ∀ x, (u x : A) = ((star (h x) : unitary A) : A) := fun x ↦ by
    rw [hu, Unitary.val_inv_toUnits_apply, ← Unitary.star_eq_inv]
  have hucoe' : ∀ x, (((u x)⁻¹ : Aˣ) : A) = (h x : A) := fun x ↦ by
    rw [hu, inv_inv, Unitary.val_toUnits_apply]
  have huu : ∀ x, ‖(u x : A)‖ * ‖(((u x)⁻¹ : Aˣ) : A)‖ ≤ 1 := fun x ↦ by
    rw [hucoe, hucoe']
    exact (mul_le_mul (hu1 _) (hu1 _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  obtain ⟨Tz, hTz⟩ : ∃ Tz : LatticeLink (ι → ZMod (L * M)) ι → A,
      Tz = fun l ↦ (h l.site : A) * z l * ((star (h l.site) : unitary A) : A) := ⟨_, rfl⟩
  have hnTz : ∀ l, ‖Tz l‖ = ‖z l‖ := fun l ↦ by
    rw [hTz, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hr1 : min r₁ 1 ≤ r₁ := min_le_left _ _
  have hY' : ∀ l, ‖Y l‖ ≤ r₁ := fun l ↦ ((norm_le_pi_norm Y l).trans hYn).trans (hρα1.trans hr1)
  have hz' : ∀ l, ‖Tz l‖ ≤ r₁ := fun l ↦ by
    rw [hnTz l]
    exact ((norm_le_pi_norm z l).trans (mem_ball_zero_iff.1 hz).le).trans hr1
  have hδ : 0 ≤ Real.exp r₁ * Real.exp r₁ - 1 := by
    have h1 : 1 ≤ Real.exp r₁ := Real.one_le_exp hr₁.le
    nlinarith
  have hlinks := norm_coe_expField_pair_sub_one_le hY' hz'
  obtain ⟨hl1, hl0, hrel, hX⟩ := stepNewAverageUnits_estimates_of_links contourFamily L M
    isContourChoice_contourFamily
    (fun _ hn _ hΓ ↦ length_le_of_mem_contourFamily_blockOffsets hn hΓ) hρ0 hlog hδ
    (fun l ↦ (hlinks l).1) (fun l ↦ (hlinks l).2) (by rw [← hD]; exact hfr₁) c
  have hP := stepNewAverageUnits_pairChart_gaugeTransform contourFamily hcov hρ0 u huu
    (expField Y) (expField Tz * expField Y) c hl1 hl0 hrel (hX.trans (half_lt_self hρ0))
  have hzu : (fun l ↦ (u l.site : A) * Tz l * (((u l.site)⁻¹ : Aˣ) : A)) = z := funext fun l ↦ by
    rw [hucoe, hucoe', hTz, Unitary.coe_star]
    have e1 : star (h l.site : A) * (h l.site : A) = 1 := Unitary.star_mul_self_of_mem (h l.site).2
    have e2 : (h l.site : A) * star (h l.site : A) = 1 := Unitary.mul_star_self_of_mem (h l.site).2
    calc star (h l.site : A) * ((h l.site : A) * z l * star (h l.site : A)) * (h l.site : A) =
        (star (h l.site : A) * (h l.site : A)) * z l * (star (h l.site : A) * (h l.site : A)) := by
          simp only [mul_assoc]
      _ = z l := by rw [e1, one_mul, mul_one]
  have hWV : ∀ l ∈ LargeField.doubleBlockLinks L M c,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u (expField Y) l =
        (Unitary.toUnits ∘ V₀) l := fun l hl ↦ by
    have he : expField Y l = Unitary.toUnits (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) h V₀ l) := by
      refine Units.ext ?_
      rw [Unitary.val_toUnits_apply, coe_expField, hY l, ite_eq_left hl]
      exact (hc l hl).1
    rw [gaugeTransform_apply, he, gaugeTransform_apply, map_mul, map_mul, map_inv, hu,
      Function.comp_apply]
    group
  rw [gaugeTransform_expField_mul (Pi.single · 1) u Tz (expField Y), hzu,
    stepNewAverageUnits_contourFamily_congr_doubleBlockLinks
      (V₀' := Unitary.toUnits ∘ V₀) (V' := expField z * (Unitary.toUnits ∘ V₀))
      fun l hl ↦ ⟨hWV l hl, by rw [Pi.mul_apply, Pi.mul_apply, hWV l hl]⟩,
    stepNewAverageUnits_contourFamily_congr_doubleBlockLinks
      (V₀' := Unitary.toUnits ∘ V₀) (V' := Unitary.toUnits ∘ V₀)
      fun l hl ↦ ⟨hWV l hl, hWV l hl⟩, hucoe, hucoe'] at hP
  rw [hP, hTz]

variable (A) in
/-- **CMP 98 (148) of one step at a background with the plaquette bound (109), for the step of
(0.4)** (T. Bałaban, CMP 98 (1985) 17: (148), PDF p. 40, "|⟨δC(V₀, A)/δA, δA⟩| ≤ C₁″|A|Q″|δA|";
(109), PDF p. 34; (121), PDF p. 36). ON THE PRINT'S ROUTE: this is the one-step bound that the
proof of Proposition 5 uses in (153)–(154) at the averaged backgrounds `V₀ = Ū₀ʲ`, whose (109) is
Proposition 2 ((53) at the levels j < k, PDF p. 26, as used on PDF p. 37). WHAT IT STILL LACKS OF
(156), (157): the induction (149)–(155) over
the composite at the level backgrounds, and (139) in this chart form. WEAKER THAN THE PRINT, said
first: the constants `s₀`, `C`, `α₀` depend on `d`, `L` and the algebra (the print: `C₁″` of `d`
and `L`); `L^{-d}` of (140) is absorbed in `C`; the field is bounded in the sup norm `‖z‖ ≤ s ≤ s₀`
(the print's `|A|`); the coarse side is `M ≥ M₀ ≥ 4` with `2 (R + 1) ≤ L M₀`; the step is the
carrier's reading of the new average (the root average CMP 109 (0.4) with the mean over its
contour family, where CMP 98 has (15) and one contour per block point). For `2 ≤ L` and
finite-dimensional `A` there are `s₀ > 0`, `C ≥ 0`, `α₀ > 0` such that for every such threshold
`M₀`, side `M`, coarse link `c`, unitary background `V₀` and `0 ≤ α ≤ α₀` with every plaquette of
`V₀` with all corners in `B(c₋) ∪ B(c₊)` within `α` of `1`, and for every `z` with `‖z‖ ≤ s ≤ s₀`
and every `δ`, the chart `Q(V₀, ·, c)` of (121) satisfies
`‖D_z Q δ − D_0 Q δ‖ ≤ C s ∑_{b ⊂ B(c₋) ∪ B(c₊)} ‖δ_b‖`. Proof: the transport
`exists_stepNewAverageUnits_pairChart_eq_conj_of_plaquette_le` and (148) at the link-small
background (`exists_norm_fderiv_stepChartAt_stepNewAverageUnits_sub_fderiv_zero_apply_le`); the
conjugations are isometries.
ALTERNATIVE PROOF: the transport through the comb gauge of the double block and the link-small
forms are the lane's route; the print obtains (139) from the explicit formula (124) ('From (124) it
is clear', PDF p. 39) and gives for (148) only 'following easily from general properties of the
function C(V₀, A)' (PDF p. 40). For the step of CMP 109 (0.4) with its contour family (CMP 98 has
one contour per block point, (113), PDF p. 34); constants of d, L and the algebra; the field bounded
in the sup norm over ALL links of the torus (the print's variables are the A_b, b ⊂ B(c₋) ∪ B(c₊));
the two inequalities of (139) summed; the differentiability of the chart at such a background is
proved inside the proofs and not exported. The holomorphy of the chart at such a background is
exported alongside: `exists_analyticAt_stepNewAverageUnits_pairChart_of_plaquette_le`
(LF/StepChartAtPlaquette). -/
theorem exists_norm_fderiv_stepNewAverageUnits_pairChart_sub_fderiv_zero_apply_le_of_plaquette_le
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ s₀ > 0, ∃ C ≥ 0, ∃ α₀ > 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      4 ≤ M₀ → ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ (c : LatticeLink (ι → ZMod M) ι)
        (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
        (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
          (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
            torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
          ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
        ∀ (z : LatticeLink (ι → ZMod (L * M)) ι → A) (s : ℝ), 0 ≤ s → s ≤ s₀ → ‖z‖ ≤ s →
        ∀ δ : LatticeLink (ι → ZMod (L * M)) ι → A,
          ‖fderiv ℂ (fun v : LatticeLink (ι → ZMod (L * M)) ι → A ↦
              -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
                (expField v * (Unitary.toUnits ∘ V₀)) c *
                (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
                  (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) z δ -
            fderiv ℂ (fun v : LatticeLink (ι → ZMod (L * M)) ι → A ↦
              -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
                (expField v * (Unitary.toUnits ∘ V₀)) c *
                (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
                  (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 δ‖ ≤
            C * s * ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖δ l‖ := by
  obtain ⟨r, hr, B, hB, r₀', hr₀', H⟩ :=
    exists_norm_fderiv_stepChartAt_stepNewAverageUnits_sub_fderiv_zero_apply_le (ι := ι) A hL
  obtain ⟨ra, hra, Ha⟩ :=
    exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChart (ι := ι) A L
  obtain ⟨r₀, hr₀, HT⟩ := exists_stepNewAverageUnits_pairChart_eq_conj_of_plaquette_le (ι := ι) A L
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min r₀ (min r₀' (ra / 2)) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min hr₀ (lt_min hr₀' (half_pos hra))
  have hmr₀ : m ≤ r₀ := by
    rw [hm]
    exact min_le_left _ _
  have hmr₀' : m ≤ r₀' := by
    rw [hm]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hmra : m ≤ ra / 2 := by
    rw [hm]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := hKr ▸ Nat.cast_nonneg _
  have hden : 0 < π / 2 * Kr + 1 := by positivity
  refine ⟨min (r / 4) (min (r₀ / 2) (ra / 2)),
    lt_min (by positivity) (lt_min (half_pos hr₀) (half_pos hra)), 8 * B / r ^ 2, by positivity,
    m / (π / 2 * Kr + 1), div_pos hm0 hden,
    fun M₀ hM₀ hM₀4 M _ hM c V₀ α hα hαα₀ hplaq z s hs0 hss hzs δ ↦ ?_⟩
  have hKa : π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ≤ m := by
    rw [← hKr]
    have h1 : (π / 2 * Kr + 1) * α ≤ m :=
      calc (π / 2 * Kr + 1) * α ≤ (π / 2 * Kr + 1) * (m / (π / 2 * Kr + 1)) :=
            mul_le_mul_of_nonneg_left hαα₀ hden.le
        _ = m := mul_div_cancel₀ m hden.ne'
    nlinarith
  obtain ⟨h, Y, hYs, hYn, -, hev⟩ := HT M (by omega) c V₀ α hα (hKa.trans hmr₀) hplaq
  have hYm : ‖Y‖ ≤ m := hYn.trans hKa
  obtain ⟨T, hT⟩ : ∃ T : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (L * M)) ι → A), ∀ v l, T v l =
        (h l.site : A) * v l * ((star (h l.site) : unitary A) : A) :=
    ⟨ContinuousLinearMap.pi fun l ↦ ((ContinuousLinearMap.mul ℂ A (h l.site : A)).comp
        ((ContinuousLinearMap.mul ℂ A).flip ((star (h l.site) : unitary A) : A))).comp
          (ContinuousLinearMap.proj l), fun v l ↦ by simp [mul_assoc]⟩
  obtain ⟨Ad, hAd⟩ : ∃ Ad : A →L[ℂ] A, ∀ a, Ad a =
      ((star (h (torusBlockCenter L M c.site)) : unitary A) : A) * a *
        (h (torusBlockCenter L M c.site) : A) :=
    ⟨(ContinuousLinearMap.mul ℂ A ((star (h (torusBlockCenter L M c.site)) : unitary A) :
        A)).comp ((ContinuousLinearMap.mul ℂ A).flip (h (torusBlockCenter L M c.site) : A)),
      fun a ↦ by simp [mul_assoc]⟩
  have hnormT : ∀ v l, ‖T v l‖ = ‖v l‖ := fun v l ↦ by
    rw [hT, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hnormAd : ∀ a, ‖Ad a‖ = ‖a‖ := fun a ↦ by
    rw [hAd, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hs_r0 : s < r₀ :=
    hss.trans_lt (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₀))
  have hs_ra : s < ra :=
    hss.trans_lt (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hra))
  have hs_r : s ≤ r / 4 := hss.trans (min_le_left _ _)
  have hTle : ∀ v : LatticeLink (ι → ZMod (L * M)) ι → A, ‖v‖ ≤ s → ‖T v‖ ≤ s := fun v hv ↦
    (pi_norm_le_iff_of_nonneg hs0).2 fun l ↦ (hnormT v l).trans_le ((norm_le_pi_norm v l).trans hv)
  have hEq : ∀ v ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r₀,
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
          (expField v * (Unitary.toUnits ∘ V₀)) c *
          (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)) =
        Ad (-(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
          (expField (T v) * expField Y) c *
          (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A))) :=
    fun v hv ↦ by
      have hTv : T v = fun l ↦ (h l.site : A) * v l * ((star (h l.site) : unitary A) : A) :=
        funext (hT v)
      rw [hev v hv, hAd, hTv]
  have hdiff : ∀ v : LatticeLink (ι → ZMod (L * M)) ι → A, ‖v‖ < ra →
      DifferentiableAt ℂ (fun w : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
          (expField w * expField Y) c *
          (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A))) v :=
    fun v hv ↦ by
      have hmem : (Y, v) ∈ Metric.ball (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
          (LatticeLink (ι → ZMod (L * M)) ι → A)) ra := by
        rw [mem_ball_zero_iff, Prod.norm_mk]
        exact max_lt ((hYm.trans hmra).trans_lt (half_lt_self hra)) hv
      exact (((Ha M c).1 _ hmem).differentiableAt.hasFDerivAt.comp v
        (hasFDerivAt_prodMk_right Y v)).differentiableAt
  have hD : ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A, ‖w‖ ≤ s →
      HasFDerivAt (fun v : LatticeLink (ι → ZMod (L * M)) ι → A ↦
        -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
          (expField v * (Unitary.toUnits ∘ V₀)) c *
          (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)))
        ((Ad.comp (fderiv ℂ (fun w' : LatticeLink (ι → ZMod (L * M)) ι → A ↦
          -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
            (expField w' * expField Y) c *
            (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A)))
            (T w))).comp T) w := fun w hw ↦ by
    have hwr : w ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r₀ :=
      mem_ball_zero_iff.2 (hw.trans_lt hs_r0)
    have h1 := (hdiff (T w) ((hTle w hw).trans_lt hs_ra)).hasFDerivAt
    have h2 := (Ad.hasFDerivAt.comp (T w) h1).comp w T.hasFDerivAt
    exact h2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hwr) fun v hv ↦ hEq v hv)
  have hz0 : ‖(0 : LatticeLink (ι → ZMod (L * M)) ι → A)‖ ≤ s := by
    rw [norm_zero]
    exact hs0
  rw [(hD z hzs).fderiv, (hD 0 hz0).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← map_sub, hnormAd, map_zero T]
  have hH := H M₀ hM₀ hM₀4 M hM c Y hYs
    (fun l _ ↦ ((norm_le_pi_norm Y l).trans hYm).trans hmr₀') (T z) s hs0 hs_r
    (fun l _ ↦ (norm_le_pi_norm (T z) l).trans (hTle z hzs)) (T δ)
  have hsum : ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖T δ l‖ =
      ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖δ l‖ :=
    Finset.sum_congr rfl fun l _ ↦ hnormT δ l
  rw [hsum] at hH
  exact hH

variable (A) in
/-- **CMP 98 (139)–(140) of one step at a background with the plaquette bound (109), for the step
of (0.4), in the chart form** (T. Bałaban, CMP 98 (1985) 17: (139), PDF p. 39,
"|Q_{V₀}A| ≤ Q|A|, |Q″(V₀)A| ≤ C₁′L²α₀Q″|A|"; (140); (109), PDF p. 34; (121), PDF p. 36). ON THE
PRINT'S ROUTE: the one-step bound of the linear part that the proof of Proposition 5 uses in
(144) at the averaged backgrounds `V₀ = Ū₀ʲ` (whose (109) is Proposition 2, (53) at the levels
j < k, PDF p. 26, as used on PDF p. 37), here
for the derivative of the complex chart (the linear part of the real chart in block-sum form is
`norm_inv_smul_stepBlockSumAverage_le`). WHAT IT STILL LACKS OF (156), (157): the composites
(143)–(155) in this chart form at the level backgrounds. WEAKER THAN THE PRINT, said first: the
two inequalities of (139) are SUMMED (line sums of the norms plus `C α` times the double-block
average); `C` and `α₀` depend on `d`, `L` and the algebra (`C` stands for `C₁′ L³` with the `C₁′`
of (139), PDF p. 39; (144) writes that letter without the `L²`);
the coarse side is `M ≥ max M₀ 4` with `2 (R + 1) ≤ L M₀`; the step is the carrier's reading of
the new average (the root average CMP 109 (0.4) with the mean over its contour family, where CMP
98 has (15) and one contour per block point). For `2 ≤ L` and finite-dimensional `A` there are
`C ≥ 0`, `α₀ > 0` such that for every such `M₀`, `M`, coarse link `c`, unitary background `V₀` and
`0 ≤ α ≤ α₀` with every plaquette of `V₀` with all corners in `B(c₋) ∪ B(c₊)` within `α` of `1`,
and every `w`, `‖D_0 Q(V₀, ·, c) w‖ ≤ L^{-d} ∑_{x ∈ B(c₋)} ∑_{t < L} ‖w⟨x + t e_μ, μ⟩‖ +
C α L^{-d} ∑_{b ⊂ B(c₋) ∪ B(c₊)} ‖w_b‖`. Proof: the transport
`exists_stepNewAverageUnits_pairChart_eq_conj_of_plaquette_le` and (139) at the link-small
background (`exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le`); the
conjugations are isometries, so the line sums and the double-block average are unchanged.
ALTERNATIVE PROOF: the transport through the comb gauge of the double block and the link-small
forms are the lane's route; the print obtains (139) from the explicit formula (124) ('From (124) it
is clear', PDF p. 39) and gives for (148) only 'following easily from general properties of the
function C(V₀, A)' (PDF p. 40). For the step of CMP 109 (0.4) with its contour family (CMP 98 has
one contour per block point, (113), PDF p. 34); constants of d, L and the algebra; the field bounded
in the sup norm over ALL links of the torus (the print's variables are the A_b, b ⊂ B(c₋) ∪ B(c₊));
the two inequalities of (139) summed; the differentiability of the chart at such a background is
proved inside the proofs and not exported. The holomorphy of the chart at such a background is
exported alongside: `exists_analyticAt_stepNewAverageUnits_pairChart_of_plaquette_le`
(LF/StepChartAtPlaquette). -/
theorem exists_norm_fderiv_stepNewAverageUnits_pairChart_apply_le_of_plaquette_le
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ C ≥ 0, ∃ α₀ > 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ →
      ∀ (M : ℕ) [NeZero M], M₀ ≤ M → 4 ≤ M → ∀ (c : LatticeLink (ι → ZMod M) ι)
        (V₀ : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
        (∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
          (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
            torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
          ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
        ∀ w : LatticeLink (ι → ZMod (L * M)) ι → A,
          ‖fderiv ℂ (fun v : LatticeLink (ι → ZMod (L * M)) ι → A ↦
              -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
                (expField v * (Unitary.toUnits ∘ V₀)) c *
                (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
                  (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A))) 0 w‖ ≤
            ((L : ℝ) ^ Fintype.card ι)⁻¹ *
                ∑ x ∈ Finset.univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
                  ∑ t ∈ Finset.range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ +
              C * α * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
                ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖) := by
  classical
  obtain ⟨r, hr, r₀w, hr₀w, HW⟩ :=
    exists_norm_fderiv_stepNewAverageUnits_contourFamily_pairChart_apply_le (ι := ι) A L hL
  obtain ⟨ra, hra, Ha⟩ :=
    exists_analyticOnNhd_norm_le_stepNewAverageUnits_contourFamily_pairChart (ι := ι) A L
  obtain ⟨r₀, hr₀, HT⟩ := exists_stepNewAverageUnits_pairChart_eq_conj_of_plaquette_le (ι := ι) A L
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (min r₀ r₀w) (min (r / 4) (ra / 2)) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min (lt_min hr₀ hr₀w) (lt_min (by positivity) (half_pos hra))
  have hmr₀ : m ≤ r₀ := by
    rw [hm]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hmr₀w : m ≤ r₀w := by
    rw [hm]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hmr4 : m ≤ r / 4 := by
    rw [hm]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hmra : m ≤ ra / 2 := by
    rw [hm]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Kr, hKr⟩ : ∃ Kr : ℝ, Kr = (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := hKr ▸ Nat.cast_nonneg _
  have hden : 0 < π / 2 * Kr + 1 := by positivity
  refine ⟨8 / r ^ 2 * (π / 2 * ((Fintype.card ι - 1) * (2 * L - 1) : ℕ)) *
      (L : ℝ) ^ Fintype.card ι, by positivity, m / (π / 2 * Kr + 1), div_pos hm0 hden,
    fun M₀ hM₀ M _ hM hM4 c V₀ α hα hαα₀ hplaq w ↦ ?_⟩
  have hKa : π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ≤ m := by
    rw [← hKr]
    have h1 : (π / 2 * Kr + 1) * α ≤ m :=
      calc (π / 2 * Kr + 1) * α ≤ (π / 2 * Kr + 1) * (m / (π / 2 * Kr + 1)) :=
            mul_le_mul_of_nonneg_left hαα₀ hden.le
        _ = m := mul_div_cancel₀ m hden.ne'
    nlinarith
  obtain ⟨h, Y, hYs, hYn, hYdb, hev⟩ := HT M hM4 c V₀ α hα (hKa.trans hmr₀) hplaq
  have hYm : ‖Y‖ ≤ m := hYn.trans hKa
  obtain ⟨T, hT⟩ : ∃ T : (LatticeLink (ι → ZMod (L * M)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (L * M)) ι → A), ∀ v l, T v l =
        (h l.site : A) * v l * ((star (h l.site) : unitary A) : A) :=
    ⟨ContinuousLinearMap.pi fun l ↦ ((ContinuousLinearMap.mul ℂ A (h l.site : A)).comp
        ((ContinuousLinearMap.mul ℂ A).flip ((star (h l.site) : unitary A) : A))).comp
          (ContinuousLinearMap.proj l), fun v l ↦ by simp [mul_assoc]⟩
  obtain ⟨Ad, hAd⟩ : ∃ Ad : A →L[ℂ] A, ∀ a, Ad a =
      ((star (h (torusBlockCenter L M c.site)) : unitary A) : A) * a *
        (h (torusBlockCenter L M c.site) : A) :=
    ⟨(ContinuousLinearMap.mul ℂ A ((star (h (torusBlockCenter L M c.site)) : unitary A) :
        A)).comp ((ContinuousLinearMap.mul ℂ A).flip (h (torusBlockCenter L M c.site) : A)),
      fun a ↦ by simp [mul_assoc]⟩
  have hnormT : ∀ v l, ‖T v l‖ = ‖v l‖ := fun v l ↦ by
    rw [hT, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hnormAd : ∀ a, ‖Ad a‖ = ‖a‖ := fun a ↦ by
    rw [hAd, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hEq : ∀ v ∈ ball (0 : LatticeLink (ι → ZMod (L * M)) ι → A) r₀,
      -(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
          (expField v * (Unitary.toUnits ∘ V₀)) c *
          (stepNewAverageUnits contourFamily L M (Unitary.toUnits ∘ V₀)
            (Unitary.toUnits ∘ V₀) c)⁻¹ : Aˣ) : A)) =
        Ad (-(I • localLog ℂ A ((stepNewAverageUnits contourFamily L M (expField Y)
          (expField (T v) * expField Y) c *
          (stepNewAverageUnits contourFamily L M (expField Y) (expField Y) c)⁻¹ : Aˣ) : A))) :=
    fun v hv ↦ by
      have hTv : T v = fun l ↦ (h l.site : A) * v l * ((star (h l.site) : unitary A) : A) :=
        funext (hT v)
      rw [hev v hv, hAd, hTv]
  have hmem : (Y, T 0) ∈ Metric.ball (0 : (LatticeLink (ι → ZMod (L * M)) ι → A) ×
      (LatticeLink (ι → ZMod (L * M)) ι → A)) ra := by
    rw [mem_ball_zero_iff, Prod.norm_mk, map_zero T, norm_zero]
    exact max_lt ((hYm.trans hmra).trans_lt (half_lt_self hra)) hra
  have h1 := (((Ha M c).1 _ hmem).differentiableAt.hasFDerivAt.comp (T 0)
    (hasFDerivAt_prodMk_right Y (T 0))).differentiableAt.hasFDerivAt
  have hD0 := ((Ad.hasFDerivAt.comp (T 0) h1).comp 0 T.hasFDerivAt).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr₀)) fun v hv ↦ hEq v hv)
  rw [hD0.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hnormAd, map_zero T]
  have hplaqY : ∀ p : LatticePlaquette (ι → ZMod (L * M)) ι,
      (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L M x = c.site ∨
        torusBlockIndex L M x = c.site + Pi.single c.dir 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) (expField Y) p : Aˣ) : A) - 1‖ ≤ α := fun p hp ↦ by
    rw [← coe_plaquetteHolonomy_unitaryField Y hYs p]
    have hlinks : ∀ l ∈ p.links (Pi.single · 1), unitaryField Y hYs l =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V₀ l :=
      fun l hl ↦ by
        have hmemdb : l ∈ LargeField.doubleBlockLinks L M c := by
          simp only [LargeField.doubleBlockLinks, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hp l.site ⟨l, hl, Or.inl rfl⟩,
            hp (l.site + Pi.single l.dir 1) ⟨l, hl, Or.inr rfl⟩⟩
        exact Subtype.ext (by rw [coe_unitaryField]; exact hYdb l hmemdb)
    rw [plaquetteHolonomy_congr_of_links hlinks, norm_plaquetteHolonomy_gaugeTransform_sub_one]
    exact hplaq p hp
  have hW := HW M₀ hM₀ M hM hM4 c Y hYs (hYm.trans hmr₀w) α hα (hKa.trans hmr4) hplaqY (T w)
  have hs1 : ∑ x ∈ Finset.univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
      ∑ t ∈ Finset.range L, ‖T w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ =
      ∑ x ∈ Finset.univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
        ∑ t ∈ Finset.range L, ‖w ⟨x + t • Pi.single c.dir 1, c.dir⟩‖ :=
    Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ hnormT w _
  have hs2 : ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖T w l‖ =
      ∑ l ∈ LargeField.doubleBlockLinks L M c, ‖w l‖ :=
    Finset.sum_congr rfl fun l _ ↦ hnormT w l
  rw [hs1, hs2] at hW
  exact hW

end LatticeGauge
