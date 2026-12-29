/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DoubleBlockReading
public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPairKernel
public import GibbsMeasure.Model.LatticeGauge.LargeField.DoubleBlockLinksCombGauge

/-!
# The comb gauge of a double block on a pair of a background and a field

T. Bałaban, CMP 98 (1985) 17, §D, first paragraph, and (109). At a unitary background `V₀` with
plaquettes within `α` of `1` on the double block of a coarse link `c`, the comb gauge `h` from the
corner of the block of `c₋` puts the pair `(V₀, e^{iz} V₀)` in the form `(e^{iY}, e^{i z^h} e^{iY})`
on the double block, `‖Y‖ ≤ (π / 2) (d - 1) (2 L - 1) α`, and conjugates the relative contour
averages (105) at the two block centres. No average of fields enters
(`exists_stepNewAverageUnits_mul_inv_eq_conj_of_plaquette_le` is the case of the step of (0.4)).
-/

@[expose] public section

open Complex Metric Finset NormedSpace
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The comb gauge of the double block on the pair `(V₀, e^{iz} V₀)`** (CMP 98 §D, first
paragraph, (105), (109)): there is `r₀ > 0`, fixed before the torus, the link, the background and
the field, such that if the plaquettes of the unitary field `V₀` on the double block of `c` are
within `α` of `1` and `(π / 2) (d - 1) (2 L - 1) α ≤ r₀`, there is a Hermitian field `Y`,
`‖Y‖ ≤ (π / 2) (d - 1) (2 L - 1) α`, such that for `‖z‖ < r₀`, with `h` the comb gauge and
`z^h(l) = h(l₋) z(l) h(l₋)⁻¹`: on the double block `(e^{iz} V₀)^h = e^{i z^h} e^{iY}`, and the
relative contour averages of `e^{iz} V₀` at `V₀` from the centres of the blocks of `c` are those of
`e^{i z^h} e^{iY}` at `e^{iY}`, conjugated by `h⁻¹`. -/
theorem exists_combGauge_pair_of_plaquette_le (L : ℕ) [NeZero L] :
    ∃ r₀ > 0, ∀ (N : ℕ) [NeZero N], 4 ≤ N → ∀ (c : LatticeLink (ι → ZMod N) ι)
      (V₀ : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (h : (ι → ZMod (L * N)) → unitary A),
      h = combGauge (univ : Finset ι).toList
        (ZMod.torusCast (L * N) fun κ ↦ (L : ℤ) * (c.site κ).val) V₀ →
      ∀ α : ℝ, 0 ≤ α → π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ≤ r₀ →
      (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x = c.site ∨
          torusBlockIndex L N x = c.site + Pi.single c.dir 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) V₀ p : unitary A) : A) - 1‖ ≤ α) →
      ∃ Y : LatticeLink (ι → ZMod (L * N)) ι → A, fieldStar Y = Y ∧
        ‖Y‖ ≤ π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) ∧
        ∀ z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) r₀,
          (∀ l ∈ LargeField.doubleBlockLinks L N c,
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
                (Unitary.toUnits ∘ h) (expField z * (Unitary.toUnits ∘ V₀)) l =
              (expField (fun l ↦ (h l.site : A) * z l * ((star (h l.site) : unitary A) : A)) *
                expField Y) l) ∧
          ∀ y, y = torusBlockCenter L N c.site ∨
              y = torusBlockCenter L N (c.target (Pi.single · 1)) →
            relativeLogAverageUnits (Pi.single · 1) contourFamily L (Unitary.toUnits ∘ V₀)
                (expField z * (Unitary.toUnits ∘ V₀)) y =
              (((Unitary.toUnits (h y))⁻¹ : Aˣ) : A) *
                relativeLogAverageUnits (Pi.single · 1) contourFamily L (expField Y)
                  (expField (fun l ↦ (h l.site : A) * z l * ((star (h l.site) : unitary A) : A)) *
                    expField Y) y *
                ((((Unitary.toUnits (h y))⁻¹)⁻¹ : Aˣ) : A) := by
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
  obtain ⟨r₁, hr₁, hfr₁⟩ := exists_pos_lt_of_continuous
    (f := fun s : ℝ ↦ Real.exp (2 / ρ * ((1 + (Real.exp s * Real.exp s - 1)) ^
      (2 * (Fintype.card ι + 1) * L + 2 * (Fintype.card ι * L) + L) - 1)) ^ 4 *
      (1 + ((1 + (Real.exp s * Real.exp s - 1)) ^
        (2 * (Fintype.card ι + 1) * L + 2 * (Fintype.card ι * L) + L) - 1)) ^ 2 - 1)
    (by fun_prop) (by simp) (half_pos hρ0)
  refine ⟨min r₁ 1, lt_min hr₁ one_pos, fun N _ hN4 c V₀ h hh α hα hsmall hplaq ↦ ?_⟩
  classical
  have hKα : 0 ≤ (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) * α :=
    mul_nonneg (Nat.cast_nonneg _) hα
  have hKα0 : 0 ≤ π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) := by positivity
  have h2 : (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) * α < 2 := by
    have h1 : π / 2 * ((((Fintype.card ι - 1) * (2 * L - 1) : ℕ) : ℝ) * α) ≤ 1 :=
      hsmall.trans (min_le_right _ _)
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.2 Real.pi_gt_three.le) hKα]
  have hc := fun (b : LatticeLink (ι → ZMod (L * N)) ι)
      (hb : b ∈ LargeField.doubleBlockLinks L N c) ↦
    exp_argSelfAdjoint_gaugeTransform_combGauge_of_mem_doubleBlockLinks hN4
      (Finset.nodup_toList univ) (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) V₀ c hα hplaq
      h2 hb
  rw [← hh] at hc
  obtain ⟨Y, hY⟩ : ∃ Y : LatticeLink (ι → ZMod (L * N)) ι → A, ∀ l, Y l =
      if l ∈ LargeField.doubleBlockLinks L N c then
        (Unitary.argSelfAdjoint (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) h V₀ l) : A) else 0 := ⟨_, fun _ ↦ rfl⟩
  have hYn : ‖Y‖ ≤ π / 2 * (((Fintype.card ι - 1) * (2 * L - 1) : ℕ) * α) :=
    (pi_norm_le_iff_of_nonneg hKα0).2 fun l ↦ by
      rw [hY l]
      split_ifs with hl
      · exact (hc l hl).2
      · rwa [norm_zero]
  have hYs : fieldStar Y = Y := funext fun l ↦ by
    rw [fieldStar_apply, hY l]
    split_ifs
    · exact selfAdjoint.mem_iff.1 (Unitary.argSelfAdjoint _).2
    · exact star_zero A
  have he : ∀ l ∈ LargeField.doubleBlockLinks L N c, expField Y l =
      Unitary.toUnits (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) h V₀ l) := fun l hl ↦ Units.ext (by
    rw [Unitary.val_toUnits_apply, coe_expField, hY l, ite_eq_left hl]
    exact (hc l hl).1)
  refine ⟨Y, hYs, hYn, fun z hz ↦ ?_⟩
  obtain ⟨Tz, hTz⟩ : ∃ Tz : LatticeLink (ι → ZMod (L * N)) ι → A,
      Tz = fun l ↦ (h l.site : A) * z l * ((star (h l.site) : unitary A) : A) := ⟨_, rfl⟩
  rw [← hTz]
  have hV₀ : ∀ l ∈ LargeField.doubleBlockLinks L N c,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
        (Unitary.toUnits ∘ V₀) l = expField Y l := fun l hl ↦ by
    rw [he l hl, gaugeTransform_apply, gaugeTransform_apply, map_mul, map_mul, map_inv]
    rfl
  have h1 : ∀ l ∈ LargeField.doubleBlockLinks L N c,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
        (expField z * (Unitary.toUnits ∘ V₀)) l = (expField Tz * expField Y) l := fun l hl ↦ by
    rw [gaugeTransform_expField_mul, Pi.mul_apply, Pi.mul_apply, hV₀ l hl, hTz]
    simp only [Function.comp_apply, Unitary.val_toUnits_apply, Unitary.val_inv_toUnits_apply,
      ← Unitary.star_eq_inv]
  refine ⟨h1, fun y hy ↦ ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : (ι → ZMod (L * N)) → Aˣ, u = fun x ↦ (Unitary.toUnits (h x))⁻¹ :=
    ⟨_, rfl⟩
  have huu : ∀ x, ‖(u x : A)‖ * ‖(((u x)⁻¹ : Aˣ) : A)‖ ≤ 1 := fun x ↦ by
    have h1 := norm_toUnits_mul_norm_inv_le_one (h x)⁻¹
    rw [map_inv] at h1
    rw [hu]
    exact h1
  have hnTz : ∀ l, ‖Tz l‖ = ‖z l‖ := fun l ↦ by
    rw [hTz, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hY' : ∀ l, ‖Y l‖ ≤ r₁ := fun l ↦
    ((norm_le_pi_norm Y l).trans hYn).trans (hsmall.trans (min_le_left _ _))
  have hz' : ∀ l, ‖Tz l‖ ≤ r₁ := fun l ↦ by
    rw [hnTz l]
    exact ((norm_le_pi_norm z l).trans (mem_ball_zero_iff.1 hz).le).trans (min_le_left _ _)
  have hδ : 0 ≤ Real.exp r₁ * Real.exp r₁ - 1 := by
    have h1 : 1 ≤ Real.exp r₁ := Real.one_le_exp hr₁.le
    nlinarith
  have hlinks := norm_coe_expField_pair_sub_one_le hY' hz'
  obtain ⟨-, -, hrel, -⟩ := stepNewAverageUnits_estimates_of_links contourFamily L N
    isContourChoice_contourFamily
    (fun _ hn _ hΓ ↦ length_le_of_mem_contourFamily_blockOffsets hn hΓ) hρ0 hlog hδ
    (fun l ↦ (hlinks l).1) (fun l ↦ (hlinks l).2) hfr₁ c
  -- the inverse gauge gives the pair back on the double block
  have hback : ∀ V W : LatticeLink (ι → ZMod (L * N)) ι → Aˣ, ∀ l,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h)
        V l = W l →
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W l = V l :=
    fun V W l hl ↦ by
      rw [gaugeTransform_apply, ← hl, gaugeTransform_apply, hu]
      simp only [Function.comp_apply]
      group
  have hν := fun y' (hrel' : ∀ n ∈ blockOffsets L, ∀ Γ ∈ contourFamily n,
      ‖((pathHolonomy (Pi.single · 1) (expField Tz * expField Y) y' Γ *
        (pathHolonomy (Pi.single · 1) (expField Y) y' Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ) ↦
    relativeLogAverageUnits_gaugeTransform (e := (Pi.single · 1)) hcov contourFamily L (expField Y)
      (expField Tz * expField Y) u y' fun n hn Γ hΓ ↦ ⟨hrel' n hn Γ hΓ,
        lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (huu y')) (hrel' n hn Γ hΓ)⟩
  have hloc := relativeLogAverageUnits_eq_of_box_pair (V := Unitary.toUnits ∘ V₀)
    (W := expField z * (Unitary.toUnits ∘ V₀))
    (V' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u (expField Y))
    (W' := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
      (expField Tz * expField Y)) c c rfl fun v ν hv hv' ↦ by
        have hl := mem_doubleBlockLinks_torusBlockCenter_add (L := L) (M := N) c.site c.dir hv hv'
        exact ⟨(hback _ _ _ (hV₀ _ hl)).symm, (hback _ _ _ (h1 _ hl)).symm⟩
  rcases hy with rfl | rfl
  · rw [hloc.1, hν _ (hrel c.site), hu]
  · rw [hloc.2, hν _ (hrel (c.target (Pi.single · 1))), hu]

end LatticeGauge
