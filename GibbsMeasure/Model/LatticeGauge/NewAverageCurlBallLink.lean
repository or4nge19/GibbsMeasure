/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexUniform

/-!
# The link bound of the new averages on the curl-aware ball, for every choice of contours

T. Bałaban, CMP 98 (1985), 17, (130)–(131) and Proposition 4, PDF p. 38, at the unit background,
as the proof of CMP 99a Theorem 4 uses it, PDF p. 88: "Using (130) and (1.69) we obtain" (1.71),
where (1.69) bounds the field `U₁ = e^{iηA}` by `|A| < B₁(α₀+α₁)(L^jη)⁻¹` and its gradient by
`|∇^η_{U₀}A| < B₁(α₀+α₁)(L^jη)⁻²`, and (1.70)–(1.71) read the new averages `Ū̄₁ⁿ` of the
contours `Γ` of one axial word per offset (CMP 98 (52)).

* `exists_norm_towerNewAverageUnits_expField_sub_one_le_of_curlBall`: for every choice of
  contours, a field with links at most `η s` and curls at most `η² s` has new averages of every
  level `j ≥ i` within `C L^{K-j} η s` of `1` on every link, once `L^{K-i} η ≤ 1` and `s ≤ r`.
* `exists_norm_towerNewAverageUnits_axialWord_expField_sub_one_le_of_curlBall`: the same at one
  axial word per offset, the contours of CMP 98 (52) at which CMP 99a Theorem 4 is stated.

Both are compositions of `exists_norm_levelLogCN_le_level` (the averages of the levels on the
curl-aware ball) and `exists_towerNewAverageUnits_gaugeTransform_level` (the new averages are gauge
transforms of those averages by exponentials of size `O(L^{K-j} η s)`, for every choice of
contours).

**Weaker than the print, said first.** At the unit background only; the bound is on `‖Ū̄ - 1‖`,
not on the logarithm `Q_n` itself, with an existential constant `C` in place of the print's
`2` of (131); the hypotheses on ALL links and plaquettes of the fine torus (the print: on `Ω_j`);
the root average is the block average CMP 109 (0.4) iterated, not CMP 98 (42). The field is
asked to have small curls (`η² s`), which CMP 98 Proposition 4 does not ask (its field bound is
`α₁` on the links) and CMP 99a (1.69) gives (the gradient bound). By hand, not compiled: the step
bundle of CMP 98 §D does not carry the bound at one axial word per offset, because there the linear
part of the new average over the root average (0.4) is the line sums plus a coarse gradient, which
the line sums do not bound; the curl part of the hypothesis absorbs it.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT, said first: the bound on `‖Ū̄ - 1‖`, not on `Q_n`; the constant `C`
existential (the print's `2` of (131), PDF p. 38); the hypotheses on ALL fine links and plaquettes
(the print: on `Ω_j`); the root average CMP 109 (0.4) iterated, not CMP 98 (42); small curls
asked, as CMP 99a (1.69) gives them (PDF p. 88) and CMP 98 Proposition 4 does not ask.

**CMP 98 (130)–(131) at the unit background, for every choice of contours, on the curl-aware
ball** (CMP 98 Proposition 4, PDF p. 38; its use in CMP 99a, PDF p. 88, "Using (130) and (1.69)"):
there are `r > 0` and `C ≥ 0`, depending on `d`, `L ≥ 2` and `A` only, such that for every choice
of contours `F`, every volume with `2 (R + 1) ≤ L N`, every depth `K`, every level `i` and fine
spacing `η` with `L^{K-i} η ≤ 1`, and every complex field `Y` with links at most `η s` and curls
at most `η² s`, `0 < s ≤ r`, the new average of level `j ∈ [i, K]` of `exp (i Y)` at the unit
background is within `C L^{K-j} η s` of `1` on every link. BINDERS: `r`, `C` before `F`, `N`,
`K`, `i`, `η`, `Y`, `s`, `j` and the link. -/
theorem exists_norm_towerNewAverageUnits_expField_sub_one_le_of_curlBall (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
    ∀ (K i : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ (K - i) * η ≤ 1 →
    ∀ (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (s : ℝ), 0 < s → s ≤ r →
      (∀ l, ‖Y l‖ ≤ η * s) → (∀ p, ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * s) →
      ∀ j, i ≤ j → j ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
        ‖(towerNewAverageUnits F (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (expField Y) j c : A) - 1‖ ≤ C * ((L : ℝ) ^ (K - j) * η) * s := by
  obtain ⟨rS, hrS, CS, hCS, hS⟩ := exists_norm_levelLogCN_le_level (ι := ι) A L hL
  obtain ⟨τT, hτT, CT, hCT, hT⟩ :=
    exists_towerNewAverageUnits_gaugeTransform_level (ι := ι) A L hL
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ,
      r = min rS (min (τT / (CS + 1)) (1 / ((2 * CT + 1) * (CS + 1)))) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hrdef]
    exact lt_min hrS (lt_min (by positivity) (by positivity))
  refine ⟨r, hr0, 2 * (2 * CT + 1) * CS, by positivity, ?_⟩
  intro F hF N _ hN K i η hη hσ Y s hs hsr hYl hYc j hij hjK c
  have hsS : s ≤ rS := hsr.trans (by rw [hrdef]; exact min_le_left _ _)
  have hsT : (CS + 1) * s ≤ τT := by
    have h : s ≤ τT / (CS + 1) :=
      hsr.trans (by rw [hrdef]; exact (min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hs1 : (2 * CT + 1) * (CS + 1) * s ≤ 1 := by
    have h : s ≤ 1 / ((2 * CT + 1) * (CS + 1)) :=
      hsr.trans (by rw [hrdef]; exact (min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hσj (j : ℕ) (hij : i ≤ j) : (L : ℝ) ^ (K - j) * η ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega : K - j ≤ K - i))
      hη.le).trans hσ
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = CS * s := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have htτ : t ≤ τT := by
    have h : CS * s ≤ (CS + 1) * s := by
      rw [add_mul, one_mul]
      exact le_add_of_nonneg_right hs.le
    rw [ht]
    exact h.trans hsT
  have hlev (j : ℕ) (hij : i ≤ j) (hj : j ≤ K)
      (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) :
      ‖levelLogCN A L N K Y j l‖ ≤ (L : ℝ) ^ (K - j) * η * t := by
    rw [ht]
    exact hS N hN K η hη Y s hs hsS hYl hYc j hj (hσj j hij) l
  have hU : Unitary.toUnits ∘ (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) =
      expField ((fun j ↦ (0 : LatticeLink (ι → ZMod (towerSize L N j)) ι → A)) K) := by
    funext l
    refine Units.ext ?_
    simp [expField_zero]
  have hG (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      AnalyticAt ℂ (fun Z ↦ (expField Z l : A)) Y := by
    simp only [coe_expField]
    exact AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink
        (ι → ZMod (towerSize L N K)) ι ↦ A) l).analyticAt Y).fun_const_smul
  have hGZ : expField Y = expField (levelLogCN A L N K Y K) := by rw [levelLogCN_self]
  have hb₀ : ∀ j', i ≤ j' → j' ≤ K →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N j')) ι,
        ‖(fun j ↦ (0 : LatticeLink (ι → ZMod (towerSize L N j)) ι → A)) j' l‖ ≤
          (L : ℝ) ^ (K - j') * η * t := by
    intro j' _ _ l
    simp only [Pi.zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) _) hη.le) ht0
  obtain ⟨-, ⟨α, hα, hdec⟩, -⟩ := hT F hF N K i η t hη.le hσ ht0 htτ 1
    (fun j ↦ (0 : LatticeLink (ι → ZMod (towerSize L N j)) ι → A)) (levelLogCN A L N K Y) hU
    (fun _ _ _ ↦ coarseLogC_zero.symm) (fun _ _ hj ↦ levelLogCN_of_lt Y hj) hb₀ hlev
    expField Y hG hGZ j hij hjK
  rw [hGZ, hdec, gaugeTransform_apply, inv_inv]
  simp only [Units.val_mul, coe_expUnit_inv, coe_expUnit, coe_expField]
  refine (norm_exp_mul_exp_mul_exp_sub_one_le _ _ _).trans ?_
  have hI : ‖I • levelLogCN A L N K Y j c‖ = ‖levelLogCN A L N K Y j c‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  rw [norm_neg, hI]
  have h₁ := hα c.site
  have h₂ := hα (c.target (Pi.single · 1))
  have h₃ := hlev j hij hjK c
  have hsum : ‖α c.site‖ + ‖levelLogCN A L N K Y j c‖ + ‖α (c.target (Pi.single · 1))‖ ≤
      (2 * CT + 1) * ((L : ℝ) ^ (K - j) * η) * t :=
    calc _ ≤ CT * ((L : ℝ) ^ (K - j) * η) * t + (L : ℝ) ^ (K - j) * η * t +
          CT * ((L : ℝ) ^ (K - j) * η) * t := add_le_add (add_le_add h₁ h₃) h₂
      _ = (2 * CT + 1) * ((L : ℝ) ^ (K - j) * η) * t := by ring
  have hA : 0 ≤ (2 * CT + 1) * t := mul_nonneg (by positivity) ht0
  have hσ0 : 0 ≤ (L : ℝ) ^ (K - j) * η := mul_nonneg (pow_nonneg (Nat.cast_nonneg L) _) hη.le
  have hx0 : 0 ≤ (2 * CT + 1) * ((L : ℝ) ^ (K - j) * η) * t :=
    mul_nonneg (mul_nonneg (by positivity) hσ0) ht0
  have hx1 : (2 * CT + 1) * ((L : ℝ) ^ (K - j) * η) * t ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right (hσj j hij) hA
    have h2 : (2 * CT + 1) * t ≤ (2 * CT + 1) * (CS + 1) * s := by
      have h3 : 0 ≤ (2 * CT + 1) * s := mul_nonneg (by positivity) hs.le
      calc (2 * CT + 1) * t = (2 * CT + 1) * (CS * s) := by rw [ht]
        _ ≤ (2 * CT + 1) * (CS * s) + (2 * CT + 1) * s := le_add_of_nonneg_right h3
        _ = (2 * CT + 1) * (CS + 1) * s := by ring
    calc (2 * CT + 1) * ((L : ℝ) ^ (K - j) * η) * t =
          (L : ℝ) ^ (K - j) * η * ((2 * CT + 1) * t) := by ring
      _ ≤ 1 * ((2 * CT + 1) * t) := h1
      _ = (2 * CT + 1) * t := one_mul _
      _ ≤ 1 := h2.trans hs1
  calc Real.exp (‖α c.site‖ + ‖levelLogCN A L N K Y j c‖ + ‖α (c.target (Pi.single · 1))‖) - 1
      ≤ Real.exp ((2 * CT + 1) * ((L : ℝ) ^ (K - j) * η) * t) - 1 :=
        sub_le_sub_right (Real.exp_le_exp.2 hsum) 1
    _ ≤ 2 * ((2 * CT + 1) * ((L : ℝ) ^ (K - j) * η) * t) := Real.exp_sub_one_le_two_mul hx0 hx1
    _ = 2 * (2 * CT + 1) * CS * ((L : ℝ) ^ (K - j) * η) * s := by rw [ht]; ring

variable (A L) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT, said first: as
`exists_norm_towerNewAverageUnits_expField_sub_one_le_of_curlBall` (the bound on `‖Ū̄ - 1‖`, not
on `Q_n`; an existential constant; ALL fine links and plaquettes; the root average CMP 109 (0.4)
iterated; small curls asked, as CMP 99a (1.69) gives them).

**CMP 98 (130)–(131) at one axial word per offset, at the unit background, on the curl-aware
ball** (CMP 98 Proposition 4, PDF p. 38, at the contours `Γ` of CMP 98 (52); the premise of CMP
99a (1.71), PDF p. 88): there are `r > 0` and `C ≥ 0`, depending on `d`, `L ≥ 2` and `A` only,
such that for every volume with `2 (R + 1) ≤ L N`, every duplicate-free ordering `o` of all the
directions, every depth `K`, level `i` and spacing `η` with `L^{K-i} η ≤ 1`, and every complex
field `Y` with links at most `η s` and curls at most `η² s`, `0 < s ≤ r`, the new average of
level `j ∈ [i, K]` of `exp (i Y)` over the contours `axialWord o q` is within `C L^{K-j} η s` of
`1` on every link. BINDERS: `r`, `C` before `N`, `o`, `K`, `i`, `η`, `Y`, `s`, `j` and the
link. -/
theorem exists_norm_towerNewAverageUnits_axialWord_expField_sub_one_le_of_curlBall
    (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ (K i : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ (K - i) * η ≤ 1 →
    ∀ (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (s : ℝ), 0 < s → s ≤ r →
      (∀ l, ‖Y l‖ ≤ η * s) → (∀ p, ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * s) →
      ∀ j, i ≤ j → j ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
        ‖(towerNewAverageUnits (fun q ↦ {axialWord o q})
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (expField Y) j c : A) - 1‖ ≤ C * ((L : ℝ) ^ (K - j) * η) * s := by
  obtain ⟨r, hr, C, hC, H⟩ :=
    exists_norm_towerNewAverageUnits_expField_sub_one_le_of_curlBall (ι := ι) A L hL
  exact ⟨r, hr, C, hC, fun N _ hN o ho ho' ↦ H _ (isContourChoice_axialWord ho ho') N hN⟩

end LatticeGauge
