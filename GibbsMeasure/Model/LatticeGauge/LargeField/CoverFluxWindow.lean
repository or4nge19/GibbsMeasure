/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoverFlux

/-!
# Failure of colour-independent variational windows

Choose a positive depth before the colour size. The fine curvature threshold
then forces zero logarithmic trace in the tight class, whereas a single
central defect still fits in the outer class. A second defect at the next
level gives a nonflat critical field over the identity datum.
-/

@[expose] public section

open Finset Matrix Matrix.specialUnitaryGroup NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator Real

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- At every sufficiently deep cut, then every sufficiently large rank, both
descent tests fail on the full torus. The same depth, rank and data tolerance
work for all periods of at least two blocks and both examples. -/
theorem eventually_not_descent_of_large_card (hL : 2 ≤ L) {μ ν : ι} (hμν : μ < ν)
    {a B r : ℝ} (ha : 0 < a) (hB : 0 < B) (hr : 0 < r) :
    ∀ᶠ K : ℕ in atTop, 0 < K ∧ ∀ᶠ m : ℕ in atTop, 0 < m ∧
      ∃ ε ∈ Set.Ioo 0 r, B * ε ≤ a ∧
      ∀ (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n], Fintype.card n = m →
      ∀ (N : ℕ) [NeZero N], 2 ≤ N →
      let Ω := truncatedDomains (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) K
      let F := fun (W : LevelField ι n L N K) i b ↦ mixedData Ω W i b
      let R := fun x ↦ Set.preimage
        (toUnitaryLevelField (ι := ι) (n := n) (L := L) (N := N) (m := K))
        (domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := Matrix n n ℂ)
          (Pi.single · 1) 1) L (fun _ ↦ x) (fun _ ↦ x) (fun _ ↦ univ) K Set.univ)
      let S := domainWilsonAction (ι := ι) (n := n) (L := L) (N := N) (m := K) Set.univ
      let J := fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ)
      (∃ Φ : MixedField ι n L N K Ω, MixedCurvatureSmall Ω ε Φ ∧
        (∃ W ∈ R a, F W = Φ) ∧ (¬ ∃ U ∈ R (B * ε), F U = Φ) ∧
        ∃ U ∈ closure {W ∈ R a | F W = Φ}, IsMinOn S (closure {W ∈ R a | F W = Φ}) U) ∧
      (MixedCurvatureSmall Ω ε (F 1) ∧ (1 : LevelField ι n L N K) ∈ R (B * ε) ∧
        ∃ U ∈ R a, F U = F 1 ∧ S 1 < S U ∧
          (¬ ∃ u : (ι → ZMod (towerSize L N K)) → specialUnitaryGroup n ℂ,
            U = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) ∧
          IsCriticalConfiguration J S F (R a) (F 1) U ∧
          ∀ γ : ℝ → LevelField ι n L N K, γ 0 = U →
            DifferentiableAt ℝ (fun t ↦ J (γ t)) 0 → HasDerivAt (fun t ↦ S (γ t)) 0 0) := by
  have ht : Tendsto (levelSpacing L) atTop (𝓝 0) := by
    rw [show levelSpacing L = fun k : ℕ ↦ (L : ℝ)⁻¹ ^ k by
      funext k
      simp only [levelSpacing, inv_pow]]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1 < L from hL) : (1 : ℝ) < L))
  have hk : ∀ᶠ K : ℕ in atTop, B * (5 * (2 * π)) * levelSpacing L K ^ 2 < 2 := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (((ht.pow 2).const_mul (B * (5 * (2 * π)))).eventually
        (gt_mem_nhds (by norm_num : B * (5 * (2 * π)) * (0 : ℝ) ^ 2 < 2)))
  filter_upwards [eventually_gt_atTop 0, hk] with K hK hk'
  refine ⟨hK, ?_⟩
  let C := 4 * (π * (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2) + (L : ℝ) ^ 2
  let s := levelSpacing L K
  have hs : 0 < s := levelSpacing_pos (NeZero.pos L) K
  let t := fun m : ℕ ↦ 2 * π / m
  have h : Tendsto t atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have small : ∀ᶠ m in atTop, t m < π / 3 ∧ 5 * t m < r ∧ B * (5 * t m) < a ∧
      4 * t m < a * s ^ 2 ∧ (Fintype.card ι : ℝ) * (2 * (4 * t m)) < a * s ^ 3 ∧
      C ^ K * (B * (5 * t m) * s ^ 2) < 1 := by
    have H (f : ℝ → ℝ) (hf : Continuous f) (b : ℝ) (hb : f 0 < b) :
        ∀ᶠ m in atTop, f (t m) < b := (hf.continuousAt.tendsto.comp h).eventually
          (gt_mem_nhds hb)
    exact (H id continuous_id _ (by positivity : 0 < π / 3)).and
      ((H (5 * ·) (by fun_prop) r (by simpa using hr)).and
      ((H (fun x ↦ B * (5 * x)) (by fun_prop) a (by simpa using ha)).and
      ((H (4 * ·) (by fun_prop) _ (by simp only [mul_zero]; positivity)).and
      ((H (fun x ↦ (Fintype.card ι : ℝ) * (2 * (4 * x))) (by fun_prop) _
        (by simp only [mul_zero]; positivity)).and
        (H (fun x ↦ C ^ K * (B * (5 * x) * s ^ 2)) (by fun_prop) _ (by simp))))))
  filter_upwards [eventually_gt_atTop 0, small] with m hm hsmall
  obtain ⟨htm, her, hba, hp, hl, hpath⟩ := hsmall
  have htm' : 0 < t m := by unfold t; positivity
  have he : 0 < 5 * t m := by positivity
  refine ⟨hm, _, ⟨he, her⟩, hba.le, ?_⟩
  intro n _ _ _ hn N _ hN
  obtain ⟨g, hg, hd, htr⟩ := exists_scalar_trace_seriesLog (n := n) (by rw [hn]; exact htm)
  rw [hn] at hd
  have hne : (seriesLog ℂ (g : Matrix n n ℂ)).trace ≠ 0 := by
    rw [htr]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine exists_not_descent_of_scalar hL hN hK hμν (mul_pos hB he)
    (by linarith : 4 * t m < 5 * t m) hp hl ?_ hpath hg hd hne
  rw [hn, show B * (5 * t m) * levelSpacing L K ^ 2 =
    B * (5 * (2 * π)) * levelSpacing L K ^ 2 / m by unfold t; ring]
  exact (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < m)).mpr hk'

end LatticeGauge.LargeField
