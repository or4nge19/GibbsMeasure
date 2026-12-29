/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TorusCutoff
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.HodgeSemigroupNorm
public import GibbsMeasure.Model.LatticeGauge.TruncatedHeatKernel
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.LatticeHeatIntegral

/-!
# Heat estimates for the torus cutoff commutator

The existing smoothed window supplies the derivative bounds and annular support needed by the
truncated heat argument. In particular, its Laplacian commutator vanishes near the observation
site for every field, without a bound on a second difference of that field. For a
divergence source, the localized estimate retains the integrated Hodge cancellation and
uses the curl of the cut source for its gradient. The value estimate requires only source
values and the local value and first-gradient Hilbert energies of the solution.
-/

@[expose] public section

open Finset NormedSpace LatticeResolvent
open scoped Nat

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- The existing smooth cutoff has the required first-difference bound at unit spacing. -/
theorem abs_latticeDerivCLM_torusCutoff_le {W : ℕ} (hW : 0 < W) (r : ℕ)
    (x z : ι → ZMod n) (μ : ι) :
    |latticeDerivCLM ℝ (Pi.single · 1 : ι → ι → ZMod n) 1 μ
      (torusCutoff W r x) z| ≤ (W : ℝ)⁻¹ := by
  simpa only [latticeDerivCLM_apply, inv_one, one_smul] using
    abs_torusCutoff_add_single_sub_le hW r x z μ

omit [NeZero n] in
/-- The cutoff Laplacian is of order `W⁻²`; only the dimension enters its constant. -/
theorem abs_latticeLaplacianCLM_torusCutoff_le {W : ℕ} (hW : 0 < W) (r : ℕ)
    (x z : ι → ZMod n) :
    |latticeLaplacianCLM ℝ (Pi.single · 1 : ι → ι → ZMod n) 1
      (torusCutoff W r x) z| ≤ 2 * Fintype.card ι / (W : ℝ) ^ 2 := by
  rw [latticeLaplacianCLM_apply, one_pow, inv_one, one_smul]
  have heq : ∑ μ, ((2 : ℝ) • torusCutoff W r x z -
      torusCutoff W r x (z + Pi.single μ 1) - torusCutoff W r x (z + -Pi.single μ 1)) =
      -(∑ μ, (torusCutoff W r x (z + Pi.single μ 1) +
        torusCutoff W r x (z + Pi.single μ (-1)) - 2 * torusCutoff W r x z)) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro μ _
    rw [← Pi.single_neg]
    simp only [smul_eq_mul]
    ring
  rw [heq, abs_neg]
  exact (abs_sum_torusCutoff_second_le hW r x z).trans_eq (by ring)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cutoff commutator is supported away from the heat-kernel pole, including at scale
one and on a small torus. This supplies the actual annular support in rs17 (51.18c). -/
theorem torusCutoff_laplacian_commutator_eq_zero {m : ℕ} (hm : 0 < m)
    (u : (ι → ZMod n) → E) (x z : ι → ZMod n) (hz : torusDist x z < (m : ℝ) / 2) :
    latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1
        (torusCutoff m (3 * m) x • u) z -
      torusCutoff m (3 * m) x z •
        latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 u z = 0 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hflat (y : ι → ZMod n) (hy : torusDist x y ≤ 2 * m) :
      torusCutoff m (3 * m) x y = 1 := by
    apply torusCutoff_eq_one hm
    have hcast : ((m - 1 : ℕ) : ℝ) = m - 1 := by
      rw [Nat.cast_sub hm, Nat.cast_one]
    rw [hcast, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hχz := hflat z (by linarith)
  have hχp (μ : ι) : torusCutoff m (3 * m) x (z + Pi.single μ 1) = 1 := by
    apply hflat
    have := (torusDist_triangle x z (z + Pi.single μ 1)).trans
      (add_le_add le_rfl (torusDist_add_single_le z μ))
    linarith
  have hχm (μ : ι) : torusCutoff m (3 * m) x (z + -Pi.single μ 1) = 1 := by
    apply hflat
    have hd : torusDist z (z + -Pi.single μ 1) ≤ 1 := by
      have hd' := torusDist_add_single_le (M := n) (z + -Pi.single μ 1) μ
      rw [add_assoc, neg_add_cancel, add_zero, torusDist_comm] at hd'
      exact hd'
    have := (torusDist_triangle x z (z + -Pi.single μ 1)).trans (add_le_add le_rfl hd)
    linarith
  simp only [latticeLaplacianCLM_apply, one_pow, inv_one, one_smul, Pi.smul_apply']
  simp_rw [hχz, hχp, hχm, one_smul]
  exact sub_self _

/-- The cutoff commutator is controlled by value and first-gradient energies on its enlarged
support. The estimate uses the existing smoothed window and holds at every positive scale. -/
theorem sqrt_sum_norm_sq_torusCutoff_commutator_le {m : ℕ} (hm : 0 < m)
    (u : (ι → ZMod n) → E) (x : ι → ZMod n) :
    let χ := torusCutoff m (3 * m) x
    let Δ := latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1
    let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 2) * (m : ℝ))
    Real.sqrt (∑ z, ‖(Δ (χ • u) - χ • Δ u) z‖ ^ 2) ≤
      (2 * Fintype.card ι / (m : ℝ) ^ 2) * Real.sqrt (∑ z ∈ P, ‖u z‖ ^ 2) +
        2 / m * ∑ μ, Real.sqrt (∑ z ∈ P,
          ‖latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ u z‖ ^ 2) := by
  dsimp only
  let χ := torusCutoff m (3 * m) x
  let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 2) * (m : ℝ))
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hχ (z : ι → ZMod n) (hz : χ z ≠ 0) : torusDist x z ≤ 4 * Fintype.card ι * m := by
    have hs := torusDist_le_of_torusCutoff_ne_zero hz
    have hcast : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    push_cast at hs
    rw [hcast] at hs
    have hd : (0 : ℝ) ≤ Fintype.card ι := by positivity
    nlinarith
  have hzero (y : ι → ZMod n) (hy : y ∉ P) (z : ι → ZMod n)
      (hz : torusDist y z ≤ 1) : χ z = 0 := by
    by_contra hn
    have hdist : (4 * Fintype.card ι + 2) * (m : ℝ) < torusDist x y := by
      simpa only [P, mem_filter, mem_univ, true_and, not_le] using hy
    have hs := hχ z hn
    have ht := torusDist_triangle x z y
    rw [torusDist_comm z y] at ht
    linarith
  have hminus (y : ι → ZMod n) (μ : ι) : torusDist y (y + -Pi.single μ 1) ≤ 1 := by
    have hd := torusDist_add_single_le (M := n) (y + -Pi.single μ 1) μ
    rw [add_assoc, neg_add_cancel, add_zero, torusDist_comm] at hd
    exact hd
  have hΔzero (y : ι → ZMod n) (hy : y ∉ P) :
      latticeLaplacianCLM ℝ (Pi.single · 1 : ι → ι → ZMod n) 1 χ y = 0 := by
    have hy0 := hzero y hy y (by rw [torusDist_self]; norm_num)
    have hp := fun μ ↦ hzero y hy _ (torusDist_add_single_le (M := n) y μ)
    have hm' := fun μ ↦ hzero y hy _ (hminus y μ)
    simp only [latticeLaplacianCLM_apply, one_pow, inv_one, hy0, hp, hm',
      smul_zero, sub_self, sum_const_zero]
  have hDzero (μ : ι) (y : ι → ZMod n) (hy : y ∉ P) :
      latticeDerivCLM ℝ (Pi.single · 1 : ι → ι → ZMod n) 1 μ χ y = 0 := by
    have hy0 := hzero y hy y (by rw [torusDist_self]; norm_num)
    have hp := hzero y hy _ (torusDist_add_single_le (M := n) y μ)
    simp only [latticeDerivCLM_apply, inv_one, one_smul, hy0, hp, sub_self]
  have hmul (a : (ι → ZMod n) → ℝ) (v : (ι → ZMod n) → E) (A : ℝ) (hA : 0 ≤ A)
      (ha : ∀ z, |a z| ≤ A) (hs : ∀ z, z ∉ P → a z = 0) :
      Real.sqrt (∑ z, (|a z| * ‖v z‖) ^ 2) ≤ A * Real.sqrt (∑ z ∈ P, ‖v z‖ ^ 2) := by
    have heq : ∑ z, (|a z| * ‖v z‖) ^ 2 = ∑ z ∈ P, (|a z| * ‖v z‖) ^ 2 := by
      symm
      exact sum_subset (subset_univ P) fun z _ hz ↦ by simp only [hs z hz, abs_zero,
        zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [heq]
    calc
      _ ≤ Real.sqrt (A ^ 2 * ∑ z ∈ P, ‖v z‖ ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [mul_sum]
        apply sum_le_sum
        intro z _
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha z) 2)
          (sq_nonneg _)
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA]
  have hΔ := hmul (latticeLaplacianCLM ℝ (Pi.single · 1 : ι → ι → ZMod n) 1 χ) u
    (2 * Fintype.card ι / (m : ℝ) ^ 2) (by positivity)
    (abs_latticeLaplacianCLM_torusCutoff_le hm (3 * m) x) hΔzero
  have hD (μ : ι) := hmul
    (latticeDerivCLM ℝ (Pi.single · 1 : ι → ι → ZMod n) 1 μ χ)
    (latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ u)
    ((m : ℝ)⁻¹) (by positivity) (fun z ↦ abs_latticeDerivCLM_torusCutoff_le hm (3 * m) x z μ)
    (hDzero μ)
  have hs := sqrt_sum_norm_sq_latticeLaplacianCLM_commutator_le
    (Pi.single · 1 : ι → ι → ZMod n) 1 χ u
  refine hs.trans ((add_le_add hΔ (mul_le_mul_of_nonneg_left
    (sum_le_sum fun μ _ ↦ hD μ) (by norm_num))).trans_eq ?_)
  rw [← mul_sum]
  simp only [div_eq_mul_inv]
  ring

variable [CompleteSpace E]

/-- A parity-free interior estimate from the equation and the actual cutoff commutator.
Both output orders retain their heat-row scale. The equation enters only through values of
`χ Δu`; no difference of that source is used. Nonflat substitution is in
`MultiscaleGaugeInterior` and weighted absorption in `MultiscaleGauge`. The mixed Landau
endpoint remains owed in Divergences row REG-X. -/
theorem norm_and_norm_latticeDerivCLM_le_of_torusCutoff {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (u : (ι → ZMod n) → E) (x : ι → ZMod n) :
    let χ := torusCutoff m (3 * m) x
    let Δ := latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1
    let A := Real.sqrt (∑ z, ‖(χ • u) z‖ ^ 2)
    let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 2) * (m : ℝ))
    let B := (2 * Fintype.card ι / (m : ℝ) ^ 2) * Real.sqrt (∑ z ∈ P, ‖u z‖ ^ 2) +
      2 / m * ∑ μ, Real.sqrt (∑ z ∈ P,
        ‖latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ u z‖ ^ 2)
    ‖u x‖ ≤ Real.sqrt (5 ^ Fintype.card ι / (m : ℝ) ^ Fintype.card ι) * A +
      (m : ℝ) ^ 2 * ‖χ • Δ u‖ +
      Real.sqrt ((Fintype.card ι)! * 160 ^ Fintype.card ι * (m : ℝ) ^ 4 /
        (m : ℝ) ^ Fintype.card ι) * B ∧
    ∀ μ : ι, ‖latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ u x‖ ≤
      Real.sqrt (15 * 20 ^ Fintype.card ι / (m : ℝ) ^ (Fintype.card ι + 2)) * A +
      2 * m * ‖χ • Δ u‖ +
      Real.sqrt (444 * (Fintype.card ι + 2)! * 320 ^ Fintype.card ι * (m : ℝ) ^ 4 /
        (m : ℝ) ^ (Fintype.card ι + 2)) * B := by
  dsimp only
  let χ := torusCutoff m (3 * m) x
  let Δ := latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1
  let K := ∫ t in (0 : ℝ)..(m : ℝ) ^ 2, exp ((-t) • Δ)
  let P := exp ((-((m : ℝ) ^ 2)) • Δ)
  let f := χ • Δ u
  let J := Δ (χ • u) - f
  let S := univ.filter (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 2) * (m : ℝ))
  let B := (2 * Fintype.card ι / (m : ℝ) ^ 2) * Real.sqrt (∑ z ∈ S, ‖u z‖ ^ 2) +
    2 / m * ∑ μ, Real.sqrt (∑ z ∈ S,
      ‖latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ u z‖ ^ 2)
  have hJnorm : Real.sqrt (∑ z ∈ univ.filter (fun z ↦ (m : ℝ) / 2 ≤ torusDist x z),
      ‖J z‖ ^ 2) ≤ B := by
    calc
      _ ≤ Real.sqrt (∑ z, ‖J z‖ ^ 2) := Real.sqrt_le_sqrt
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
      _ ≤ _ := sqrt_sum_norm_sq_torusCutoff_commutator_le hm u x
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hcast : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hχx : χ x = 1 := by
    apply torusCutoff_eq_one hm
    rw [torusDist_self, zero_add, hcast, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hχp (μ : ι) : χ (x + Pi.single μ 1) = 1 := by
    apply torusCutoff_eq_one hm
    rw [hcast, Nat.cast_mul, Nat.cast_ofNat]
    have := torusDist_add_single_le (M := n) x μ
    linarith
  have hfar : ∀ z, J z ≠ 0 → (m : ℝ) / 2 ≤ torusDist x z := by
    intro z hz
    by_contra hn
    exact hz (torusCutoff_laplacian_commutator_eq_zero hm u x z (lt_of_not_ge hn))
  have hrec : P (χ • u) + K f + K J = χ • u := by
    have heq := exp_add_intervalIntegral_latticeLaplacian_apply
      (Pi.single · 1 : ι → ι → ZMod n) 1 ((m : ℝ) ^ 2) (χ • u)
    have hJ : Δ (χ • u) = f + J := by dsimp only [J]; abel
    change P (χ • u) + K (Δ (χ • u)) = χ • u at heq
    rwa [hJ, map_add, ← add_assoc] at heq
  have hval : ‖u x‖ ≤ ‖P (χ • u) x‖ + ‖K f x‖ + ‖K J x‖ := by
    have hx := congrFun hrec x
    simp only [Pi.add_apply, Pi.smul_apply', hχx, one_smul] at hx
    rw [← hx]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
  have hsource := norm_intervalIntegral_exp_apply_le (by positivity : 0 ≤ (m : ℝ) ^ 2)
    f (fun z ↦ norm_le_pi_norm f z) x
  constructor
  · exact hval.trans (add_le_add
      (add_le_add (norm_exp_latticeLaplacianCLM_apply_le_sqrt_sum hm1 hmn' (χ • u) x)
        hsource) ((norm_intervalIntegral_exp_apply_le_of_far hm1 hmn' J x hfar).trans
          (mul_le_mul_of_nonneg_left hJnorm (Real.sqrt_nonneg _))))
  · intro μ
    let D := latticeDerivCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 μ
    have hDχ : D (χ • u) x = D u x := by
      simp only [D, latticeDerivCLM_apply, inv_one, one_smul, Pi.smul_apply',
        hχx, hχp, one_smul]
    have hx := congrArg (fun v ↦ D v x) hrec
    simp only [map_add, Pi.add_apply, hDχ] at hx
    have hbound : ‖D u x‖ ≤ ‖D (P (χ • u)) x‖ + ‖D (K f) x‖ + ‖D (K J) x‖ := by
      rw [← hx]
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
    have hs := norm_latticeDerivCLM_intervalIntegral_exp_apply_le
      (by positivity : 0 ≤ (m : ℝ) ^ 2) f (fun z ↦ norm_le_pi_norm f z) x μ
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ m)] at hs
    exact hbound.trans (add_le_add
      (add_le_add (norm_latticeDerivCLM_exp_apply_le_sqrt_sum hm1 hmn' (χ • u) x μ) hs)
      ((norm_latticeDerivCLM_intervalIntegral_exp_apply_le_of_far hm1 hmn' J x hfar μ).trans
        (mul_le_mul_of_nonneg_left hJnorm (Real.sqrt_nonneg _))))

/-- The actual cutoff preserves local value and differential bounds on a cochain.
The differential loses one cutoff difference per active direction. Values outside the
displayed patch and individual differences of the cochain are unrestricted. -/
theorem norm_and_norm_coboundary_torusCutoff_smul_le
    {ι E : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (hm : 0 < m)
    (k : ℕ) (h : CubicalCell (ι → ZMod n) ι k → E) (x : ι → ZMod n)
    {H F : ℝ} (hH : 0 ≤ H) (hF : 0 ≤ F)
    (hh : ∀ c, torusDist x c.site ≤ (4 * Fintype.card ι + 2) * (m : ℝ) → ‖h c‖ ≤ H)
    (hdh : ∀ c, torusDist x c.site ≤ (4 * Fintype.card ι + 2) * (m : ℝ) →
      ‖CubicalCochain.coboundary (Pi.single · 1) k h c‖ ≤ F) :
    let χ := torusCutoff m (3 * m) x
    let v := fun c : CubicalCell (ι → ZMod n) ι k ↦ χ c.site • h c
    ‖v‖ ≤ H ∧ ‖CubicalCochain.coboundary (Pi.single · 1) k v‖ ≤
      F + (k + 1 : ℕ) * (m : ℝ)⁻¹ * H := by
  let χ := torusCutoff m (3 * m) x
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hχ (z : ι → ZMod n) : |χ z| ≤ 1 := by
    rw [abs_of_nonneg (torusCutoff_nonneg _ _ _ _)]
    exact torusCutoff_le_one hm _ _ _
  have hcut (z : ι → ZMod n) (hz : χ z ≠ 0) :
      torusDist x z ≤ 4 * Fintype.card ι * m := by
    have hs := torusDist_le_of_torusCutoff_ne_zero hz
    have hc : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    push_cast at hs
    rw [hc] at hs
    nlinarith
  have hshift (z : ι → ZMod n) (μ : ι) (hz : χ (z + Pi.single μ 1) ≠ χ z) :
      torusDist x (z + Pi.single μ 1) ≤ (4 * Fintype.card ι + 2) * (m : ℝ) := by
    by_cases hs : χ (z + Pi.single μ 1) = 0
    · have hz' : χ z ≠ 0 := by intro hn; exact hz (hs.trans hn.symm)
      have htri := (torusDist_triangle x z (z + Pi.single μ 1)).trans
        (add_le_add le_rfl (torusDist_add_single_le z μ))
      have := hcut z hz'
      nlinarith
    · have := hcut (z + Pi.single μ 1) hs
      nlinarith
  refine ⟨(pi_norm_le_iff_of_nonneg hH).2 fun c ↦ ?_,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ ?_⟩
  · change ‖χ c.site • h c‖ ≤ H
    by_cases hc : χ c.site = 0
    · simpa only [hc, zero_smul, norm_zero] using hH
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hχ _) (hh c (by have := hcut c.site hc; nlinarith))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul H)
  · have hmain : ‖χ c.site • CubicalCochain.coboundary (Pi.single · 1) k h c‖ ≤ F := by
      by_cases hc : χ c.site = 0
      · simpa only [hc, zero_smul, norm_zero] using hF
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hχ _) (hdh c (by have := hcut c.site hc; nlinarith))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul F)
    have hcomm := CubicalCochain.norm_coboundary_smul_site_sub_apply_le (Pi.single · 1) k χ h c
    have hsum : ∑ j ∈ (c.dirs : Finset ι), |χ (c.site + Pi.single j 1) - χ c.site| *
        ‖CubicalCochain.extend k h (c.site + Pi.single j 1) ((c.dirs : Finset ι).erase j)‖ ≤
        (k + 1 : ℕ) * (m : ℝ)⁻¹ * H := by
      calc
        _ ≤ ∑ _j ∈ (c.dirs : Finset ι), (m : ℝ)⁻¹ * H := by
          refine sum_le_sum fun j _ ↦ ?_
          by_cases hj : χ (c.site + Pi.single j 1) = χ c.site
          · simp only [hj, sub_self, abs_zero, zero_mul]
            positivity
          · have hext : ‖CubicalCochain.extend k h (c.site + Pi.single j 1)
                ((c.dirs : Finset ι).erase j)‖ ≤ H := by
              by_cases hI : #((c.dirs : Finset ι).erase j) = k
              · rw [CubicalCochain.extend_apply_of_card_eq _ _ hI]
                exact hh _ (hshift c.site j hj)
              · rw [CubicalCochain.extend_apply_of_card_ne _ _ hI, norm_zero]
                exact hH
            exact mul_le_mul (abs_torusCutoff_add_single_sub_le hm (3 * m) x c.site j)
              hext (norm_nonneg _) (by positivity)
        _ = _ := by rw [sum_const, Set.powersetCard.card_eq, nsmul_eq_mul]; ring
    calc
      _ ≤ ‖CubicalCochain.coboundary (Pi.single · 1) k
          (fun c ↦ χ c.site • h c) c -
          χ c.site • CubicalCochain.coboundary (Pi.single · 1) k h c‖ +
          ‖χ c.site • CubicalCochain.coboundary (Pi.single · 1) k h c‖ :=
        norm_le_norm_sub_add _ _
      _ ≤ (k + 1 : ℕ) * (m : ℝ)⁻¹ * H + F := add_le_add (hcomm.trans hsum) hmain
      _ = _ := add_comm _ _

end LatticeGauge

open Finset NormedSpace LatticeResolvent CubicalCell CubicalCochain
namespace LatticeGauge
variable {ι E : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local value and gradient estimates for a scalar equation with a divergence source.
The source gradient uses its curl through the integrated Hodge cancellation. The displayed
commutator `J` vanishes within half the observation scale, even on a small torus. Its energy
is kept explicit so a covariant patch estimate can supply it without a divergence bound. -/
theorem norm_and_norm_latticeDerivCLM_le_of_torusCutoff_codiff {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) (u f : (ι → ZMod n) → E)
    (h : CubicalCell (ι → ZMod n) ι 1 → E)
    (hu : latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 u =
      (fun z ↦ codiff (Pi.single · 1) 0 h (vertexEquiv z)) + f) (x : ι → ZMod n) :
    let d := Fintype.card ι
    let e : ι → ι → ZMod n := fun μ ↦ Pi.single μ 1
    let χ := torusCutoff m (3 * m) x
    let Δ := latticeLaplacianCLM E e 1
    let v := fun c : CubicalCell (ι → ZMod n) ι 1 ↦ χ c.site • h c
    let J := Δ (χ • u) - χ • Δ u +
      χ • (fun z ↦ codiff e 0 h (vertexEquiv z)) -
        (fun z ↦ codiff e 0 v (vertexEquiv z))
    let A := Real.sqrt (∑ z, ‖(χ • u) z‖ ^ 2)
    let B := Real.sqrt (∑ z, ‖J z‖ ^ 2)
    ‖u x‖ ≤ Real.sqrt (5 ^ d / (m : ℝ) ^ d) * A + 4 * d * m * ‖v‖ +
      (m : ℝ) ^ 2 * ‖χ • f‖ +
      Real.sqrt (d.factorial * 160 ^ d * (m : ℝ) ^ 4 / (m : ℝ) ^ d) * B ∧
    ∀ μ, ‖latticeDerivCLM E e 1 μ u x‖ ≤
      Real.sqrt (15 * 20 ^ d / (m : ℝ) ^ (d + 2)) * A +
      (2 * ‖v‖ + 4 * (d - 1 : ℕ) * m * ‖coboundary e 1 v‖) + 2 * m * ‖χ • f‖ +
      Real.sqrt (444 * (d + 2).factorial * 320 ^ d * (m : ℝ) ^ 4 /
        (m : ℝ) ^ (d + 2)) * B := by
  dsimp only
  let e : ι → ι → ZMod n := fun μ ↦ Pi.single μ 1
  let χ := torusCutoff m (3 * m) x
  let Δ := latticeLaplacianCLM E e 1
  let K := ∫ t in (0 : ℝ)..(m : ℝ) ^ 2, exp ((-t) • Δ)
  let P := exp ((-((m : ℝ) ^ 2)) • Δ)
  let v := fun c : CubicalCell (ι → ZMod n) ι 1 ↦ χ c.site • h c
  let δv := fun z ↦ codiff e 0 v (vertexEquiv z)
  let J := Δ (χ • u) - χ • Δ u +
    χ • (fun z ↦ codiff e 0 h (vertexEquiv z)) - δv
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hflat (z : ι → ZMod n) (hz : torusDist x z ≤ 2 * m) : χ z = 1 := by
    apply torusCutoff_eq_one hm
    have hc : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    rw [hc, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have hχx : χ x = 1 := hflat x (by rw [torusDist_self]; positivity)
  have hχp (μ : ι) : χ (x + e μ) = 1 := by
    apply hflat
    exact (torusDist_add_single_le x μ).trans (by linarith)
  have hfar : ∀ z, J z ≠ 0 → (m : ℝ) / 2 ≤ torusDist x z := by
    intro z hz
    by_contra hn
    have hnear : torusDist x z < (m : ℝ) / 2 := lt_of_not_ge hn
    have hχz := hflat z (by linarith)
    have hχm (μ : ι) : χ (z - e μ) = 1 := by
      have hd := torusDist_add_single_le (M := n) (z - e μ) μ
      rw [sub_add_cancel, torusDist_comm] at hd
      exact hflat _ ((torusDist_triangle x z _).trans (add_le_add le_rfl hd) |>.trans
        (by linarith))
    have hδ : δv z = codiff e 0 h (vertexEquiv z) := by
      change codiff e 0 v (vertexEquiv z) = codiff e 0 h (vertexEquiv z)
      rw [CubicalCochain.codiff_zero_apply, CubicalCochain.codiff_zero_apply]
      simp only [v, linkEquiv_apply, hχz, hχm, one_smul]
    apply hz
    have hcomm := torusCutoff_laplacian_commutator_eq_zero hm u x z hnear
    change (Δ (χ • u) - χ • Δ u) z = 0 at hcomm
    simp only [J, Pi.sub_apply, Pi.add_apply, Pi.smul_apply', hχz, one_smul, hδ]
    simpa only [Pi.sub_apply, Pi.smul_apply', hχz, one_smul, add_sub_cancel_right] using hcomm
  have hJnorm : Real.sqrt (∑ z ∈ univ.filter (fun z ↦ (m : ℝ) / 2 ≤ torusDist x z),
      ‖J z‖ ^ 2) ≤ Real.sqrt (∑ z, ‖J z‖ ^ 2) := Real.sqrt_le_sqrt
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _)
  have hrec : P (χ • u) + K δv + K (χ • f) + K J = χ • u := by
    have hΔ : Δ (χ • u) = δv + χ • f + J := by
      dsimp only [J]
      rw [show Δ u = (fun z ↦ codiff e 0 h (vertexEquiv z)) + f from hu, smul_add]
      abel
    have heq := exp_add_intervalIntegral_latticeLaplacian_apply e 1 ((m : ℝ) ^ 2) (χ • u)
    change P (χ • u) + K (Δ (χ • u)) = χ • u at heq
    rwa [hΔ, map_add, map_add, ← add_assoc, ← add_assoc] at heq
  let K₀ := ∫ t in (0 : ℝ)..(m : ℝ) ^ 2,
    exp ((-t) • (hodgeLaplacianₗ ℝ (R := E) e 0).toContinuousLinearMap)
  have hK (z : ι → ZMod n) : K δv z = K₀ (codiff e 0 v) (vertexEquiv z) := by
    rw [intervalIntegral_exp_hodgeLaplacian_apply]
    rfl
  have hD (μ : ι) : latticeDerivCLM E e 1 μ (K δv) x =
      coboundary e 0 (K₀ (codiff e 0 v)) (linkEquiv (x, μ)) := by
    rw [latticeDerivCLM_apply, coboundary_zero_apply, inv_one, one_smul, hK, hK]
  obtain ⟨hval, hgrad⟩ := norm_intervalIntegral_exp_hodgeLaplacian_codiff_le_torus
    (by positivity : (0 : ℝ) ≤ m) v
  have hsource := norm_intervalIntegral_exp_apply_le (sq_nonneg (m : ℝ))
    (χ • f) (fun z ↦ norm_le_pi_norm (χ • f) z) x
  have hbound : ‖u x‖ ≤ ‖P (χ • u) x‖ + ‖K δv x‖ + ‖K (χ • f) x‖ + ‖K J x‖ := by
    have hx := congrFun hrec x
    simp only [Pi.add_apply, Pi.smul_apply', hχx, one_smul] at hx
    rw [← hx]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  constructor
  · refine hbound.trans (add_le_add (add_le_add
      (add_le_add (norm_exp_latticeLaplacianCLM_apply_le_sqrt_sum hm1 hmn' (χ • u) x)
        ?_) hsource) ?_)
    · rw [hK]
      exact hval x
    · exact (norm_intervalIntegral_exp_apply_le_of_far hm1 hmn' J x hfar).trans
        (mul_le_mul_of_nonneg_left hJnorm (Real.sqrt_nonneg _))
  · intro μ
    let D := latticeDerivCLM E e 1 μ
    have hDχ : D (χ • u) x = D u x := by
      simp only [D, latticeDerivCLM_apply, inv_one, one_smul, Pi.smul_apply',
        hχx, hχp, one_smul]
    have hx := congrArg (fun w ↦ D w x) hrec
    simp only [map_add, Pi.add_apply, hDχ] at hx
    have hbound : ‖D u x‖ ≤
        ‖D (P (χ • u)) x‖ + ‖D (K δv) x‖ + ‖D (K (χ • f)) x‖ + ‖D (K J) x‖ := by
      rw [← hx]
      exact (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    have hs := norm_latticeDerivCLM_intervalIntegral_exp_apply_le
      (sq_nonneg (m : ℝ)) (χ • f) (fun z ↦ norm_le_pi_norm (χ • f) z) x μ
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ m)] at hs
    refine hbound.trans (add_le_add (add_le_add
      (add_le_add (norm_latticeDerivCLM_exp_apply_le_sqrt_sum hm1 hmn' (χ • u) x μ) ?_) hs) ?_)
    · rw [show D (K δv) x = _ from hD μ]
      exact hgrad (linkEquiv (x, μ))
    · exact (norm_latticeDerivCLM_intervalIntegral_exp_apply_le_of_far hm1 hmn' J x hfar μ).trans
        (mul_le_mul_of_nonneg_left hJnorm (Real.sqrt_nonneg _))

/-- The source part of the annular cutoff error uses only local one-form energy. The
incoming support fits in the same enlarged patch as the Laplacian cutoff commutator. -/
theorem sqrt_sum_norm_sq_torusCutoff_codiff_commutator_le
    {ι E : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (hm : 0 < m)
    (h : CubicalCell (ι → ZMod n) ι 1 → E) (x : ι → ZMod n) :
    let e : ι → ι → ZMod n := fun μ ↦ Pi.single μ 1
    let χ := torusCutoff m (3 * m) x
    let v := fun c : CubicalCell (ι → ZMod n) ι 1 ↦ χ c.site • h c
    let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 2) * (m : ℝ))
    Real.sqrt (∑ z, ‖χ z • CubicalCochain.codiff e 0 h (CubicalCell.vertexEquiv z) -
        CubicalCochain.codiff e 0 v (CubicalCell.vertexEquiv z)‖ ^ 2) ≤
      (m : ℝ)⁻¹ * ∑ μ, Real.sqrt (∑ z ∈ P, ‖h (CubicalCell.linkEquiv (z, μ))‖ ^ 2) := by
  dsimp only
  let χ := torusCutoff m (3 * m) x
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcut (z : ι → ZMod n) (hz : χ z ≠ 0) :
      torusDist x z ≤ 4 * Fintype.card ι * m := by
    have hs := torusDist_le_of_torusCutoff_ne_zero hz
    have hc : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    push_cast at hs
    rw [hc] at hs
    nlinarith
  apply CubicalCochain.sqrt_sum_norm_sq_codiff_smul_site_sub_le_of_support
    (Pi.single · 1) χ h _ (by positivity)
  · intro z μ
    have hderiv := abs_latticeDerivCLM_torusCutoff_le hm (3 * m) x
      (z - Pi.single μ 1) μ
    simpa only [latticeDerivCLM_apply, inv_one, one_smul, sub_add_cancel] using hderiv
  · intro z μ hz
    apply mem_filter.2 ⟨mem_univ _, ?_⟩
    by_cases hinc : χ (z - Pi.single μ 1) = 0
    · have hzχ : χ z ≠ 0 := by intro hn; exact hz (hn.trans hinc.symm)
      have hs := hcut z hzχ
      have hd := torusDist_add_single_le (M := n) (z - Pi.single μ 1) μ
      rw [sub_add_cancel, torusDist_comm] at hd
      have htri := torusDist_triangle x z (z - Pi.single μ 1)
      nlinarith
    · have hs := hcut (z - Pi.single μ 1) hinc
      nlinarith

omit [FiniteDimensional ℝ E] in
/-- The combined annular error in the mixed heat identity has a local energy bound.
Only first differences of the solution and values of the bond source occur. -/
theorem sqrt_sum_norm_sq_torusCutoff_mixed_commutator_le {m : ℕ} (hm : 0 < m)
    (u : (ι → ZMod n) → E) (h : CubicalCell (ι → ZMod n) ι 1 → E)
    (x : ι → ZMod n) :
    let e : ι → ι → ZMod n := fun μ ↦ Pi.single μ 1
    let χ := torusCutoff m (3 * m) x
    let Δ := latticeLaplacianCLM E e 1
    let v := fun c : CubicalCell (ι → ZMod n) ι 1 ↦ χ c.site • h c
    let J := (Δ (χ • u) - χ • Δ u) +
      ((fun z ↦ χ z • CubicalCochain.codiff e 0 h (CubicalCell.vertexEquiv z)) -
        (fun z ↦ CubicalCochain.codiff e 0 v (CubicalCell.vertexEquiv z)))
    let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 2) * (m : ℝ))
    Real.sqrt (∑ z, ‖J z‖ ^ 2) ≤
      (2 * Fintype.card ι / (m : ℝ) ^ 2) * Real.sqrt (∑ z ∈ P, ‖u z‖ ^ 2) +
        2 / m * ∑ μ, Real.sqrt (∑ z ∈ P, ‖latticeDerivCLM E e 1 μ u z‖ ^ 2) +
        (m : ℝ)⁻¹ * ∑ μ, Real.sqrt (∑ z ∈ P, ‖h (CubicalCell.linkEquiv (z, μ))‖ ^ 2) := by
  let e : ι → ι → ZMod n := fun μ ↦ Pi.single μ 1
  let χ := torusCutoff m (3 * m) x
  let Δ := latticeLaplacianCLM E e 1
  let A := Δ (χ • u) - χ • Δ u
  let v := fun c : CubicalCell (ι → ZMod n) ι 1 ↦ χ c.site • h c
  let B := (fun z ↦ χ z • CubicalCochain.codiff e 0 h (CubicalCell.vertexEquiv z)) -
    (fun z ↦ CubicalCochain.codiff e 0 v (CubicalCell.vertexEquiv z))
  have ht := norm_add_le (WithLp.toLp 2 A : PiLp 2 (fun _ : ι → ZMod n ↦ E))
    (WithLp.toLp 2 B)
  have htriangle : Real.sqrt (∑ z, ‖(A + B) z‖ ^ 2) ≤
      Real.sqrt (∑ z, ‖A z‖ ^ 2) + Real.sqrt (∑ z, ‖B z‖ ^ 2) := by
    simpa only [PiLp.norm_eq_of_L2, PiLp.add_apply, PiLp.toLp_apply, Pi.add_apply] using ht
  exact htriangle.trans (add_le_add (sqrt_sum_norm_sq_torusCutoff_commutator_le hm u x)
    (sqrt_sum_norm_sq_torusCutoff_codiff_commutator_le hm h x))

/-- Local Hilbert energies imply the scale-sharp value estimate for a codifferential
source. Only the value half of the heat estimate is used, so the source needs no curl bound.
The powers of the patch volume cancel explicitly against the heat coefficients. -/
theorem norm_le_of_torusCutoff_codiff_local_energy {m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (u f : (ι → ZMod n) → E) (h : CubicalCell (ι → ZMod n) ι 1 → E)
    (hu : latticeLaplacianCLM E (Pi.single · 1 : ι → ι → ZMod n) 1 u =
      (fun z ↦ CubicalCochain.codiff (Pi.single · 1) 0 h (CubicalCell.vertexEquiv z)) + f)
    (x : ι → ZMod n) (A B H S F : ℝ) :
    let d := Fintype.card ι
    let e : ι → ι → ZMod n := fun μ ↦ Pi.single μ 1
    let χ := torusCutoff m (3 * m) x
    let P := univ.filter (fun z ↦ torusDist x z ≤ (4 * d + 2) * (m : ℝ))
    Real.sqrt (∑ z ∈ P, ‖u z‖ ^ 2) ≤ A * m * Real.sqrt ((m : ℝ) ^ d) →
    (∀ μ, Real.sqrt (∑ z ∈ P, ‖latticeDerivCLM E e 1 μ u z‖ ^ 2) ≤
      B * Real.sqrt ((m : ℝ) ^ d)) →
    ‖fun c : CubicalCell (ι → ZMod n) ι 1 ↦ χ c.site • h c‖ ≤ H →
    (∀ μ, Real.sqrt (∑ z ∈ P, ‖h (CubicalCell.linkEquiv (z, μ))‖ ^ 2) ≤
      S * Real.sqrt ((m : ℝ) ^ d)) →
    ‖χ • f‖ ≤ F / m →
    ‖u x‖ ≤ (Real.sqrt (5 ^ d : ℝ) * A + 4 * d * H + F +
      Real.sqrt (d.factorial * 160 ^ d : ℝ) * d * (2 * A + 2 * B + S)) * m := by
  intro d e χ P hU hD hH hS hF
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : 0 < Real.sqrt ((m : ℝ) ^ d) := Real.sqrt_pos.2 (pow_pos hm0 _)
  have hχU : Real.sqrt (∑ z, ‖(χ • u) z‖ ^ 2) ≤ A * m * Real.sqrt ((m : ℝ) ^ d) := by
    refine (Real.sqrt_le_sqrt ?_).trans hU
    rw [sum_filter]
    refine sum_le_sum fun z _ ↦ ?_
    by_cases hz : z ∈ P
    · rw [ite_eq_left (mem_filter.1 hz).2]
      apply pow_le_pow_left₀ (norm_nonneg _)
      rw [Pi.smul_apply', norm_smul,
        Real.norm_of_nonneg (torusCutoff_nonneg m (3 * m) x z)]
      exact mul_le_of_le_one_left (norm_nonneg _) (torusCutoff_le_one hm _ _ _)
    · have hχ : χ z = 0 := by
        by_contra hn
        have hb := torusDist_le_of_torusCutoff_ne_zero hn
        have hc : ((3 * m + (m - 1) : ℕ) : ℝ) ≤ 4 * m := by
          exact_mod_cast (show 3 * m + (m - 1) ≤ 4 * m by omega)
        apply hz
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        exact hb.trans ((mul_le_mul_of_nonneg_left hc hd).trans (by nlinarith only [hm0]))
      simp only [Pi.smul_apply', hχ, zero_smul, norm_zero, zero_pow two_ne_zero,
        ite_eq_right (fun hh ↦ hz (mem_filter.2 ⟨mem_univ _, hh⟩))]
      exact le_rfl
  have hDsum : ∑ μ, Real.sqrt (∑ z ∈ P, ‖latticeDerivCLM E e 1 μ u z‖ ^ 2) ≤
      d * (B * Real.sqrt ((m : ℝ) ^ d)) := by
    calc
      _ ≤ ∑ _μ : ι, B * Real.sqrt ((m : ℝ) ^ d) := sum_le_sum fun μ _ ↦ hD μ
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hSsum : ∑ μ, Real.sqrt (∑ z ∈ P, ‖h (CubicalCell.linkEquiv (z, μ))‖ ^ 2) ≤
      d * (S * Real.sqrt ((m : ℝ) ^ d)) := by
    calc
      _ ≤ ∑ _μ : ι, S * Real.sqrt ((m : ℝ) ^ d) := sum_le_sum fun μ _ ↦ hS μ
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hJ := sqrt_sum_norm_sq_torusCutoff_mixed_commutator_le hm u h x
  have hheat := (norm_and_norm_latticeDerivCLM_le_of_torusCutoff_codiff hm hmn u f h hu x).1
  have hJ' : Real.sqrt (∑ z, ‖((latticeLaplacianCLM E e 1 (χ • u) -
      χ • latticeLaplacianCLM E e 1 u) +
      ((fun z ↦ χ z • CubicalCochain.codiff e 0 h (CubicalCell.vertexEquiv z)) -
        fun z ↦ CubicalCochain.codiff e 0
          (fun c : CubicalCell (ι → ZMod n) ι 1 ↦ χ c.site • h c)
            (CubicalCell.vertexEquiv z))) z‖ ^ 2) ≤
        (d * (2 * A + 2 * B + S)) * Real.sqrt ((m : ℝ) ^ d) / m := by
    refine hJ.trans ((add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hU (by positivity))
        (mul_le_mul_of_nonneg_left hDsum (by positivity)))
      (mul_le_mul_of_nonneg_left hSsum (by positivity))).trans_eq ?_)
    field_simp
    ring
  simp only [← add_sub_assoc] at hJ'
  refine hheat.trans (le_trans
    (show Real.sqrt (5 ^ d / (m : ℝ) ^ d) * Real.sqrt (∑ z, ‖(χ • u) z‖ ^ 2) +
        4 * d * m * ‖fun c : CubicalCell (ι → ZMod n) ι 1 ↦ χ c.site • h c‖ +
        (m : ℝ) ^ 2 * ‖χ • f‖ + _ ≤
      Real.sqrt (5 ^ d / (m : ℝ) ^ d) * (A * m * Real.sqrt ((m : ℝ) ^ d)) +
        4 * d * m * H + (m : ℝ) ^ 2 * (F / m) +
        Real.sqrt (d.factorial * 160 ^ d * (m : ℝ) ^ 4 / (m : ℝ) ^ d) *
          ((d * (2 * A + 2 * B + S)) * Real.sqrt ((m : ℝ) ^ d) / m) from by
      gcongr
      exact hJ') (le_of_eq ?_))
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity),
    show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  field_simp

end LatticeGauge
