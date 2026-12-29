/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockAverageCurvature
public import GibbsMeasure.Model.LatticeGauge.TorusCutoff

/-!
# A cut-off linear potential of a constant curvature on the torus

On the torus `(ℤ/n)^ι` no field has a constant nonzero curvature: a periodic field has zero total
flux in every plane (`sum_mul_curl_eq_zero`). The local curvature bound
`exists_abs_curl_sub_le_of_isMin` therefore needs a field `A₀` with `curl A₀ = f` near a point
`p₀` and `|curl A₀ - f| ≤ M` everywhere, and its error is relative to `|f|` only if `M = O(|f|)`.
This file supplies such a field with `M = (6 d + 3) F`, `d = #ι`, `F ≥ |f_{μν}|`, for every radius
`D ≥ 1` and every torus of side `n ≥ 2 (3 d D + 2)` (`curl_cutoffPotential_eq_and_abs_sub_le`):

* the **linear potential** `a(x, μ) = ∑_{κ < μ} f_{κμ} (x - p₀)_κ` (`curvaturePotential`), the
  coordinates of `x - p₀` read in `(-n/2, n/2]` (`torusOffset`); away from the seam its curvature
  is `f` (`curl_curvaturePotential`), and `|a(x, μ)| ≤ F |x - p₀|₁`;
* the carrier's **smooth cutoff** `χ = torusCutoff D (2D) p₀` (`TorusCutoff.lean`), `1` within
  `D + 1` of `p₀`, `0` beyond `d (3D - 1)`, with first differences at most `D⁻¹`;
* the field `A₀ = χ a` (`cutoffPotential`). By the discrete product rule
  `curl A₀ = χ curl a + (∂χ) a`, and `|∂χ| |a| ≤ D⁻¹ F (d (3D - 1) + 1)` where `∂χ ≠ 0`.

With it the local curvature bound reads, for every minimiser `y` of `‖curl x‖²` under the
double-contour constraint `Q_W x = Q_W A₀`,
`|curl y(p) - f| ≤ (6 d + 3) F ∑_{m < k} K e^{-β D / L^m}`
(`exists_abs_curl_sub_le_of_isMin_cutoffPotential`).

**The coefficient step in evaluation form, Abelian quadratic part**
(`exists_abs_sum_mul_curl_sq_sub_le_of_isMin_cutoffPotential`). For a plaquette weight `c`
supported within `D/2` of `y₀`, the weighted quadratic plaquette action of the background is
`∑_p c(p) f(p)²` up to `(∑ |c|) ε (2F + ε)`, `ε = (6d+3) F ∑_{m<k} K e^{-β (D/2)/L^m}`. This is the
form in which [CA] uses Lemma 10.4 (iii) (the expansion (10.4:eq-typed-irrelevance-5) of the
counterterm family on the background), on the torus, where the exact identity is not available.
Not here: the non-Abelian background `exp (i H_k V)` beyond first order and the small-curvature
expansions of the plaquette action and of the stress density.
-/

@[expose] public section

noncomputable section

open Finset

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] (p₀ : ι → ZMod n)

/-- **The linear potential** of the constant curvature `f` around `p₀`, in the gauge
`a(x, μ) = ∑_{κ < μ} f_{κμ} (x - p₀)_κ`. -/
def curvaturePotential (f : ι → ι → ℝ) (l : LatticeLink (ι → ZMod n) ι) : ℝ :=
  ∑ κ with κ < l.dir, f κ l.dir * (torusOffset p₀ l.site κ : ℝ)

/-- **The cut-off linear potential** `A₀ = χ a`, `χ = torusCutoff D (2D) p₀`. -/
def cutoffPotential (f : ι → ι → ℝ) (D : ℕ) (l : LatticeLink (ι → ZMod n) ι) : ℝ :=
  torusCutoff D (2 * D) p₀ l.site * curvaturePotential p₀ f l

omit [Fintype ι] [LinearOrder ι] [NeZero n] in
theorem abs_torusOffset_eq (x : ι → ZMod n) (κ : ι) :
    |(torusOffset p₀ x κ : ℝ)| = (((x κ - p₀ κ).valMinAbs.natAbs : ℕ) : ℝ) := by
  rw [torusOffset, Nat.cast_natAbs, Int.cast_abs]

omit [LinearOrder ι] [NeZero n] in
theorem abs_torusOffset_le (x : ι → ZMod n) (κ : ι) :
    |(torusOffset p₀ x κ : ℝ)| ≤ torusDist p₀ x := by
  rw [abs_torusOffset_eq, torusDist_comm, torusDist]
  exact single_le_sum (f := fun ν ↦ (((x ν - p₀ ν).valMinAbs.natAbs : ℕ) : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ κ)

/-- **The linear potential has curvature `f` away from the seam.** -/
theorem curl_curvaturePotential (f : ι → ι → ℝ) (q : LatticePlaquette (ι → ZMod n) ι)
    (hq : 2 * (torusDist p₀ q.site + 1) ≤ n) :
    curl (Pi.single · 1) (curvaturePotential p₀ f) q = f q.dir1 q.dir2 := by
  have hlt := q.dir1_lt_dir2
  have hstep (μ : ι) : torusOffset p₀ (q.site + Pi.single μ 1) =
      torusOffset p₀ q.site + Pi.single μ 1 := by
    refine torusOffset_add_single p₀ q.site μ ?_
    have h1 := (le_abs_self _).trans (abs_torusOffset_le p₀ q.site μ)
    have h2 : (2 * ((q.site μ - p₀ μ).valMinAbs + 1) : ℝ) ≤ n := by
      simp only [torusOffset] at h1
      linarith
    exact_mod_cast h2
  rw [curl_apply]
  simp only [curvaturePotential, hstep, Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]
  have h1 : ∑ κ with κ < q.dir2, f κ q.dir2 * (((Pi.single q.dir1 1 : ι → ℤ) κ : ℤ) : ℝ) =
      f q.dir1 q.dir2 := by
    rw [sum_eq_single_of_mem q.dir1 (by simp [hlt]) fun κ _ hκ ↦ by
      simp [Pi.single_eq_of_ne hκ]]
    simp
  have h2 : ∑ κ with κ < q.dir1, f κ q.dir1 * (((Pi.single q.dir2 1 : ι → ℤ) κ : ℤ) : ℝ) = 0 :=
    sum_eq_zero fun κ hκ ↦ by
      have : κ ≠ q.dir2 := ((mem_filter.1 hκ).2.trans hlt).ne
      simp [Pi.single_eq_of_ne this]
  rw [h1, h2]
  ring

omit [NeZero n] in
/-- The linear potential is at most `F |x - p₀|₁`. -/
theorem abs_curvaturePotential_le (f : ι → ι → ℝ) {F : ℝ} (hF0 : 0 ≤ F)
    (hF : ∀ μ ν, |f μ ν| ≤ F) (l : LatticeLink (ι → ZMod n) ι) :
    |curvaturePotential p₀ f l| ≤ F * torusDist p₀ l.site := by
  calc |curvaturePotential p₀ f l|
      ≤ ∑ κ with κ < l.dir, |f κ l.dir * (torusOffset p₀ l.site κ : ℝ)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ κ with κ < l.dir, F * |(torusOffset p₀ l.site κ : ℝ)| := by
        refine sum_le_sum fun κ _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hF _ _) (abs_nonneg _)
    _ ≤ ∑ κ, F * |(torusOffset p₀ l.site κ : ℝ)| :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = F * torusDist p₀ l.site := by
        rw [← mul_sum, torusDist_comm, torusDist]
        congr 1
        exact sum_congr rfl fun κ _ ↦ abs_torusOffset_eq p₀ l.site κ

/-- A unit step moves the distance from `p₀` by at most one. -/
theorem torusDist_add_single_le_add_one (x : ι → ZMod n) (μ : ι) :
    torusDist p₀ (x + Pi.single μ 1) ≤ torusDist p₀ x + 1 := by
  have h := torusDist_add_single_le x μ
  have := torusDist_triangle p₀ x (x + Pi.single μ 1)
  linarith

theorem torusDist_le_add_single_add_one (x : ι → ZMod n) (μ : ι) :
    torusDist p₀ x ≤ torusDist p₀ (x + Pi.single μ 1) + 1 := by
  have h := torusDist_add_single_le x μ
  have := torusDist_triangle p₀ (x + Pi.single μ 1) x
  rw [torusDist_comm (x + Pi.single μ 1) x] at this
  linarith

/-- One difference term of the product rule: where the cutoff moves, the linear potential is at
most `F (d (3D - 1) + 1)`, and the cutoff moves by at most `D⁻¹`. -/
theorem abs_cutoff_sub_mul_curvaturePotential_le (f : ι → ι → ℝ) {F : ℝ} (hF0 : 0 ≤ F)
    (hF : ∀ μ ν, |f μ ν| ≤ F) {D : ℕ} (hD : 1 ≤ D) (x : ι → ZMod n) (μ ν : ι) :
    |(torusCutoff D (2 * D) p₀ (x + Pi.single μ 1) - torusCutoff D (2 * D) p₀ x) *
        curvaturePotential p₀ f ⟨x + Pi.single μ 1, ν⟩| ≤
      (3 * Fintype.card ι + 1) * F := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  set Δ := torusCutoff D (2 * D) p₀ (x + Pi.single μ 1) - torusCutoff D (2 * D) p₀ x
  by_cases hΔ : Δ = 0
  · rw [hΔ, zero_mul, abs_zero]; positivity
  -- where the cutoff moves, one of the two sites is in its support
  have hR : ((2 * D + (D - 1) : ℕ) : ℝ) = 3 * D - 1 := by
    rw [Nat.cast_add, Nat.cast_sub hD]; push_cast; ring
  have hsupp : torusDist p₀ (x + Pi.single μ 1) ≤ Fintype.card ι * (3 * D - 1) + 1 := by
    by_cases h1 : torusCutoff D (2 * D) p₀ (x + Pi.single μ 1) = 0
    · have h0 : torusCutoff D (2 * D) p₀ x ≠ 0 := fun h0 ↦ hΔ (by simp [Δ, h0, h1])
      have := torusDist_le_of_torusCutoff_ne_zero h0
      rw [hR] at this
      linarith [torusDist_add_single_le_add_one p₀ x μ]
    · have := torusDist_le_of_torusCutoff_ne_zero h1
      rw [hR] at this
      linarith
  have hd := abs_torusCutoff_add_single_sub_le (W := D) (by omega) (2 * D) p₀ x μ
  have ha := abs_curvaturePotential_le p₀ f hF0 hF ⟨x + Pi.single μ 1, ν⟩
  rw [abs_mul]
  calc |Δ| * |curvaturePotential p₀ f ⟨x + Pi.single μ 1, ν⟩|
      ≤ (D : ℝ)⁻¹ * (F * (Fintype.card ι * (3 * D - 1) + 1)) :=
        mul_le_mul hd (ha.trans (mul_le_mul_of_nonneg_left hsupp hF0)) (abs_nonneg _)
          (by positivity)
    _ ≤ (3 * Fintype.card ι + 1) * F := by
        rw [inv_mul_le_iff₀ hD0]
        have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
        have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
        nlinarith [mul_nonneg hc hF0, mul_nonneg (mul_nonneg hc hF0) (sub_nonneg.2 hD1)]

/-- **The cut-off linear potential is a witness of the local curvature bound with
`M = (6 d + 3) F`**: for `1 ≤ D` and `n ≥ 2 (3 d D + 2)`, `d = #ι`, `curl A₀ = f` within `D` of
`p₀` and `|curl A₀ - f| ≤ (6 d + 3) F` everywhere, `F` a bound of the entries of `f`. -/
theorem curl_cutoffPotential_eq_and_abs_sub_le (f : ι → ι → ℝ) {F : ℝ}
    (hF : ∀ μ ν, |f μ ν| ≤ F) {D : ℕ} (hD : 1 ≤ D)
    (hn : 2 * (Fintype.card ι * (3 * D) + 2) ≤ n) :
    (∀ q : LatticePlaquette (ι → ZMod n) ι, torusDist q.site p₀ < D →
        curl (Pi.single · 1) (cutoffPotential p₀ f D) q = f q.dir1 q.dir2) ∧
      ∀ q : LatticePlaquette (ι → ZMod n) ι,
        |curl (Pi.single · 1) (cutoffPotential p₀ f D) q - f q.dir1 q.dir2| ≤
          (6 * Fintype.card ι + 3) * F := by
  have hD0 : 0 < D := hD
  have hnR : (2 * (Fintype.card ι * (3 * D) + 2) : ℝ) ≤ n := by exact_mod_cast hn
  have hR : ((2 * D + (D - 1) : ℕ) : ℝ) = 3 * D - 1 := by
    rw [Nat.cast_add, Nat.cast_sub hD]; push_cast; ring
  refine ⟨fun q hq ↦ ?_, fun q ↦ ?_⟩
  all_goals
    set x := q.site
    set α := q.dir1
    set β := q.dir2
    -- the discrete product rule
    have hprod : curl (Pi.single · 1) (cutoffPotential p₀ f D) q =
        torusCutoff D (2 * D) p₀ x * curl (Pi.single · 1) (curvaturePotential p₀ f) q +
          (torusCutoff D (2 * D) p₀ (x + Pi.single α 1) - torusCutoff D (2 * D) p₀ x) *
            curvaturePotential p₀ f ⟨x + Pi.single α 1, β⟩ -
          (torusCutoff D (2 * D) p₀ (x + Pi.single β 1) - torusCutoff D (2 * D) p₀ x) *
            curvaturePotential p₀ f ⟨x + Pi.single β 1, α⟩ := by
      simp only [curl_apply, cutoffPotential]
      ring
  · -- near `p₀` the cutoff is `1` at the three corners
    rw [torusDist_comm] at hq
    have hone (z : ι → ZMod n) (hz : torusDist p₀ z ≤ D + 1) : torusCutoff D (2 * D) p₀ z = 1 := by
      refine torusCutoff_eq_one hD0 ?_
      rw [Nat.cast_sub hD]
      push_cast
      linarith
    rw [hprod, hone x (by linarith),
      hone _ (by linarith [torusDist_add_single_le_add_one p₀ x α]),
      hone _ (by linarith [torusDist_add_single_le_add_one p₀ x β]),
      curl_curvaturePotential p₀ f q (by
        have hc : (1 : ℝ) ≤ Fintype.card ι := by
          exact_mod_cast Fintype.card_pos_iff.2 ⟨α⟩
        have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
        nlinarith)]
    ring
  · have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF α β)
    -- the first term: `χ curl a - f`
    have hfirst : |torusCutoff D (2 * D) p₀ x *
        curl (Pi.single · 1) (curvaturePotential p₀ f) q - f α β| ≤ F := by
      by_cases h0 : torusCutoff D (2 * D) p₀ x = 0
      · rw [h0, zero_mul, zero_sub, abs_neg]
        exact hF α β
      · have hs := torusDist_le_of_torusCutoff_ne_zero h0
        rw [hR] at hs
        rw [curl_curvaturePotential p₀ f q (by
          have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
          nlinarith)]
        have hc0 := torusCutoff_nonneg D (2 * D) p₀ x
        have hc1 := torusCutoff_le_one hD0 (2 * D) p₀ x
        rw [show torusCutoff D (2 * D) p₀ x * f α β - f α β =
          -((1 - torusCutoff D (2 * D) p₀ x) * f α β) by ring, abs_neg, abs_mul,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - torusCutoff D (2 * D) p₀ x)]
        calc (1 - torusCutoff D (2 * D) p₀ x) * |f α β| ≤ 1 * F :=
              mul_le_mul (by linarith) (hF α β) (abs_nonneg _) zero_le_one
          _ = F := one_mul F
    have hα := abs_cutoff_sub_mul_curvaturePotential_le p₀ f hF0 hF hD x α β
    have hβ := abs_cutoff_sub_mul_curvaturePotential_le p₀ f hF0 hF hD x β α
    rw [hprod]
    calc |torusCutoff D (2 * D) p₀ x * curl (Pi.single · 1) (curvaturePotential p₀ f) q +
          (torusCutoff D (2 * D) p₀ (x + Pi.single α 1) - torusCutoff D (2 * D) p₀ x) *
            curvaturePotential p₀ f ⟨x + Pi.single α 1, β⟩ -
          (torusCutoff D (2 * D) p₀ (x + Pi.single β 1) - torusCutoff D (2 * D) p₀ x) *
            curvaturePotential p₀ f ⟨x + Pi.single β 1, α⟩ - f α β|
        ≤ |torusCutoff D (2 * D) p₀ x * curl (Pi.single · 1) (curvaturePotential p₀ f) q -
            f α β| +
          |(torusCutoff D (2 * D) p₀ (x + Pi.single α 1) - torusCutoff D (2 * D) p₀ x) *
            curvaturePotential p₀ f ⟨x + Pi.single α 1, β⟩| +
          |(torusCutoff D (2 * D) p₀ (x + Pi.single β 1) - torusCutoff D (2 * D) p₀ x) *
            curvaturePotential p₀ f ⟨x + Pi.single β 1, α⟩| := by
          have := abs_add_three
            (torusCutoff D (2 * D) p₀ x * curl (Pi.single · 1) (curvaturePotential p₀ f) q -
              f α β)
            ((torusCutoff D (2 * D) p₀ (x + Pi.single α 1) - torusCutoff D (2 * D) p₀ x) *
              curvaturePotential p₀ f ⟨x + Pi.single α 1, β⟩)
            (-((torusCutoff D (2 * D) p₀ (x + Pi.single β 1) - torusCutoff D (2 * D) p₀ x) *
              curvaturePotential p₀ f ⟨x + Pi.single β 1, α⟩))
          rw [abs_neg] at this
          convert this using 2
          ring
      _ ≤ F + (3 * Fintype.card ι + 1) * F + (3 * Fintype.card ι + 1) * F := by linarith
      _ = (6 * Fintype.card ι + 3) * F := by ring

/-! ### The local curvature bound with the cut-off witness -/

section Witness

variable {L : ℕ} [NeZero L]

/-- **The local curvature of the double-contour background, with `M = (6 d + 3) F`**: for odd `L`
there are `K, β > 0` such that for every `k`, `N`, every constant curvature `f` with entries at most
`F`, every radius `1 ≤ D` with `2 (3 d D + 2) ≤ L^k N` and every plaquette `p`, the cut-off linear
potential `A₀` of `f` around `p` satisfies, for every minimiser `y` of `‖curl x‖²` under
`Q_W x = Q_W A₀`, `|curl y(p) - f| ≤ (6 d + 3) F ∑_{m < k} K e^{-β D / L^m}`. -/
theorem exists_abs_curl_sub_le_of_isMin_cutoffPotential (hL : Odd L) :
    ∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ (k N : ℕ) [NeZero N] (f : ι → ι → ℝ) (F : ℝ) (D : ℕ)
      (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι), (∀ μ ν, |f μ ν| ≤ F) → 1 ≤ D →
      2 * (Fintype.card ι * (3 * D) + 2) ≤ towerSize L N k →
      ∀ y : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ,
        iterBlockAverage L N k y = iterBlockAverage L N k (cutoffPotential p.site f D) →
        (∀ x, iterBlockAverage L N k x = iterBlockAverage L N k (cutoffPotential p.site f D) →
          ∑ q, curl (Pi.single · 1) y q ^ 2 ≤ ∑ q, curl (Pi.single · 1) x q ^ 2) →
        |curl (Pi.single · 1) y p - f p.dir1 p.dir2| ≤
          (6 * Fintype.card ι + 3) * F *
            ∑ m ∈ range k, K * Real.exp (-(β * D / (L : ℝ) ^ m)) := by
  obtain ⟨K, β, hK, hβ, h⟩ := exists_abs_curl_sub_le_of_isMin (ι := ι) hL
  refine ⟨K, β, hK, hβ, fun k N _ f F D p hF hD hn y hy hmin ↦ ?_⟩
  obtain ⟨hloc, hM⟩ := curl_cutoffPotential_eq_and_abs_sub_le p.site f hF hD hn
  exact h k N (cutoffPotential p.site f D) y hy hmin f _ D p (by exact_mod_cast hD) hloc hM

/-- **The weighted plaquette action of the background of a cut-off constant curvature**, the
coefficient step of [CA] Lemma 10.4 (iii) in its evaluation form, at first order and for the
Abelian quadratic part: for odd `L` there are `K, β > 0` such that for every weight `c` supported
within `D / 2` of `y₀`, every minimiser `y` of `‖curl x‖²` under `Q_W x = Q_W A₀`, `A₀` the cut-off
linear potential of `f` around `y₀`, satisfies
`|∑_p c(p) (curl y)(p)² - ∑_p c(p) f(p)²| ≤ (∑_p |c(p)|) ε (2F + ε)`,
`ε = (6 d + 3) F ∑_{m < k} K e^{-β (D/2) / L^m}`. -/
theorem exists_abs_sum_mul_curl_sq_sub_le_of_isMin_cutoffPotential (hL : Odd L) :
    ∃ K β : ℝ, 0 ≤ K ∧ 0 < β ∧ ∀ (k N : ℕ) [NeZero N] (f : ι → ι → ℝ) (F : ℝ) (D : ℕ)
      (y₀ : ι → ZMod (towerSize L N k))
      (c : LatticePlaquette (ι → ZMod (towerSize L N k)) ι → ℝ), (∀ μ ν, |f μ ν| ≤ F) → 1 ≤ D →
      2 * (Fintype.card ι * (3 * D) + 2) ≤ towerSize L N k →
      (∀ p, c p ≠ 0 → torusDist p.site y₀ ≤ D / 2) →
      ∀ y : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ,
        iterBlockAverage L N k y = iterBlockAverage L N k (cutoffPotential y₀ f D) →
        (∀ x, iterBlockAverage L N k x = iterBlockAverage L N k (cutoffPotential y₀ f D) →
          ∑ q, curl (Pi.single · 1) y q ^ 2 ≤ ∑ q, curl (Pi.single · 1) x q ^ 2) →
        |∑ p, c p * curl (Pi.single · 1) y p ^ 2 - ∑ p, c p * f p.dir1 p.dir2 ^ 2| ≤
          (∑ p, |c p|) * ((6 * Fintype.card ι + 3) * F *
            ∑ m ∈ range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m))) *
            (2 * F + (6 * Fintype.card ι + 3) * F *
              ∑ m ∈ range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m))) := by
  obtain ⟨K, β, hK, hβ, h⟩ := exists_abs_curl_sub_le_of_isMin (ι := ι) hL
  refine ⟨K, β, hK, hβ, fun k N _ f F D y₀ c hF hD hn hc y hy hmin ↦ ?_⟩
  obtain ⟨hloc, hM⟩ := curl_cutoffPotential_eq_and_abs_sub_le y₀ f hF hD hn
  set ε := (6 * Fintype.card ι + 3) * F *
    ∑ m ∈ range k, K * Real.exp (-(β * (D / 2 : ℝ) / (L : ℝ) ^ m)) with hε
  have hD0 : (0 : ℝ) < D / 2 := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  -- the curvature is `f` up to `ε` on the support of the weight
  have hpt : ∀ p, c p ≠ 0 → |curl (Pi.single · 1) y p - f p.dir1 p.dir2| ≤ ε := fun p hp ↦ by
    refine h k N (cutoffPotential y₀ f D) y hy hmin f _ (D / 2) p hD0 (fun q hq ↦ hloc q ?_) hM
    have := torusDist_triangle q.site p.site y₀
    have := hc p hp
    linarith
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  by_cases hp : c p = 0
  · simp [hp]
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF p.dir1 p.dir2)
  have hε0 : 0 ≤ ε := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg hK (Real.exp_pos _).le)
  have h1 := hpt p hp
  have hb := hF p.dir1 p.dir2
  set a := curl (Pi.single · 1) y p
  set b := f p.dir1 p.dir2
  have hab : |a ^ 2 - b ^ 2| ≤ ε * (2 * F + ε) := by
    rw [sq_sub_sq, abs_mul, mul_comm]
    refine mul_le_mul h1 ?_ (abs_nonneg _) hε0
    calc |a + b| = |(a - b) + 2 * b| := by ring_nf
      _ ≤ |a - b| + |2 * b| := abs_add_le _ _
      _ ≤ ε + 2 * F := by rw [abs_mul, abs_two]; linarith
      _ = 2 * F + ε := by ring
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)

end Witness

end LatticeGauge.Abelian
