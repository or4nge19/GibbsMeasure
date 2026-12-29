/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMap
public import GibbsMeasure.Mathlib.Topology.MetricSpace.Contracting.ClosedBall

/-!
# The range of the linearising change of variables

T. Bałaban, CMP 102 (1985) 277, Proposition 3 (journal p. 289) and (59)–(62) of its proof
(p. 287): "The range of this transformation contains the set (43) with `ε₂ ≤ ¼ ε₃`" — the
equation `A′ - H D(A′) = A` (59) is solved by the contraction `X ↦ D(A + H X)` (61). Here in the
abstract setting of `linearizingMap_spec_of_fderiv`: a constraint `F` analytic and bounded by `M`
on the ball of radius `ρ`, `F 0 = 0`, a right inverse `h` of `F′(0)` with `‖h‖ ≤ η`, and
`D = linearizingMap (F - F′(0)) h`. With `K = 24 M / ρ²`, `b = min (ρ / 8) (1 / (4 K η + 1))` (the
radius of `linearizingMap_spec_of_fderiv`) and `β = min b (1 / (8 K η + 1))`: for `36 c ≤ β / 2`,
every `A` with `‖A‖ < 9 c` is `A′ - h D(A′)` for exactly one `A′` with `‖A′‖ ≤ 36 c`, and
`‖A′‖ < 36 c` (the constants `9`, `36` of CMP 102b F.md:87: "`A′` satisfies (152) with 36 instead
of 9"). The proof: `h D` maps the closed ball of radius `36 c` into the ball of radius `9 c` and is
`1/2`-Lipschitz there (Cauchy for `D` on the ball of radius `β`), and
`exists_unique_sub_eq_of_lipschitz`. The same statement at the (0.4) chart is the coverage clause
of `towerFlatLinearizingMap_spec`; this is its form for every chart.

## Main statements

* `exists_unique_sub_linearizingMap_eq_of_fderiv`: the range clause.
* `exists_unique_sub_linearizingMap_eq_of_fderiv_witness`: its hypotheses at nonzero data
  (`F z = z + z²` on `ℂ`, `h = 1`), with a nonzero solution.
-/

@[expose] public section

open Metric Filter Topology

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] [CompleteSpace Y]

/-- **The range of the linearising change contains a ball** (CMP 102b Proposition 3, p. 289,
"the range of this transformation contains the set (43) with `ε₂ ≤ ¼ ε₃`"; (59)–(62), p. 287;
the constants `9`, `36` of F.md:87): under the hypotheses of `linearizingMap_spec_of_fderiv`
(`F` analytic and bounded by `M` on the ball of radius `ρ`, `F 0 = 0`, `F′(0) h = 1`, `‖h‖ ≤ η`),
with `K = 24 M / ρ²`, `b = min (ρ / 8) (1 / (4 K η + 1))`, `β = min b (1 / (4 η (2 K) + 1))` and
`D = linearizingMap (F - F′(0)) h`: for every `c` with `36 c ≤ β / 2` and every `A₀` with
`‖A₀‖ < 9 c` there is exactly one `A′` with `‖A′‖ ≤ 36 c` and `A′ - h D(A′) = A₀`, and
`‖A′‖ < 36 c`. -/
theorem exists_unique_sub_linearizingMap_eq_of_fderiv [CompleteSpace E] (h : Y →L[ℂ] E)
    {F : E → Y} {ρ M η : ℝ} (hρ : 0 < ρ) (hF : AnalyticOnNhd ℂ F (ball 0 ρ))
    (hM : ∀ z ∈ ball (0 : E) ρ, ‖F z‖ ≤ M) (hF0 : F 0 = 0) (hFh : ∀ w, fderiv ℂ F 0 (h w) = w)
    (hη : ‖h‖ ≤ η) {c : ℝ}
    (hc : 36 * c ≤ min (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))
      (1 / (4 * η * (2 * (24 * M / ρ ^ 2)) + 1)) / 2) {A₀ : E} (hA₀ : ‖A₀‖ < 9 * c) :
    ∃ A', ‖A'‖ < 36 * c ∧
      A' - h (linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h A') = A₀ ∧
      ∀ A'' : E, ‖A''‖ ≤ 36 * c →
        A'' - h (linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h A'') = A₀ → A'' = A' := by
  obtain ⟨hDan, hD⟩ := linearizingMap_spec_of_fderiv h hρ hF hM hF0 hFh hη
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hM
  have hη' : 0 ≤ η := (norm_nonneg h).trans hη
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 24 * M / ρ ^ 2 := ⟨_, rfl⟩
  rw [← hKdef] at hDan hD hc
  obtain ⟨D, hDdef⟩ : ∃ D : E → Y, D = linearizingMap (fun z ↦ F z - fderiv ℂ F 0 z) h :=
    ⟨_, rfl⟩
  rw [← hDdef] at hDan hD ⊢
  have hk : 0 ≤ K := by rw [hKdef]; positivity
  have hK₂ : 0 ≤ 2 * K := mul_nonneg zero_le_two hk
  have hp : 0 ≤ 4 * η * (2 * K) := mul_nonneg (mul_nonneg (by norm_num) hη') hK₂
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (ρ / 8) (1 / (4 * K * η + 1)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min s (1 / (4 * η * (2 * K) + 1)) := ⟨_, rfl⟩
  rw [← hs] at hDan hD hc
  rw [← hβ] at hc
  have hs0 : 0 < s := by
    rw [hs]; exact lt_min (by positivity) (one_div_pos.2 (by nlinarith [mul_nonneg hk hη']))
  have hβ0 : 0 < β := by rw [hβ]; exact lt_min hs0 (one_div_pos.2 (by linarith))
  have hβs : β ≤ s := by rw [hβ]; exact min_le_left _ _
  have hβη : 4 * η * (2 * K) * β ≤ 1 := by
    have h1 : β ≤ 1 / (4 * η * (2 * K) + 1) := by rw [hβ]; exact min_le_right _ _
    have h2 : 4 * η * (2 * K) * β ≤ 4 * η * (2 * K) * (1 / (4 * η * (2 * K) + 1)) :=
      mul_le_mul_of_nonneg_left h1 hp
    refine h2.trans ?_
    rw [mul_one_div, div_le_one (by linarith)]
    linarith
  have hc0 : 0 < c := by have := norm_nonneg A₀; linarith
  have hDn (z : E) (hz : z ∈ ball (0 : E) β) : ‖D z‖ ≤ 2 * K * ‖z‖ ^ 2 :=
    (hD z (ball_subset_ball hβs hz)).2.1
  have hDβ : AnalyticOnNhd ℂ D (ball 0 β) := hDan.mono (ball_subset_ball hβs)
  have hDb (z : E) (hz : z ∈ ball (0 : E) β) : ‖D z‖ ≤ 2 * K * β ^ 2 := by
    refine (hDn z hz).trans (mul_le_mul_of_nonneg_left ?_ hK₂)
    exact pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le 2
  have hcl (x : E) (hx : x ∈ closedBall (0 : E) (36 * c)) : ‖x‖ ≤ β / 2 :=
    (mem_closedBall_zero_iff.1 hx).trans hc
  have hcb (x : E) (hx : x ∈ closedBall (0 : E) (36 * c)) : x ∈ ball (0 : E) β :=
    mem_ball_zero_iff.2 ((hcl x hx).trans_lt (by linarith))
  -- `h D` maps the closed ball of radius `36 c` into the one of radius `9 c`
  have hP : ∀ x ∈ closedBall (0 : E) (36 * c), ‖h (D x)‖ ≤ 36 * c / 4 := fun x hx ↦ by
    have hxn := mem_closedBall_zero_iff.1 hx
    have h1 := h.le_of_opNorm_le hη (D x)
    have h2 : η * ‖D x‖ ≤ η * (2 * K * ((36 * c) * (36 * c))) := by
      refine mul_le_mul_of_nonneg_left ((hDn x (hcb x hx)).trans ?_) hη'
      refine mul_le_mul_of_nonneg_left ?_ hK₂
      rw [sq]
      exact mul_le_mul hxn hxn (norm_nonneg _) (by linarith)
    have h3 : η * (2 * K * ((36 * c) * (36 * c))) ≤ (36 * c) * (η * (2 * K) * (β / 2)) := by
      have e : η * (2 * K * ((36 * c) * (36 * c))) = (36 * c) * (η * (2 * K) * (36 * c)) := by
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (mul_nonneg hη' hK₂))
        (by linarith)
    have h4 : (36 * c) * (η * (2 * K) * (β / 2)) ≤ 36 * c / 4 := by
      have : η * (2 * K) * (β / 2) ≤ 1 / 4 := by nlinarith
      nlinarith
    linarith
  -- `h D` is `1/2`-Lipschitz there (Cauchy on the ball of radius `β`)
  have hlip : ∀ x ∈ closedBall (0 : E) (36 * c), ∀ y ∈ closedBall (0 : E) (36 * c),
      ‖h (D x) - h (D y)‖ ≤ 1 / 2 * ‖x - y‖ := fun x hx y hy ↦ by
    have h1 := norm_sub_le_of_ball_zero hβ0 hDβ hDb (hcl x hx) (hcl y hy)
    rw [← map_sub]
    refine (h.le_of_opNorm_le hη _).trans ?_
    have e : 2 * (2 * K * β ^ 2) / β = 2 * (2 * K) * β := by field_simp
    rw [e] at h1
    calc η * ‖D x - D y‖ ≤ η * (2 * (2 * K) * β * ‖x - y‖) := mul_le_mul_of_nonneg_left h1 hη'
      _ = (4 * η * (2 * K) * β) / 2 * ‖x - y‖ := by ring
      _ ≤ 1 / 2 * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  obtain ⟨A', hA'n, hA'eq, hA'u⟩ := exists_unique_sub_eq_of_lipschitz (fun B ↦ h (D B))
    (by linarith) hP hlip A₀ (by linarith)
  exact ⟨A', by linarith, hA'eq, fun A'' hA'' h' ↦ hA'u A'' (mem_closedBall_zero_iff.2 hA'') h'⟩

/-- **Witness of the hypotheses of `exists_unique_sub_linearizingMap_eq_of_fderiv` at nonzero
data**: for `F z = z + z²` on `ℂ`, `h = 1`, `ρ = 1`, `M = 2`, `η = 1`, every hypothesis holds
(`F` analytic and bounded by `2` on the unit ball, `F 0 = 0`, `F′(0) = 1`), `c = 10⁻⁵` satisfies
`36 c ≤ β / 2` (`β = 1/385`), and the solution `A′` of `A′ - D(A′) = A₀` for the nonzero
`A₀ = 10⁻⁶` is nonzero. -/
theorem exists_unique_sub_linearizingMap_eq_of_fderiv_witness :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ z + z ^ 2) (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖z + z ^ 2‖ ≤ 2) ∧ (0 : ℂ) + 0 ^ 2 = 0 ∧
      (∀ w, fderiv ℂ (fun z : ℂ ↦ z + z ^ 2) 0 (ContinuousLinearMap.id ℂ ℂ w) = w) ∧
      ‖ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 ∧
      36 * (1 / 100000 : ℝ) ≤ min (min (1 / 8) (1 / (4 * (24 * 2 / 1 ^ 2) * 1 + 1)))
        (1 / (4 * 1 * (2 * (24 * 2 / 1 ^ 2)) + 1)) / 2 ∧
      ∃ A' : ℂ, A' ≠ 0 ∧ A' - ContinuousLinearMap.id ℂ ℂ (linearizingMap
        (fun z ↦ (z + z ^ 2) - fderiv ℂ (fun z : ℂ ↦ z + z ^ 2) 0 z)
        (ContinuousLinearMap.id ℂ ℂ) A') = 1 / 1000000 := by
  have han : AnalyticOnNhd ℂ (fun z : ℂ ↦ z + z ^ 2) (ball 0 1) := fun z _ ↦
    analyticAt_id.add (analyticAt_id.pow 2)
  have hM : ∀ z ∈ ball (0 : ℂ) 1, ‖z + z ^ 2‖ ≤ 2 := fun z hz ↦ by
    have h1 : ‖z‖ ≤ 1 := (mem_ball_zero_iff.1 hz).le
    calc ‖z + z ^ 2‖ ≤ ‖z‖ + ‖z‖ ^ 2 := by rw [← norm_pow]; exact norm_add_le _ _
      _ ≤ 2 := by nlinarith [norm_nonneg z]
  have hd : HasDerivAt (fun z : ℂ ↦ z + z ^ 2) 1 0 := by
    convert (hasDerivAt_id' (0 : ℂ)).add (hasDerivAt_pow 2 (0 : ℂ)) using 1
    norm_num
  have h1 : ∀ w, fderiv ℂ (fun z : ℂ ↦ z + z ^ 2) 0 (ContinuousLinearMap.id ℂ ℂ w) = w :=
    fun w ↦ by
      rw [hd.hasFDerivAt.fderiv]
      simp
  have hid : ‖ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hc : 36 * (1 / 100000 : ℝ) ≤ min (min (1 / 8) (1 / (4 * (24 * 2 / 1 ^ 2) * 1 + 1)))
      (1 / (4 * 1 * (2 * (24 * 2 / 1 ^ 2)) + 1)) / 2 := by norm_num
  refine ⟨han, hM, by norm_num, h1, hid, hc, ?_⟩
  obtain ⟨A', -, hA', -⟩ := exists_unique_sub_linearizingMap_eq_of_fderiv
    (ContinuousLinearMap.id ℂ ℂ) one_pos han hM (by norm_num) h1 hid hc
    (A₀ := (1 / 1000000 : ℂ)) (by norm_num)
  refine ⟨A', fun h0 ↦ ?_, hA'⟩
  obtain ⟨-, hD⟩ := linearizingMap_spec_of_fderiv (ContinuousLinearMap.id ℂ ℂ) one_pos han hM
    (by norm_num) h1 hid
  have hD0 := (hD 0 (mem_ball_self (by norm_num))).2.1
  have hz : linearizingMap (fun z ↦ (z + z ^ 2) - fderiv ℂ (fun z : ℂ ↦ z + z ^ 2) 0 z)
      (ContinuousLinearMap.id ℂ ℂ) 0 = 0 := norm_le_zero_iff.1 (hD0.trans (by norm_num))
  rw [h0, hz, map_zero, sub_zero] at hA'
  norm_num at hA'
