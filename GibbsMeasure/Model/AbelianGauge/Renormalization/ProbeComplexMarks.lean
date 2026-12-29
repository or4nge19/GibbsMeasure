/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedPlacement

/-!
# Independent complex marks at the stop, and the probe gain on the closed mark disc

The interacting chain uses eq:interacting-P-probe-gain (QED3.tex 31a47c5 l.18200–18206) at ONE
cell, at one complex mark `t` times the real cell source `ĉ_c`, on the closed disc `|t| ≤ t_x`
(eq:interacting-free-log-bound, l.18207, l.18339–18341; `t_x = e_*^{3ε}/C_b`,
`C_b = 1 + √h C_β`, eq:interacting-mark-radii l.17919–17923). It reaches several cells only
through the components in the marks (l.18949–18963, l.18991–19005), on the polydisc of
INDEPENDENT complex marks (l.17926–17935), where it needs the stop clauses of the marked field in
norms and the membership of its level family in the balls of the determinant input.

* `norm_sum_le_of_ne_zero_imp_eq`: a finite sum with at most one nonzero term is bounded by a
  bound of its terms, in a seminormed group.
* `stopClauses_norm_sum_mul_periodizedSource_referenceCellForm`: the two stop clauses, in norms,
  of the marked field `𝒞(t) = ∑_c t_c ĉ_c` with independent complex marks, at an admitted
  placement.
* `norm_levelFamily_lt_rpow_of_norm_le`: the level family of a complex stop field lies in the
  sup balls of the determinant input.
* `norm_levelFamily_markedField_lt_rpow`: on the polydisc, the level family of the marked field
  lies in those balls.
* `mul_mul_add_le_mul_add_of_le`: an elementary step of the closed-disc bound.
* `exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_norm_mul_le_markRadius`: the
  probe gain at one cell copy on the closed mark disc, at `D_β^buf = D_β + 4` and an admitted
  placement.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section ComplexMarks

/-- **A finite sum with at most one nonzero term is bounded by a bound of its terms**, in a
seminormed group (QED3.tex 31a47c5 l.17251–17252: "each evaluation … involves at most one
copy"): if any two nonzero terms of `∑_{c ∈ F} g c` have the same index and `‖g c‖ ≤ M` with
`M ≥ 0`, then `‖∑_{c ∈ F} g c‖ ≤ M`. The norm form of `abs_sum_le_of_ne_zero_imp_eq`. -/
theorem norm_sum_le_of_ne_zero_imp_eq {ι E : Type*} [SeminormedAddCommGroup E] (F : Finset ι)
    (g : ι → E) {M : ℝ} (hM : 0 ≤ M) (hg : ∀ c ∈ F, ‖g c‖ ≤ M)
    (h1 : ∀ c ∈ F, ∀ c' ∈ F, g c ≠ 0 → g c' ≠ 0 → c = c') :
    ‖∑ c ∈ F, g c‖ ≤ M := by
  by_cases h : ∃ c ∈ F, g c ≠ 0
  · obtain ⟨c, hc, hgc⟩ := h
    rw [Finset.sum_eq_single_of_mem c hc fun c' hc' hne ↦
      Classical.byContradiction fun h' ↦ hne (h1 c' hc' c hc h' hgc)]
    exact hg c hc
  · rw [Finset.sum_eq_zero fun c hc ↦ Classical.byContradiction fun h' ↦ h ⟨c, hc, h'⟩,
      norm_zero]
    exact hM

/-- **The two stop clauses of the marked field at independent complex marks, in norms**
(QED3.tex 31a47c5 l.17251–17255: `|a(t)|_ext ≤ C_β |t|_∞ / e`, read at every `t` of the polydisc
of independent complex marks, l.17926–17928), at an admitted placement (l.17133–17138). WEAKER
than the print, said first: the first two norms only (first differences at one fine step and
the sup; the Hölder part is not stated); `6 B η √η` for `2 a_s^{3/2} |β|_{C²}` and one bound `B`
of the first and second partials; `η ≤ 1` a hypothesis (the print's `η = L^{-N}`). It stands
alongside the real-mark form `stopClauses_mul_sum_periodizedSource_referenceCellForm` (marks
`t u_c`, `u` real). For a smooth two-form `β` supported in `‖y - z‖ ≤ r` with partials bounded
by `B > 0`, cells of side `p η / 2` on `(ℤ/n)³`, `n = L p`, an admitted placement `v`, a finite
set `F` of cells of `{0, …, 2L - 1}³` and complex marks `t` with `‖t_c‖ ≤ τ` on `F`: at
`𝒞(l) = ∑_{c ∈ F} t_c ĉ_c(l)`, `ĉ_c = e⁻¹ N^{-1/2} S_c`, the first differences of `𝒞` are at
most `τ G` and `N ‖𝒞(l)‖ ≤ τ C_β / e`, with `G = e⁻¹ N^{-1/2} · 6 B η √η` and
`C_β = 2 √h (1 + h + 3h²) B` of one copy. -/
theorem stopClauses_norm_sum_mul_periodizedSource_referenceCellForm {n N L p : ℕ}
    (hnp : n = L * p) {η e B r h τ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (he : 0 < e) (hN : 0 < N)
    (hB : 0 < B) (hr : 0 ≤ r) (hτ : 0 ≤ τ) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hB₁ : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hah : η * N ≤ h) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ c ∈ F, ∀ μ, c μ < 2 * L) (t : (Fin 3 → ℕ) → ℂ)
    (ht : ∀ c ∈ F, ‖t c‖ ≤ τ) (C : LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℂ)
    (hC : ∀ l, C l = ∑ c ∈ F, t c * ((e⁻¹ * (√(N : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) :
    (∀ (μ ν : Fin 3) (x : Fin 3 → ZMod n),
      ‖C ⟨x + Pi.single ν 1, μ⟩ - C ⟨x, μ⟩‖ ≤
        τ * (e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η)))) ∧
    ∀ l, (N : ℝ) * ‖C l‖ ≤ τ * (2 * √h * (1 + h + 3 * h ^ 2) * B / e) := by
  obtain ⟨ĉc, hĉc⟩ : ∃ ĉc : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ,
      ĉc = fun c l ↦ e⁻¹ * (√(N : ℝ))⁻¹ * periodizedSource (fun _ ↦ n) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) := ⟨_, rfl⟩
  have hC' : ∀ l, C l = ∑ c ∈ F, t c * (ĉc c l : ℂ) := fun l ↦ by
    rw [hC l, hĉc]
  have hadm' := add_le_and_le_sub_of_admittedPlacement hr hadm
  have H : ∀ c ∈ F, (∀ (μ ν : Fin 3) (x : Fin 3 → ZMod n),
        |ĉc c ⟨x + Pi.single ν 1, μ⟩ - ĉc c ⟨x, μ⟩| ≤
          e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η))) ∧
      0 < e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η)) ∧
      (N : ℝ) ^ 2 * (e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η))) ≤
        2 * √h * (1 + h + 3 * h ^ 2) * B / e ∧
      ∀ l, (N : ℝ) * |ĉc c l| ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B / e := fun c hc ↦ by
    have hL : 0 < L := by
      have := hF c hc 0
      omega
    exact stopClauses_mul_periodizedSource_referenceCellForm (n := n) (N := N) hη he hN hB hβ
      hβz hB₁ hB₂ (separations_of_admittedPlacement hnp hL hη1 hr hadm').1 hah p v c (ĉc c)
      fun l ↦ by rw [hĉc]
  have hone : ∀ c ∈ F, ∀ c' ∈ F, ∀ (x x' : Fin 3 → ZMod n) (μ μ' : Fin 3) (δ : Fin 3 → ℤ),
      (∀ i, |δ i| ≤ 1) → (∀ i, x' i = x i + ((δ i : ℤ) : ZMod n)) →
      ĉc c ⟨x, μ⟩ ≠ 0 → ĉc c' ⟨x', μ'⟩ ≠ 0 → c = c' :=
    fun c hc c' hc' _ _ _ _ δ hδ hx h1 h2 ↦ by
      simp only [hĉc] at h1 h2
      exact eq_of_periodizedSource_referenceCellForm_ne_zero_of_admittedPlacement hnp hη hη1 hr
        hβz v hadm (hF c hc) (hF c' hc') δ hδ hx (right_ne_zero_of_mul h1)
        (right_ne_zero_of_mul h2)
  have hδ0 : ∀ i, |(0 : Fin 3 → ℤ) i| ≤ 1 := fun i ↦ by simp
  have hx0 : ∀ (x : Fin 3 → ZMod n) i, x i = x i + (((0 : Fin 3 → ℤ) i : ℤ) : ZMod n) :=
    fun x i ↦ by simp
  have hh : 0 < h := lt_of_lt_of_le (mul_pos hη (Nat.cast_pos.2 hN)) hah
  have hG0 : 0 ≤ e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η)) :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 he.le) (inv_nonneg.2 (Real.sqrt_nonneg _)))
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hB.le) hη.le))
  have hM0 : 0 ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B / e :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg h))
      (by nlinarith [sq_nonneg h])) hB.le) he.le
  refine ⟨fun μ ν x ↦ ?_, fun l ↦ ?_⟩
  · have hδ1 : ∀ i, |(Pi.single ν (1 : ℤ) : Fin 3 → ℤ) i| ≤ 1 := fun i ↦ by
      by_cases hi : i = ν
      · subst hi; simp
      · simp [hi]
    have hδ2 : ∀ i, |(-Pi.single ν (1 : ℤ) : Fin 3 → ℤ) i| ≤ 1 := fun i ↦ by
      rw [Pi.neg_apply, abs_neg]
      exact hδ1 i
    have hx1 : ∀ i, (x + Pi.single ν 1 : Fin 3 → ZMod n) i =
        x i + (((Pi.single ν (1 : ℤ) : Fin 3 → ℤ) i : ℤ) : ZMod n) :=
      fun i ↦ by
        by_cases hi : i = ν
        · subst hi; simp
        · simp [hi]
    have hx2 : ∀ i, x i = (x + Pi.single ν 1 : Fin 3 → ZMod n) i +
        (((-Pi.single ν (1 : ℤ) : Fin 3 → ℤ) i : ℤ) : ZMod n) := fun i ↦ by
      by_cases hi : i = ν
      · subst hi; simp
      · simp [hi]
    have hsum : C ⟨x + Pi.single ν 1, μ⟩ - C ⟨x, μ⟩ =
        ∑ c ∈ F, t c * ((ĉc c ⟨x + Pi.single ν 1, μ⟩ - ĉc c ⟨x, μ⟩ : ℝ) : ℂ) := by
      rw [hC', hC', ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by push_cast; ring
    rw [hsum]
    have hnz : ∀ c, t c * ((ĉc c ⟨x + Pi.single ν 1, μ⟩ - ĉc c ⟨x, μ⟩ : ℝ) : ℂ) ≠ 0 →
        ĉc c ⟨x + Pi.single ν 1, μ⟩ ≠ 0 ∨ ĉc c ⟨x, μ⟩ ≠ 0 := fun c hc ↦ by
      by_cases h1 : ĉc c ⟨x + Pi.single ν 1, μ⟩ = 0
      · by_cases h2 : ĉc c ⟨x, μ⟩ = 0
        · exact (hc (by rw [h1, h2]; simp)).elim
        · exact Or.inr h2
      · exact Or.inl h1
    refine norm_sum_le_of_ne_zero_imp_eq F _ (mul_nonneg hτ hG0) (fun c hc ↦ ?_)
      fun c hc c' hc' h1 h2 ↦ ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (ht c hc) ((H c hc).1 μ ν x) (abs_nonneg _) hτ
    · rcases hnz c h1 with h1 | h1 <;> rcases hnz c' h2 with h2 | h2
      · exact hone c hc c' hc' _ _ μ μ 0 hδ0 (hx0 _) h1 h2
      · exact hone c hc c' hc' _ _ μ μ _ hδ2 hx2 h1 h2
      · exact hone c hc c' hc' _ _ μ μ _ hδ1 hx1 h1 h2
      · exact hone c hc c' hc' _ _ μ μ 0 hδ0 (hx0 _) h1 h2
  · have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have hsum : ((N : ℝ) : ℂ) * C l = ∑ c ∈ F, t c * (((N : ℝ) * ĉc c l : ℝ) : ℂ) := by
      rw [hC', Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by push_cast; ring
    have hn : (N : ℝ) * ‖C l‖ = ‖((N : ℝ) : ℂ) * C l‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN0]
    rw [hn, hsum]
    refine norm_sum_le_of_ne_zero_imp_eq F _ (mul_nonneg hτ hM0) (fun c hc ↦ ?_)
      fun c hc c' hc' h1 h2 ↦ ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hN0]
      exact mul_le_mul (ht c hc) ((H c hc).2.2.2 l) (mul_nonneg hN0 (abs_nonneg _)) hτ
    · have hs1 : ĉc c l ≠ 0 := fun h0 ↦ h1 (by rw [h0]; simp)
      have hs2 : ĉc c' l ≠ 0 := fun h0 ↦ h2 (by rw [h0]; simp)
      exact hone c hc c' hc' l.1 l.1 l.2 l.2 0 hδ0 (hx0 _) hs1 hs2

/-- **The level family of a complex stop field lies in the sup balls** (QED3.tex 31a47c5
l.17926–17940: "all the rescaled connections `a(t)^{[j]}` belong to `𝔛_j` and
`e_* |𝒞(t)|_∞ < e_*^{3ε}`", with the rescaling of l.17934–17936), a REDUCTION on the stop sup
clause `L^k ‖a_k‖ ≤ τ C_β / e` (the PREMISE, named first; at the marked field it is the second
clause of `stopClauses_norm_sum_mul_periodizedSource_referenceCellForm`). WEAKER than the print,
said first: the sup ball e_j^{−1+ε} of the determinant input; the thresholds e_j^{−1+2ε},
e_j^{−1+3ε} of 𝔛_j (l.17941–17943) are not stated (the first-difference and Hölder clauses are
not stated); `e_* ≤ 1` and `ε ≤ 1/2` stand for `ε < 1/3`. For a COMPLEX field `a_k` on the stop
torus (not a real probe times one mark, as in `norm_mul_lt_rpow_and_level`) and the flow family
`a_j = (a_{j+1})_L` below `k`, with `τ √h C_β < e_*^{3ε}`, `e_* ≤ e √h` and the level charges
`e_j L^{(k-j)/2} = e_*`: `L^k ‖a_k‖ < e_*^{-1+3ε}` on every stop link and
`L^j ‖a_j‖ < e_j^{-1+ε}` on every link below `k`, the ball of the determinant input at the
carrier (l.17951–17955). -/
theorem norm_levelFamily_lt_rpow_of_norm_le (L m T K : ℕ) [NeZero L] (k : ℕ)
    (a : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
      (Fin 3) → ℂ)
    (hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)))
    (ha : ∀ j (hj : j < k), a j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
      ((fun l : LatticeLink
          (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
        a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
          (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
        0)).1)
    {e es Cβ h ε τ : ℝ} (ej : ℕ → ℝ) (he : 0 < e) (hes0 : 0 < es) (hes1 : es ≤ 1)
    (hesh : es ≤ e * √h) (hCβ : 0 ≤ Cβ) (hε0 : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) (hτ : 0 ≤ τ)
    (hstop : ∀ l, ((L ^ k : ℕ) : ℝ) * ‖a k l‖ ≤ τ * (Cβ / e))
    (hpoly : τ * (√h * Cβ) < es ^ (3 * ε))
    (hej : ∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) :
    (∀ l, ((L ^ k : ℕ) : ℝ) * ‖a k l‖ < es ^ (-1 + 3 * ε)) ∧
    ∀ j < k, ∀ l, ((L ^ j : ℕ) : ℝ) * ‖a j l‖ < ej j ^ (-1 + ε) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hs : ∀ l, ((L ^ k : ℕ) : ℝ) * ‖a k l‖ < es ^ (-1 + 3 * ε) := fun l ↦
    lt_rpow_neg_one_add_of_mul_le he hes0 hesh hτ hCβ (hstop l) hpoly
  refine ⟨hs, fun j hj l ↦ ?_⟩
  have hN := pow_mul_chamberFlowSide_eq L m T K hlev hj.le
  have hP1 : 1 ≤ (L : ℝ) ^ (((k : ℝ) - j) / 2) := one_le_rpow_sub_div_two hL1 hj.le
  have hP0 : 0 < (L : ℝ) ^ (((k : ℝ) - j) / 2) := by linarith
  have hPP : ((L ^ j : ℕ) : ℝ) * (L : ℝ) ^ (((k : ℝ) - j) / 2) *
      (L : ℝ) ^ (((k : ℝ) - j) / 2) = ((L ^ k : ℕ) : ℝ) := by
    push_cast
    exact pow_mul_rpow_mul_rpow_eq hL0 j k
  have hejP : ej j * (L : ℝ) ^ (((k : ℝ) - j) / 2) = es := by
    rw [← Nat.cast_sub hj.le]
    exact hej j hj
  have hlt := mul_mul_lt_div_rpow hP1 hPP (norm_nonneg _)
    (hs (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l)) hes0 hes1 hε0 hε2
    (Nat.cast_nonneg _)
  have hej' : ej j = es / (L : ℝ) ^ (((k : ℝ) - j) / 2) := by
    rw [eq_div_iff hP0.ne']
    exact hejP
  have h1 : es / (L : ℝ) ^ (((k : ℝ) - j) / 2) ≤ 1 := (div_le_one hP0).2 (hes1.trans hP1)
  rw [levelFamily_apply_eq_rpow_mul L m T K k a hlev ha j hj.le hN l, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0, hej']
  exact hlt.trans_le (rpow_neg_one_add_two_mul_le (div_pos hes0 hP0) h1 hε0)

/-- **On the polydisc of independent complex marks the level family of the marked field lies in
the sup balls** (QED3.tex 31a47c5 l.17926–17940 at the marked connection
eq:interacting-marked-connections l.17154–17158 with eq:interacting-external-probe-bound
l.17251–17255, at an admitted placement l.17133–17138), a THEOREM: the stop clause of
`stopClauses_norm_sum_mul_periodizedSource_referenceCellForm` discharges the premise of
`norm_levelFamily_lt_rpow_of_norm_le`. WEAKER than the print, said first: the sup ball
e_j^{−1+ε} of the determinant input; the thresholds e_j^{−1+2ε}, e_j^{−1+3ε} of 𝔛_j
(l.17941–17943) are not stated; `‖t_c‖ ≤ τ` on `F` with `τ √h C_β < e_*^{3ε}` is the polydisc
`|t_c| < t_x^+`
(l.17926–17927) for the finite family `F`; `e_* ≤ 1`, `ε ≤ 1/2`, `η ≤ 1`; one bound `B` of the
first and second partials, `C_β = 2 √h (1 + h + 3h²) B`. At the stop field
`a_k = ∑_{c ∈ F} t_c ĉ_c`, `ĉ_c = e⁻¹ L^{-k/2} S_c` (`S_c` the periodized source of the copy
`referenceCellForm p η v β c`, `n = L p`): `L^k ‖a_k‖ < e_*^{-1+3ε}` and
`L^j ‖a_j‖ < e_j^{-1+ε}` below `k`. -/
theorem norm_levelFamily_markedField_lt_rpow (L m T K : ℕ) [NeZero L] (k : ℕ)
    (hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) {p : ℕ}
    (hp : L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p)
    {η e B r h es ε τ : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (he : 0 < e) (hB : 0 < B) (hr : 0 ≤ r)
    (hτ : 0 ≤ τ) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν))
    {z : ProbeSpace} (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hB₁ : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hah : η * ((L ^ k : ℕ) : ℝ) ≤ h) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ c ∈ F, ∀ μ, c μ < 2 * L) (t : (Fin 3 → ℕ) → ℂ)
    (ht : ∀ c ∈ F, ‖t c‖ ≤ τ) (ej : ℕ → ℝ) (hes0 : 0 < es) (hes1 : es ≤ 1)
    (hesh : es ≤ e * √h) (hε0 : 0 ≤ ε) (hε2 : ε ≤ 1 / 2)
    (hpoly : τ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε))
    (hej : ∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es)
    (a : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
      (Fin 3) → ℂ)
    (ha : ∀ j (hj : j < k), a j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
      ((fun l : LatticeLink
          (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
        a (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
          (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
        0)).1)
    (hak : ∀ l, a k l = ∑ c ∈ F, t c * ((e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
      periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) :
    (∀ l, ((L ^ k : ℕ) : ℝ) * ‖a k l‖ < es ^ (-1 + 3 * ε)) ∧
    ∀ j < k, ∀ l, ((L ^ j : ℕ) : ℝ) * ‖a j l‖ < ej j ^ (-1 + ε) := by
  have hN : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hh : 0 < h := by
    have h1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by exact_mod_cast hN
    nlinarith
  have hCβ : 0 ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg h))
      (by nlinarith [sq_nonneg h])) hB.le
  have hcl := (stopClauses_norm_sum_mul_periodizedSource_referenceCellForm (N := L ^ k) hp hη
    hη1 he hN hB hr hτ hβ hβz hB₁ hB₂ hah v hadm F hF t ht (a k) hak).2
  exact norm_levelFamily_lt_rpow_of_norm_le L m T K k a hlev ha ej he hes0 hes1 hesh hCβ hε0
    hε2 hτ hcl hpoly hej

/-- **An elementary step of the closed-disc bound**: for `C ≥ 0` and `x y ≤ z`,
`C x y + B ≤ C z + B`. -/
theorem mul_mul_add_le_mul_add_of_le {C x y z B : ℝ} (hC : 0 ≤ C) (h : x * y ≤ z) :
    C * x * y + B ≤ C * z + B := by
  rw [mul_assoc]
  linarith [mul_le_mul_of_nonneg_left h hC]

/-- Label RV130-ab. THE CONSUMED FORM OF eq:interacting-P-probe-gain. QED3.tex 31a47c5 l.18204–18207
with l.18339–18341: on the closed disc |t|·C_b ≤ e_*^{3ε} (t_x, l.17921–17922), |Σ_X 𝔓_*(X, tĉ_c)| ≤
C_fr e_*^{4ε} + B_wr, the first two summands of B₀ (l.18181), with C_fr, B_wr of l.18176–18179 at
D_β^buf = 2r + 4 (l.16142) and p_β = (D_β^buf/a_* + 2M + 4)³ (l.17284), K_pol read as count₀ and r_*
as L·K′_k. WEAKER than the printed gain: the factor |t|² is not in the conclusion (it is in the open
form …_of_stop_referenceCellForm); not stated: analyticity, evenness, reality, independence of the
cell (l.18200–18202), g_D^0 and B₁. Otherwise weaker as that form (the existential a and ē₀, the
rate before the ceiling, real characters, one bound B with C_β = 2√h(1+h+3h²)B, η ≤ 1, e_* ≤ 1, ε ≤
1/2). BINDER ORDER: ρ, L, ε, α_h; ∃ a; ∀ κ; ∃ ē₀; ∀ C^F, C_P^ph, γ_w; ∀ m, T, K, k and the level
data; ∀ β, z, η, r, B; ∀ p, v, c with the admitted placement (l.17133–17138); ∀ ĉ and the stop
letters; ∀ t; ∀ A: a and ē₀ do not depend on the torus, the levels, the probe, the placement or the
cell.

**eq:interacting-P-probe-gain at one cell copy on the closed mark disc, in the form the
free-log bound uses** (QED3.tex 31a47c5 l.18200–18207 with l.18339–18341:
`|∑_X 𝔓_*(X, t ĉ_c)| ≤ C_fr e_*^{-2ε}|t|² + B_wr ≤ C_fr e_*^{4ε} + B_wr` on `|t| ≤ t_x`,
`t_x = e_*^{3ε}/C_b`, `C_b = 1 + √h C_β`, eq:interacting-mark-radii l.17919–17923; the first two
summands of `B_0`, l.18181), at `D_β^buf = D_β + 4` with `D_β = 2r` (l.16142–16146,
l.17130–17132) and at an admitted placement (l.17133–17138), a THEOREM. WEAKER than the print,
said first: as
`exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_referenceCellForm` apart from
its separation and its `D` — the two clauses separately; the rate `κ` before the
ceiling `ē₀`; real characters; the existential `a` and `ē₀` (that the print's frame implies
them is not shown); `e_* ≤ 1` and `ε ≤ 1/2`; one bound `B` of the first and second partials,
`C_β = 2 √h (1 + h + 3h²) B`; and `η ≤ 1` a hypothesis (the print's `η = L^{-N}`), the support
cube `‖y - z‖ ≤ r` with `Q_β = z + [-(r + 2), r + 2]³`. The periodic separation of that
statement is DERIVED from the placement (`separations_of_admittedPlacement`), and its `D` is the
printed `D_β^buf = 2r + 4 ≥ 2r + 4η`. The bound is on the closed disc `|t| C_b ≤ e_*^{3ε}`, inside
the open polydisc `|t| √h C_β < e_*^{3ε}` of that statement. BINDER ORDER: `ρ, L, ε, α_h`;
`∃ a`; `∀ κ`; `∃ ē₀`; `∀ C^F C_P^ph γ_w`; `∀ m T K k` with the side data; `∀ m_j e_j α_χ`;
`C_d`; `∀ β z η r B`; `∀ p v c` with `n = L p` and the placement; `∀ ĉ a_j a_* e_* h C_β e`;
`∀ t`; `∀ A`: `a` and `ē₀` are uniform in the cell, the placement, the torus and the levels. -/
theorem exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_norm_mul_le_markRadius
    {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      k ≤ K → m + 1 ≤ T + (K - k) →
      ∀ hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1)),
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace) (c : Fin 3 → ℕ),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℝ) (aj : ℕ → ℝ) (as es h Cβ e : ℝ), 0 < h → 0 < e →
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      η * ((L ^ k : ℕ) : ℝ) = as → (as = h / L ∨ as = h / L ^ 2) → es = e * √as → es ≤ 1 →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
      (∀ j < k, 0 < aj j ∧ aj j * (L : ℝ) ^ (k - j) = as ∧
        ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      ∀ t : ℂ, ‖t‖ * (1 + √h * Cβ) ≤ es ^ (3 * ε) →
      ∀ A : ∀ j, LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
        (Fin 3) → ℂ,
      (∀ j (hj : j < k), A j = (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
        ((fun l : LatticeLink
            (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
          A (j + 1) (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m)
            (chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2))) (Equiv.refl (Fin 3)) l)),
          0)).1) →
      A k = (fun l ↦ t * (ĉ l : ℂ)) →
      ‖∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
          accumulatedDeterminant
            (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
            (A := fun j ↦ LatticeLink
              (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
            (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
            (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
              (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
              else ∅)
            (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
              (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                  c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
              (ej j) (αχ j))
            k X (A k)‖ ≤
        2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * (2 * r + 4) ^ 3 *
          ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (4 * ε) +
        16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          ((2 * r + 4) / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) := by
  obtain ⟨a, ha, H⟩ :=
    exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_referenceCellForm hρ hρ1
      L hL hL5 hε hε2 hαh0 hαh1
  refine ⟨a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev mj ej αχ hdata
    Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v c hp hadm ĉ aj as es h Cβ e hh he hĉ has
    hash hese hes1 hCβ hlevj hrs t ht A hA hAk ↦ ?_⟩
  have hsep := (separations_of_admittedPlacement hp (NeZero.pos L) hη1 hr
    (add_le_and_le_sub_of_admittedPlacement hr hadm)).1
  have has0 : 0 < as := by
    rw [← has]
    exact mul_pos hη (by exact_mod_cast pow_pos (NeZero.pos L) k)
  have hes : 0 < es := by
    rw [hese]
    exact mul_pos he (Real.sqrt_pos.2 has0)
  have hCβ0 : 0 ≤ Cβ := by
    rw [hCβ]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg h))
      (by nlinarith [sq_nonneg h])) hB.le
  have hb1 : 1 ≤ 1 + √h * Cβ := le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg h) hCβ0)
  have ht' : ‖t‖ * (√h * Cβ) < es ^ (3 * ε) := by
    have h3 : 0 < es ^ (3 * ε) := Real.rpow_pos_of_pos hes _
    rcases (norm_nonneg t).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      exact h3
    · have e1 : ‖t‖ * (1 + √h * Cβ) = ‖t‖ + ‖t‖ * (√h * Cβ) := by ring
      rw [e1] at ht
      linarith
  have key := (H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev mj ej αχ hdata Cd
    hCd β z η r B hη hr hB hβ hβz hB₁ hB₂ hsep p v c ĉ aj as es h Cβ (2 * r + 4) e hh he hĉ has
    hash hese hes1 hCβ (by linarith) hlevj hrs t ht' A hA hAk).1
  have hCd0 : 0 ≤ Cd := by
    rw [hCd]
    exact determinantCalibConst_nonneg CF CPph (Nat.cast_nonneg _)
  have hc0 : (0 : ℝ) ≤ count₀ := by
    rw [Polymer.count₀_eq]
    positivity
  have hr4 : 0 ≤ 2 * r + 4 := by linarith
  have hbr : 0 ≤ ((L ^ m : ℕ) : ℝ) ^ 2 * (2 * r + 4) ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
      8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hr4 3)) (by positivity))
      (mul_nonneg (by positivity) hh.le)
  have hCfr : 0 ≤ 2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * (2 * r + 4) ^ 3 *
      ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCd0) hc0) (sq_nonneg _)) hbr
  have hpow : es ^ (-2 * ε) * ‖t‖ ^ 2 ≤ es ^ (4 * ε) := by
    have hs1 : ‖t‖ ≤ es ^ (3 * ε) :=
      (le_mul_of_one_le_right (norm_nonneg t) hb1).trans ht
    have hsq : ‖t‖ ^ 2 ≤ (es ^ (3 * ε)) ^ 2 := by gcongr
    have e1 : es ^ (-2 * ε) * (es ^ (3 * ε)) ^ 2 = es ^ (4 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hes.le, ← Real.rpow_add hes]
      congr 1
      push_cast
      ring
    calc es ^ (-2 * ε) * ‖t‖ ^ 2 ≤ es ^ (-2 * ε) * (es ^ (3 * ε)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hes.le _)
      _ = es ^ (4 * ε) := e1
  exact key.trans (mul_mul_add_le_mul_add_of_le hCfr hpow)

end ComplexMarks

end AbelianGauge
