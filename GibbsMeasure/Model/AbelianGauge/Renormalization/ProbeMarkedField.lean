/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellGain

/-!
# The marked field of several cell copies at the stop, and the probe gain at it

eq:interacting-marked-connections (QED3.tex 31a47c5 l.17154–17158) forms the marked field
`𝒞(t) = ∑_c t_c ĉ_c` of the cell copies of l.17144–17153, and eq:interacting-external-probe-bound
(l.17253–17255) bounds it with `|t|_∞` because distinct copies are separated on the periodic
circle and "each evaluation defining the external norm involves at most one copy"
(l.17242–17252). At the carrier objects the copy in the cell `c` is the periodized bond source
`S_c` of `referenceCellForm p η v β c` on `(ℤ/n)³` with `n = L p` (cells of side
`ℓ_c = p η / 2 = R^*/(2L)`, `n = R^*/η`: l.17137, l.17146), and the marked stop probe is
`ĉ = e⁻¹ L^{-k/2} ∑_{c ∈ F} u_c S_c`, so that `t ĉ = ∑_c (t u_c) ĉ_c`.

WEAKER than the print, said first: the marks are `t u_c` with ONE complex `t` and real `u_c`,
`|u_c| ≤ 1` (every real mark vector and its complex multiples; the polydisc of independent
complex marks of l.17927–17928 is not covered, since the stop form takes a real probe times one
complex mark); the first two norms of `|a(t)|_ext` only (the Hölder part unused), compared at one
fine step; the separation of the periodic copies of each cell copy and the separation of distinct
cell copies (a margin `s` of the placement) are hypotheses; for the probe gain the support box of
the sum is the whole torus, so `D ≥ n η = R^*` and `C_fr`, `B_wr` carry the torus side, not
`D_β^buf` (the print states eq:interacting-P-probe-gain at ONE cell `t ĉ_c` only,
l.18200–18206).

* `abs_sum_le_of_ne_zero_imp_eq`: a finite sum with at most one nonzero term is bounded by a
  bound of its terms.
* `eq_of_periodizedSource_referenceCellForm_ne_zero`: supporting bonds of the copies in two cells
  at base sites one fine step apart belong to the same cell (l.17242–17251).
* `stopClauses_mul_sum_periodizedSource_referenceCellForm`: the two stop clauses of the marked
  field with the constants of one copy (l.17251–17255).
* `exists_mem_forall_val_sub_le_of_sum_periodizedSource_referenceCellForm`: the stop box of the
  marked field is the union of the stop boxes of the copies with a nonzero mark.
* `exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_markedField`: the probe gain
  at the stop at the marked field of several cells.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section MarkedField

/-- **A finite sum with at most one nonzero term is bounded by a bound of its terms**: if any two
nonzero terms of `∑_{c ∈ F} g c` have the same index and `|g c| ≤ M` with `M ≥ 0`, then
`|∑_{c ∈ F} g c| ≤ M`. -/
theorem abs_sum_le_of_ne_zero_imp_eq {ι : Type*} (F : Finset ι) (g : ι → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ c ∈ F, |g c| ≤ M)
    (h1 : ∀ c ∈ F, ∀ c' ∈ F, g c ≠ 0 → g c' ≠ 0 → c = c') :
    |∑ c ∈ F, g c| ≤ M := by
  by_cases h : ∃ c ∈ F, g c ≠ 0
  · obtain ⟨c, hc, hgc⟩ := h
    rw [Finset.sum_eq_single_of_mem c hc fun c' hc' hne ↦
      Classical.byContradiction fun h' ↦ hne (h1 c' hc' c hc h' hgc)]
    exact hg c hc
  · rw [Finset.sum_eq_zero fun c hc ↦ Classical.byContradiction fun h' ↦ h ⟨c, hc, h'⟩,
      abs_zero]
    exact hM

/-- **Distinct cell copies have separated supporting bonds** (QED3.tex 31a47c5 l.17242–17251:
"For distinct cells, a separating coordinate on the periodic circle gives distance at least
`ℓ_c/4` … the supporting endpoints of distinct `ĉ_c` are separated"). WEAKER than the print, said
first: the separation is one fine step (base sites differing by `δ`, `|δ_i| ≤ 1`: what the sup
and first-difference norms compare; the print's `1 + 2η_*` stop units also serve the Hölder part);
the margin `s` of the placement and `2 (r + 3η/2) + η < ℓ_c/4 + 2s` are hypotheses. For a
two-form `β` supported in `‖y - z‖ ≤ r`, cells of side `ℓ_c = p η / 2` on `(ℤ/n)³` with
`n = L p`, the centre `z + v` at the margin `ℓ_c/8 + s` from the walls of the first cell, and
cells `c, c'` of `{0, …, 2L - 1}³`: if the periodized source of the copy in `c` is nonzero on a
bond at `x` and that of the copy in `c'` on a bond at `x + δ`, then `c = c'`. -/
theorem eq_of_periodizedSource_referenceCellForm_ne_zero {n L p : ℕ} (hnp : n = L * p)
    {η r s : ℝ} (hη : 0 < η) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (v : ProbeSpace)
    (hadm : ∀ μ, (p : ℝ) * (η / 2) / 8 + s ≤ (z + v) μ ∧
      (z + v) μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8 - s)
    (hs : 2 * (r + 3 * η / 2) + η < (p : ℝ) * (η / 2) / 4 + 2 * s)
    {c c' : Fin 3 → ℕ} (hc : ∀ μ, c μ < 2 * L) (hc' : ∀ μ, c' μ < 2 * L)
    {x x' : Fin 3 → ZMod n} {μ μ' : Fin 3} (δ : Fin 3 → ℤ) (hδ : ∀ i, |δ i| ≤ 1)
    (hx : ∀ i, x' i = x i + ((δ i : ℤ) : ZMod n))
    (h : periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
      (LatticeLink.equivCubicalCell ⟨x, μ⟩) ≠ 0)
    (h' : periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c')
      (LatticeLink.equivCubicalCell ⟨x', μ'⟩) ≠ 0) : c = c' := by
  subst hnp
  simp only [LatticeLink.equivCubicalCell_apply] at h h'
  obtain ⟨y, hyx, hy⟩ := exists_cubicProjHom_eq_abs_sub_le_of_periodizedSource_ne_zero hη.le
    (referenceCellForm_support hβz p η v c) h
  obtain ⟨y', hyx', hy'⟩ := exists_cubicProjHom_eq_abs_sub_le_of_periodizedSource_ne_zero hη.le
    (referenceCellForm_support hβz p η v c') h'
  by_contra hcc
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ c' i := by
    by_contra hall
    push Not at hall
    exact hcc (funext hall)
  have hR : 0 ≤ r + 3 * η / 2 := (abs_nonneg _).trans (hy i)
  have hℓ : 0 < (p : ℝ) * (η / 2) := by linarith [(hadm i).1, (hadm i).2]
  have hxi : ((y' i : ℤ) : ZMod (L * p)) = ((y i + δ i : ℤ) : ZMod (L * p)) := by
    have e1 : x' i = ((y' i : ℤ) : ZMod (L * p)) := (congrFun hyx' i).symm
    have e2 : x i = ((y i : ℤ) : ZMod (L * p)) := (congrFun hyx i).symm
    rw [← e1, hx i, e2, Int.cast_add]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hxi.symm
  have hkR : ((y' i : ℤ) : ℝ) = (y i : ℝ) + (δ i : ℝ) + (L : ℝ) * p * k := by
    have h2 := congrArg (fun m : ℤ ↦ (m : ℝ)) hk
    push_cast at h2
    linarith
  have hsep := le_abs_sub_sub_of_cells (hc i) (hc' i) hi
    (wallCentre_mem_cell (z := z + v) (n := p) (η := η / 2) (r := s) c i (hadm i))
    (wallCentre_mem_cell (z := z + v) (n := p) (η := η / 2) (r := s) c' i (hadm i)) hℓ (-k)
  have hδi : |η * (δ i : ℝ)| ≤ η := by
    rw [abs_mul, abs_of_pos hη]
    have h1 : |(δ i : ℝ)| ≤ 1 := by exact_mod_cast hδ i
    exact mul_le_of_le_one_right hη.le h1
  have key : wallCentre p (η / 2) c (z + v) i - wallCentre p (η / 2) c' (z + v) i -
      2 * (L : ℝ) * ((p : ℝ) * (η / 2)) * ((-k : ℤ) : ℝ) =
      -(η * (y i : ℝ) - wallCentre p (η / 2) c (z + v) i) +
        (η * (y' i : ℝ) - wallCentre p (η / 2) c' (z + v) i) - η * (δ i : ℝ) := by
    rw [hkR]
    push_cast
    ring
  have hle : |wallCentre p (η / 2) c (z + v) i - wallCentre p (η / 2) c' (z + v) i -
      2 * (L : ℝ) * ((p : ℝ) * (η / 2)) * ((-k : ℤ) : ℝ)| ≤ 2 * (r + 3 * η / 2) + η := by
    rw [key]
    have a1 := abs_le.1 (hy i)
    have a2 := abs_le.1 (hy' i)
    have a3 := abs_le.1 hδi
    exact abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- **The two stop clauses of the marked field** (QED3.tex 31a47c5 l.17251–17255: "each
evaluation defining the external norm involves at most one copy, so
`|a(t)|_ext ≤ C_β |t|_∞ / e`"), in the premise form of the stop-level probe gain. WEAKER than the
print, said first: the first two norms (the first differences and the sup), `6 B η √η` for
`2 a_s^{3/2} |β|_{C²}`, one bound `B`; real marks `|u_c| ≤ 1` (the bound with `|t|_∞` is read at
`t ĉ`, `|t u|_∞ ≤ ‖t‖`); the separation `2 (r + 5η/2) < n η` of the periodic copies of each cell
copy, the margin `s` and `2 (r + 3η/2) + η < ℓ_c/4 + 2s` are hypotheses. For a smooth two-form
`β` supported in `‖y - z‖ ≤ r` with first and second partials bounded by `B > 0`, cells of side
`p η / 2` on `(ℤ/n)³`, `n = L p`, a finite set `F` of cells of `{0, …, 2L - 1}³` and marks `u`,
at `ĉ(l) = e⁻¹ N^{-1/2} ∑_{c ∈ F} u_c S_c(l)` the two clauses hold with the SAME
`G = e⁻¹ N^{-1/2} · 6 B η √η` and the SAME `C_β = 2 √h (1 + h + 3h²) B` as one copy. -/
theorem stopClauses_mul_sum_periodizedSource_referenceCellForm {n N L p : ℕ} (hnp : n = L * p)
    {η e B r h s : ℝ} (hη : 0 < η) (he : 0 < e) (hN : 0 < N) (hB : 0 < B)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r)
    (hB₁ : ∀ a μ ν y, |partialDeriv a (β μ ν) y| ≤ B)
    (hB₂ : ∀ a b μ ν y, |partialDeriv a (partialDeriv b (β μ ν)) y| ≤ B)
    (hsep : 2 * (r + 3 * η / 2 + η) < n * η) (hah : η * N ≤ h) (v : ProbeSpace)
    (hadm : ∀ μ, (p : ℝ) * (η / 2) / 8 + s ≤ (z + v) μ ∧
      (z + v) μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8 - s)
    (hs : 2 * (r + 3 * η / 2) + η < (p : ℝ) * (η / 2) / 4 + 2 * s)
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ c ∈ F, ∀ μ, c μ < 2 * L) (u : (Fin 3 → ℕ) → ℝ)
    (hu : ∀ c ∈ F, |u c| ≤ 1) (ĉ : LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ)
    (hĉ : ∀ l, ĉ l = e⁻¹ * (√(N : ℝ))⁻¹ * ∑ c ∈ F, u c *
      periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
        (LatticeLink.equivCubicalCell l)) :
    (∀ (μ ν : Fin 3) (x : Fin 3 → ZMod n),
      |ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩| ≤ e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η))) ∧
    0 < e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η)) ∧
    (N : ℝ) ^ 2 * (e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η))) ≤
      2 * √h * (1 + h + 3 * h ^ 2) * B / e ∧
    ∀ l, (N : ℝ) * |ĉ l| ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B / e := by
  obtain ⟨ĉc, hĉc⟩ : ∃ ĉc : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ,
      ĉc = fun c l ↦ e⁻¹ * (√(N : ℝ))⁻¹ * periodizedSource (fun _ ↦ n) η
        (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l) := ⟨_, rfl⟩
  have hĉ' : ∀ l, ĉ l = ∑ c ∈ F, u c * ĉc c l := fun l ↦ by
    simp only [hĉ, hĉc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have H := fun c ↦ stopClauses_mul_periodizedSource_referenceCellForm (n := n) (N := N) hη he
    hN hB hβ hβz hB₁ hB₂ hsep hah p v c (ĉc c) fun l ↦ by rw [hĉc]
  obtain ⟨-, hG, hG2, -⟩ := H 0
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hone : ∀ c ∈ F, ∀ c' ∈ F, ∀ (x x' : Fin 3 → ZMod n) (μ μ' : Fin 3) (δ : Fin 3 → ℤ),
      (∀ i, |δ i| ≤ 1) → (∀ i, x' i = x i + ((δ i : ℤ) : ZMod n)) →
      ĉc c ⟨x, μ⟩ ≠ 0 → ĉc c' ⟨x', μ'⟩ ≠ 0 → c = c' :=
    fun c hc c' hc' _ _ _ _ δ hδ hx h1 h2 ↦ by
      simp only [hĉc] at h1 h2
      exact eq_of_periodizedSource_referenceCellForm_ne_zero hnp hη hβz v hadm hs (hF c hc)
        (hF c' hc') δ hδ hx (right_ne_zero_of_mul h1) (right_ne_zero_of_mul h2)
  have hδ0 : ∀ i, |(0 : Fin 3 → ℤ) i| ≤ 1 := fun i ↦ by simp
  have hx0 : ∀ (x : Fin 3 → ZMod n) i, x i = x i + (((0 : Fin 3 → ℤ) i : ℤ) : ZMod n) :=
    fun x i ↦ by simp
  refine ⟨fun μ ν x ↦ ?_, hG, hG2, fun l ↦ ?_⟩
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
    have hsum : ĉ ⟨x + Pi.single ν 1, μ⟩ - ĉ ⟨x, μ⟩ =
        ∑ c ∈ F, u c * (ĉc c ⟨x + Pi.single ν 1, μ⟩ - ĉc c ⟨x, μ⟩) := by
      rw [hĉ', hĉ', ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [hsum]
    have hnz : ∀ c, u c * (ĉc c ⟨x + Pi.single ν 1, μ⟩ - ĉc c ⟨x, μ⟩) ≠ 0 →
        ĉc c ⟨x + Pi.single ν 1, μ⟩ ≠ 0 ∨ ĉc c ⟨x, μ⟩ ≠ 0 := fun c hc ↦ by
      by_cases h1 : ĉc c ⟨x + Pi.single ν 1, μ⟩ = 0
      · by_cases h2 : ĉc c ⟨x, μ⟩ = 0
        · exact (hc (by rw [h1, h2]; ring)).elim
        · exact Or.inr h2
      · exact Or.inl h1
    refine abs_sum_le_of_ne_zero_imp_eq F _ hG.le (fun c hc ↦ ?_) fun c hc c' hc' h1 h2 ↦ ?_
    · rw [abs_mul]
      calc |u c| * |ĉc c ⟨x + Pi.single ν 1, μ⟩ - ĉc c ⟨x, μ⟩|
          ≤ 1 * (e⁻¹ * (√(N : ℝ))⁻¹ * (√η * (6 * B * η))) :=
            mul_le_mul (hu c hc) ((H c).1 μ ν x) (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rcases hnz c h1 with h1 | h1 <;> rcases hnz c' h2 with h2 | h2
      · exact hone c hc c' hc' _ _ μ μ 0 hδ0 (hx0 _) h1 h2
      · exact hone c hc c' hc' _ _ μ μ _ hδ2 hx2 h1 h2
      · exact hone c hc c' hc' _ _ μ μ _ hδ1 hx1 h1 h2
      · exact hone c hc c' hc' _ _ μ μ 0 hδ0 (hx0 _) h1 h2
  · have hM : 0 ≤ 2 * √h * (1 + h + 3 * h ^ 2) * B / e :=
      (mul_nonneg hN0 (abs_nonneg _)).trans ((H 0).2.2.2 l)
    have hsum : (N : ℝ) * ĉ l = ∑ c ∈ F, (N : ℝ) * (u c * ĉc c l) := by
      rw [hĉ', Finset.mul_sum]
    rw [← abs_of_nonneg hN0, ← abs_mul, hsum]
    refine abs_sum_le_of_ne_zero_imp_eq F _ hM (fun c hc ↦ ?_) fun c hc c' hc' h1 h2 ↦ ?_
    · rw [abs_mul, abs_mul, abs_of_nonneg hN0]
      calc (N : ℝ) * (|u c| * |ĉc c l|) = |u c| * ((N : ℝ) * |ĉc c l|) := by ring
        _ ≤ 1 * (2 * √h * (1 + h + 3 * h ^ 2) * B / e) :=
            mul_le_mul (hu c hc) ((H c).2.2.2 l) (mul_nonneg hN0 (abs_nonneg _)) zero_le_one
        _ = _ := one_mul _
    · have hs1 : ĉc c l ≠ 0 := fun h0 ↦ h1 (by rw [h0]; ring)
      have hs2 : ĉc c' l ≠ 0 := fun h0 ↦ h2 (by rw [h0]; ring)
      exact hone c hc c' hc' l.1 l.1 l.2 l.2 0 hδ0 (hx0 _) hs1 hs2

/-- **The stop box of the marked field is the union of the boxes of its copies** (QED3.tex
31a47c5 l.17242–17244: "The image of `v + Q_β` under each wall map lies in
`∏_μ [c_μ ℓ_c + ℓ_c/8, (c_μ + 1) ℓ_c - ℓ_c/8]`", with l.17214–17216, l.17230–17231). WEAKER than
the print, said first: forward boxes of side `⌊2R/η⌋ + 1`, `R = r + 3η/2`, as
`forall_val_sub_le_of_mul_periodizedSource`. For every multiple `κ ∑_{c ∈ F} u_c S_c` of the
marked sum, a supporting bond (at `x` or at `x - e_μ`) lies in the forward box of the copy of
SOME cell `c ∈ F` with `u_c ≠ 0`, from `⌈(W_c (z + v) - R)/η⌉ mod n`. -/
theorem exists_mem_forall_val_sub_le_of_sum_periodizedSource_referenceCellForm {n : ℕ} {η : ℝ}
    (hη : 0 < η) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace} {r : ℝ}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (p : ℕ) (v : ProbeSpace)
    (F : Finset (Fin 3 → ℕ)) (u : (Fin 3 → ℕ) → ℝ) (κ : ℝ) (x : Fin 3 → ZMod n) (μ : Fin 3)
    (hx : κ * ∑ c ∈ F, u c * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
          (LatticeLink.equivCubicalCell ⟨x, μ⟩) ≠ 0 ∨
        κ * ∑ c ∈ F, u c * periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β c)
          (LatticeLink.equivCubicalCell ⟨x - Pi.single μ 1, μ⟩) ≠ 0) :
    ∃ c ∈ F, u c ≠ 0 ∧ ∀ ν, (x ν - (fun i ↦
      ((⌈(wallCentre p (η / 2) c (z + v) i - (r + 3 * η / 2)) / η⌉ : ℤ) : ZMod n)) ν).val ≤
        ⌊2 * (r + 3 * η / 2) / η⌋₊ + 1 := by
  rcases hx with hx | hx
  · obtain ⟨c, hc, hcu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hx)
    exact ⟨c, hc, left_ne_zero_of_mul hcu,
      forall_val_sub_le_of_mul_periodizedSource_referenceCellForm hη hβz p v c (u c) x μ
        (Or.inl hcu)⟩
  · obtain ⟨c, hc, hcu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hx)
    exact ⟨c, hc, left_ne_zero_of_mul hcu,
      forall_val_sub_le_of_mul_periodizedSource_referenceCellForm hη hβz p v c (u c) x μ
        (Or.inr hcu)⟩

/-- Label RV133-d. NO PRINTED SENTENCE. The print states the probe gain at one cell (QED3.tex
31a47c5 l.18204–18206) and has no gain at the marked field 𝒞(t) = Σ_c t_c ĉ_c of several cells; its
chain consumes the gain at one cell with one complex mark (l.18240, l.18339) and bounds the
components of two or more cells by eq:interacting-P-bound and the separation (l.18997–19007). This
statement is the stop form at a real probe Σ_{c∈F} u_c ĉ_c, |u_c| ≤ 1, times one complex mark t,
with the whole torus as support box: D ≥ nη = R^* stands in C_fr and B_wr where the one-cell
statement has D_β^buf and p_β. It is not counted toward eq:interacting-P-probe-gain and is not on
the route. What it shows of the print: the two clauses of eq:interacting-external-probe-bound for
the marked sum with the constants of one copy (l.17251–17255, sup and first differences only), from
the separation of distinct copies (l.17242–17251), which the admitted-placement form derives from
l.17135–17138 and η ≤ 1. Binder order and the other hypotheses as the one-cell statement.

**eq:interacting-P-probe-gain at the stop at the marked field of several cells** (QED3.tex
31a47c5 l.18200–18206 with its proof l.18240–18339, at the marked connection `𝒞(t) = ∑_c t_c ĉ_c`
of eq:interacting-marked-connections l.17154–17158, with eq:interacting-external-probe-bound
l.17242–17255), a THEOREM: no premise is another statement's conclusion. WEAKER than the print,
said first: the print states the probe gain at ONE cell `t ĉ_c` only; at the marked sum the
support box is the whole torus, so `D ≥ n η = R^*` (the torus side, l.17146) enters `C_fr` and
`B_wr` in place of `D_β^buf` and `p_β`; the marks are `t u_c` with one complex `t` and real
`|u_c| ≤ 1` (every real mark vector and its complex multiples; the polydisc of independent complex
marks, l.17927–17928, is not covered); the two clauses separately (the Hölder part unused); the
separations are hypotheses; real characters; the
existential `a`, `ē₀` (that the print's frame implies them is not shown); `e_* ≤ 1`, `ε ≤ 1/2`.
NOT THE PRINT'S, named: the separation `2 (r + 5η/2) < n η` of the periodic copies of each cell
copy; the margin `s` of the placement in the first cell with `2 (r + 3η/2) + η < ℓ_c/4 + 2s`
(the separation of distinct copies); one bound `B > 0` of the first and second partials of `β`
(for `|β|_{C³}`); `D ≥ n η`; the equation of the stop probe. The cell side `ℓ_c = p η / 2` with
`n = L p` is the print's `ℓ_c = R^*/(2L)`, `n = R^*/η` (l.17137, l.17146). BINDER ORDER: `ρ, L,
ε, α_h`; `∃ a`; `∀ κ` (the rate); `∃ ē₀`; `∀ C^F C_P^ph γ_w`; `∀ m T K k` with the side data;
`∀ m_j e_j α_χ`; `C_d`; `∀ β z η r B` (the source, the periodic separation); `∀ p v s` (cell side,
placement, margin); `∀ F u` (the cells and the marks); `∀ ĉ a_j a_* e_* h C_β D e`; `∀ t`; `∀ A`.
So `a` depends on `ρ, L, ε, α_h` only and `ē₀` also on `κ`; both are uniform in the cells, the
marks, the placement, the torus and the levels. Then for every family `A` of the flow with
`A_k = t ĉ = ∑_{c ∈ F} (t u_c) ĉ_c`, both bounds of the stop form hold with the printed `C_fr` and
`B_wr`. Proof: `exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_calib` with
the two clauses from `stopClauses_mul_sum_periodizedSource_referenceCellForm` (the constants of
one copy) and the box of the whole torus (`z_s = 0`, `w = n`, `w η ≤ D`). -/
theorem exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_markedField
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
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → 0 ≤ r →
      0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (v : ProbeSpace) (s : ℝ),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ μ, (p : ℝ) * (η / 2) / 8 + s ≤ (z + v) μ ∧
        (z + v) μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8 - s) →
      2 * (r + 3 * η / 2) + η < (p : ℝ) * (η / 2) / 4 + 2 * s →
      ∀ (F : Finset (Fin 3 → ℕ)) (u : (Fin 3 → ℕ) → ℝ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      (∀ c ∈ F, |u c| ≤ 1) →
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℝ) (aj : ℕ → ℝ) (as es h Cβ D e : ℝ), 0 < h → 0 < e →
      (∀ l, ĉ l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ * ∑ c ∈ F, u c *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      η * ((L ^ k : ℕ) : ℝ) = as → (as = h / L ∨ as = h / L ^ 2) → es = e * √as → es ≤ 1 →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B →
      ((L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) : ℕ) : ℝ) * η ≤ D →
      (∀ j < k, 0 < aj j ∧ aj j * (L : ℝ) ^ (k - j) = as ∧
        ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      ∀ t : ℂ, ‖t‖ * (√h * Cβ) < es ^ (3 * ε) →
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
        2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
          8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (-2 * ε) * ‖t‖ ^ 2 +
        16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) ∧
      ‖∑ j ∈ range k, ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K j),
          externalDeterminant
            (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j)
              (αχ j)) X (A j)‖ ≤
        2592 * Cd * count₀ * Cβ ^ 2 * (((L ^ m : ℕ) : ℝ) ^ 2 * D ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) +
          8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h) * es ^ (-2 * ε) * ‖t‖ ^ 2 +
        16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ *
          (D / as + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3 *
          Real.exp (-((L * chamberFlowSide L m T K k : ℕ) : ℝ)) := by
  obtain ⟨a, ha, H⟩ :=
    exists_fermionThreshold_norm_sum_accumulatedDeterminant_le_of_stop_calib hρ hρ1 L hL hL5 hε
      hε2 hαh0 hαh1
  refine ⟨a, ha, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev mj ej αχ hdata
    Cd hCd β z η r B hη hr hB hβ hβz hB₁ hB₂ hsep p v s hp hadm hs F u hF hu ĉ aj as es h Cβ D e
    hh he hĉ has hash hese hes1 hCβ hD haj hside t ht A hA hAk ↦ ?_⟩
  have hL0 : 0 < L := NeZero.pos L
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hL0 k
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have has0 : 0 < as := by
    rw [← has]
    exact mul_pos hη hLk
  have hash' : as ≤ h := by
    rcases hash with rfl | rfl
    · exact div_le_self hh.le hL1
    · exact div_le_self hh.le (one_le_pow₀ hL1)
  have hes0 : 0 < es := by
    rw [hese]
    exact mul_pos he (Real.sqrt_pos.2 has0)
  have hesh : es ≤ e * √h := by
    rw [hese]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hash') he.le
  have hK' : ∀ j < k, Odd (chamberFlowSide L m T K j) ∧ 13 ≤ chamberFlowSide L m T K j := by
    intro j hj
    obtain ⟨h1, h2⟩ := hlev j hj
    unfold chamberFlowSide
    refine ⟨hL.pow, ?_⟩
    calc 13 ≤ L ^ 2 := by nlinarith
      _ ≤ L ^ (T + (K - j) - m - 1) := Nat.pow_le_pow_right hL0 (by omega)
  have hCβ0 : 0 ≤ Cβ := by
    rw [hCβ]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg h))
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity)).le) hB.le
  obtain ⟨hdiff, hG, hG2, hsup⟩ := stopClauses_mul_sum_periodizedSource_referenceCellForm
    (N := L ^ k) hp hη he (pow_pos hL0 k) hB hβ hβz hB₁ hB₂ hsep (has.trans_le hash') v hadm hs
    F hF u hu ĉ hĉ
  have hK0 : 0 < chamberFlowSide L m T K k := by
    unfold chamberFlowSide
    exact pow_pos hL0 _
  have : NeZero (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) :=
    ⟨(Nat.mul_pos (pow_pos hL0 k) (Nat.mul_pos hL0 (Nat.mul_pos (pow_pos hL0 m) hK0))).ne'⟩
  have hw := cast_div_pow_mul_le_of_mul_le (L := L) (M := L ^ m) (k := k) hL0 (pow_pos hL0 m) hη
    (by exact_mod_cast has) hD
  have hD0 : 0 ≤ D := (mul_nonneg (Nat.cast_nonneg _) hη.le).trans hD
  exact H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hkK hmk hlev hK' mj ej αχ hdata Cd hCd ĉ
    _ 0 (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) hdiff hG
    (fun x μ _ ν ↦ by rw [Pi.zero_apply, sub_zero]; exact (ZMod.val_lt _).le) aj as es h Cβ D e
    has0 hes0 hh hD0 he hCβ0 hash hese hesh hes1 (by rw [hCβ]; exact hG2)
    (fun l ↦ by rw [hCβ]; exact hsup l) hw haj hside t ht A hA hAk

end MarkedField

end AbelianGauge
