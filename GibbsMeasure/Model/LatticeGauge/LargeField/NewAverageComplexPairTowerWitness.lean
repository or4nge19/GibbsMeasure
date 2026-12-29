/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NewAverageComplexPairTower
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DiagonalExp

/-!
# A joint witness of the composite bound along the levels at a non-flat complex background

The hypotheses of `exists_norm_fderiv_contourFamily_pairChart_composite_le` (the composite of the
linear parts of the pair charts of the new average of CMP 109 (0.4) along the levels, on link sets
closed under the double blocks) hold together on `Matrix (Fin 2) (Fin 2) ℂ` in four dimensions at
a background that is complex, not Hermitian, not commutative and not flat on a plaquette read by
the composite.

* `plaquetteHolonomy_expField_ne_one_of_imaginary_diagonal`: one link `(s i) diag (1, -1)`,
  `s ≠ 0` real, on a plaquette whose other links are `0` gives a holonomy `≠ 1`;
* `backwardCone_closed_doubleBlockLinks`: the backward cone of a link is closed under the double
  blocks;
* `plaquetteLinks_mem_doubleBlockLinks`: a plaquette at the corner `y - e_μ - e_ν` of the block of
  `c₋` (`y` its centre, `L ≥ 2`) lies in the double block of `c`;
* `imaginaryPauli_mul_ne`, `star_imaginaryPauli_ne`: the two values used do not commute, and one
  is not Hermitian;
* `exists_norm_fderiv_contourFamily_pairChart_composite_joint`: the joint witness (`i = 0`,
  `K = 2`, every `L ≥ 2`, every threshold `M₀`, every torus `N ≥ M₀`, every coarse link `c₀`).
-/

@[expose] public section

open Finset Complex
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section W1
variable {ι : Type*}

/-- **A plaquette with one imaginary diagonal link is not flat**: if the field is
`(s i) diag (1, -1)` on the link `⟨x, μ⟩` of the plaquette `⟨x, μ, ν⟩` and `0` on its other three
links, `s ≠ 0` real, the holonomy of `exp (i Y)` around the plaquette is
`diag (e^{-s}, e^{s}) ≠ 1`. -/
theorem plaquetteHolonomy_expField_ne_one_of_imaginary_diagonal [LinearOrder ι] {M : ℕ}
    {μ ν : ι} (hμν : μ < ν) (x : ι → ZMod M)
    {Y : LatticeLink (ι → ZMod M) ι → Matrix (Fin 2) (Fin 2) ℂ} {s : ℝ} (hs : s ≠ 0)
    (hY0 : Y ⟨x, μ⟩ = ((s : ℂ) * I) • Matrix.diagonal ![(1 : ℂ), -1])
    (hY1 : Y ⟨x + Pi.single μ 1, ν⟩ = 0) (hY2 : Y ⟨x + Pi.single ν 1, μ⟩ = 0)
    (hY3 : Y ⟨x, ν⟩ = 0) :
    plaquetteHolonomy (Pi.single · 1) (expField Y) ⟨x, μ, ν, hμν⟩ ≠ 1 := by
  intro h1
  have hone : ∀ l, Y l = 0 → expField Y l = 1 := fun l hl ↦ Units.ext (by simp [hl])
  simp only [plaquetteHolonomy, squareHolonomy] at h1
  rw [hone _ hY1, hone _ hY2, hone _ hY3] at h1
  simp only [inv_one, mul_one] at h1
  have h2 := congrArg Units.val h1
  simp only [coe_expField, hY0, Units.val_one] at h2
  have h3 : (I • (((s : ℂ) * I) • Matrix.diagonal ![(1 : ℂ), -1]) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![((-s : ℝ) : ℂ), ((s : ℝ) : ℂ)] := by
    rw [smul_smul, ← Matrix.diagonal_smul]
    congr 1
    funext k
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
        mul_one, Complex.ofReal_neg]
      linear_combination (s : ℂ) * I_sq
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Pi.smul_apply, smul_eq_mul]
      linear_combination -(s : ℂ) * I_sq
  rw [h3, Matrix.exp_diagonal, Pi.exp_def] at h2
  have h4 := congrFun (congrFun h2 0) 0
  simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.cons_val_zero] at h4
  rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp] at h4
  have h5 : Real.exp (-s) = 1 := by exact_mod_cast h4
  exact hs (by simpa using (Real.exp_eq_one_iff (-s)).1 h5)
end W1

section W23
variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The backward cone of a link is closed under the double blocks**: for a link `c₀` of level
`j`, the links of level `m ≥ j` whose two end points have their sites of level `j` in
`{c₀₋, c₀₊}` contain the double block of each of their members. -/
theorem backwardCone_closed_doubleBlockLinks {L N : ℕ} [NeZero L] [NeZero N] {j : ℕ}
    (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) {m : ℕ} (hjm : j ≤ m)
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    (hc : (towerIndex L N m j c.site = c₀.site ∨
        towerIndex L N m j c.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site ∨
        towerIndex L N m j (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1))
    {l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι}
    (hl : l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c) :
    (towerIndex L N (m + 1) j l.site = c₀.site ∨
        towerIndex L N (m + 1) j l.site = c₀.site + Pi.single c₀.dir 1) ∧
      (towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site ∨
        towerIndex L N (m + 1) j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) := by
  have hl' := LargeField.mem_doubleBlockLinks.1 hl
  exact ⟨towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc hl'.1,
    towerIndex_succ_eq_or_of_torusBlockIndex_eq_or hjm c₀ hc hl'.2⟩


/-- **A corner plaquette of a block lies in the double block**: for `L ≥ 2`, distinct directions
`μ`, `ν` and the site `x = y - e_μ - e_ν`, `y` the centre of the block of `c₋`, the four links of
the plaquette `⟨x, μ, ν⟩` have both end points in that block. -/
theorem plaquetteLinks_mem_doubleBlockLinks {L M : ℕ} [NeZero L] [NeZero M] (hL : 2 ≤ L)
    (c : LatticeLink (ι → ZMod M) ι) {μ ν : ι} (hμν : μ ≠ ν) {x : ι → ZMod (L * M)}
    (hx : x = torusBlockCenter L M c.site +
      fun κ ↦ (((-Pi.single μ 1 - Pi.single ν 1 : ι → ℤ) κ : ℤ) : ZMod (L * M))) :
    (⟨x, μ⟩ : LatticeLink (ι → ZMod (L * M)) ι) ∈ LargeField.doubleBlockLinks L M c ∧
      (⟨x + Pi.single μ 1, ν⟩ : LatticeLink (ι → ZMod (L * M)) ι) ∈
        LargeField.doubleBlockLinks L M c ∧
      (⟨x + Pi.single ν 1, μ⟩ : LatticeLink (ι → ZMod (L * M)) ι) ∈
        LargeField.doubleBlockLinks L M c ∧
      (⟨x, ν⟩ : LatticeLink (ι → ZMod (L * M)) ι) ∈ LargeField.doubleBlockLinks L M c := by
  have h2 : 1 ≤ L / 2 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by omega)
  have hidx (n : ι → ℤ) (hn : ∀ κ, n κ = 0 ∨ n κ = -1) :
      torusBlockIndex L M (torusBlockCenter L M c.site +
        fun κ ↦ ((n κ : ℤ) : ZMod (L * M))) = c.site := by
    have hmem : n ∈ (blockOffsets L : Finset (ι → ℤ)) := by
      rw [mem_blockOffsets]
      intro κ
      rcases hn κ with h | h <;> rw [h] <;> omega
    have h := torusBlockIndex_torusBlockCenter_add_sum (L := L) (N := M) c.site hmem
    rwa [sum_zsmul_single_one] at h
  have hadd (n : ι → ℤ) (κ : ι) :
      (torusBlockCenter L M c.site + fun ν' ↦ ((n ν' : ℤ) : ZMod (L * M))) + Pi.single κ 1 =
        torusBlockCenter L M c.site +
          fun ν' ↦ (((n + Pi.single κ (1 : ℤ) : ι → ℤ) ν' : ℤ) : ZMod (L * M)) := by
    funext ν'
    by_cases h : ν' = κ
    · subst h
      simp [add_assoc]
    · simp [Pi.single_apply, h]
  have hent (n : ι → ℤ) (hn : ∀ κ, (κ = μ → n κ = 0 ∨ n κ = -1) ∧ (κ = ν → n κ = 0 ∨ n κ = -1) ∧
      (κ ≠ μ → κ ≠ ν → n κ = 0)) : ∀ κ, n κ = 0 ∨ n κ = -1 := by
    intro κ
    by_cases h1 : κ = μ
    · exact (hn κ).1 h1
    · by_cases h2 : κ = ν
      · exact (hn κ).2.1 h2
      · exact Or.inl ((hn κ).2.2 h1 h2)
  have hνμ : ν ≠ μ := fun h ↦ hμν h.symm
  have i0 := hidx (-Pi.single μ 1 - Pi.single ν 1) (hent _ fun κ ↦
    ⟨fun h ↦ by subst h; simp [hμν],
      fun h ↦ by subst h; simp [hνμ],
      fun h1 h2 ↦ by simp [h1, h2]⟩)
  have iμ := hidx (-Pi.single μ 1 - Pi.single ν 1 + Pi.single μ 1) (hent _ fun κ ↦
    ⟨fun h ↦ by subst h; simp [hμν],
      fun h ↦ by subst h; simp [hνμ],
      fun h1 h2 ↦ by simp [h1, h2]⟩)
  have iν := hidx (-Pi.single μ 1 - Pi.single ν 1 + Pi.single ν 1) (hent _ fun κ ↦
    ⟨fun h ↦ by subst h; simp [hμν],
      fun h ↦ by subst h; simp [hνμ],
      fun h1 h2 ↦ by simp [h1, h2]⟩)
  have iμν := hidx (-Pi.single μ 1 - Pi.single ν 1 + Pi.single μ 1 + Pi.single ν 1)
    (hent _ fun κ ↦
    ⟨fun h ↦ by subst h; simp [hμν],
      fun h ↦ by subst h; simp [hνμ],
      fun h1 h2 ↦ by simp [h1, h2]⟩)
  have iνμ := hidx (-Pi.single μ 1 - Pi.single ν 1 + Pi.single ν 1 + Pi.single μ 1)
    (hent _ fun κ ↦
    ⟨fun h ↦ by subst h; simp,
      fun h ↦ by subst h; simp [hνμ],
      fun h1 h2 ↦ by simp [h1]⟩)
  simp only [LargeField.mem_doubleBlockLinks]
  subst hx
  simp only [hadd]
  exact ⟨⟨Or.inl i0, Or.inl iμ⟩, ⟨Or.inl iμ, Or.inl iμν⟩, ⟨Or.inl iν, Or.inl iνμ⟩,
    ⟨Or.inl i0, Or.inl iν⟩⟩
end W23

section W4
/-- **Two imaginary Pauli values do not commute**: for real `s ≠ 0`,
`(s i) diag (1, -1)` and `(s i) σ₁` have different products in the two orders (the `(0, 1)`
entries are `-s²` and `s²`). -/
theorem imaginaryPauli_mul_ne {s : ℝ} (hs : s ≠ 0) :
    (((s : ℂ) * I) • Matrix.diagonal ![(1 : ℂ), -1]) * (((s : ℂ) * I) • !![(0 : ℂ), 1; 1, 0]) ≠
      (((s : ℂ) * I) • !![(0 : ℂ), 1; 1, 0]) *
        (((s : ℂ) * I) • Matrix.diagonal ![(1 : ℂ), -1]) := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.smul_of, Matrix.smul_cons, smul_eq_mul,
    mul_zero, mul_one, Matrix.smul_empty, Fin.isValue, Matrix.mul_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Matrix.cons_val_zero, mul_ite, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ite_mul, zero_mul, sum_ite_eq, mem_univ,
    ↓reduceIte, sum_ite_eq', mul_neg] at h01
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have : (2 : ℂ) * ((s : ℂ) * I) ^ 2 = 0 := by linear_combination h01
  simp [hs', I_ne_zero] at this

/-- **An imaginary Pauli value is not Hermitian**: `(s i) diag (1, -1)` for real `s ≠ 0`. -/
theorem star_imaginaryPauli_ne {s : ℝ} (hs : s ≠ 0) :
    star (((s : ℂ) * I) • Matrix.diagonal ![(1 : ℂ), -1]) ≠
      ((s : ℂ) * I) • Matrix.diagonal ![(1 : ℂ), -1] := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.star_apply, Matrix.smul_apply,
    Matrix.diagonal_apply_eq, Matrix.cons_val_zero, smul_eq_mul, mul_one, star_mul',
    RCLike.star_def, conj_ofReal, conj_I, mul_neg] at h00
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have : (2 : ℂ) * ((s : ℂ) * I) = 0 := by linear_combination -h00
  simp [hs', I_ne_zero] at this
end W4

/-- **Joint witness of the composite bound for the new average of CMP 109 (0.4)**
(`exists_norm_fderiv_contourFamily_pairChart_composite_le`) at a non-flat complex background:
on `Matrix (Fin 2) (Fin 2) ℂ` in four dimensions, for `L ≥ 2`, `i = 0`, `K = 2`, every threshold
`M₀` of the flat step (`2 (R + 1) ≤ L M₀`, `R = coarsePlaquetteRadius`), every torus `N ≥ M₀` and
every coarse link `c₀`: with `P` the backward cone of `c₀` (links of level `m` whose end points
have their sites of level `0` in `{c₀₋, c₀₊}`), there are a background `Y` and a link `c₁ ∈ P 1`
such that the plaquette `⟨x, 0, 1⟩` lies in the double block of `c₁` and `exp (i Y 2)` is not flat
there, two values of `Y 2` do not commute, a value of `Y 2` is not Hermitian (`Y 2` is
`(s i) diag (1, -1)` on one link and `(s i) σ₁` on one other, `s = r / (8 (‖σ₃‖ + ‖σ₁‖)) > 0`,
`0` elsewhere; `Y 1 = 0`), `‖Y m l‖ ≤ r / 4 = ρ` everywhere, `P` is closed under the double blocks,
and for every finest field `w` the composite `v` with `v 2 = w` (by a match) satisfies the
recursion and the row bound of the theorem. REGIME PREMISES: `r` is the theorem's radius (it
depends on `L` and the algebra; `d = 4` here), the background radius `ρ = r / 4` and the threshold
`M₀` are its premises; all are met here for every `N ≥ M₀`.

Exercises: (i) premise satisfiability of `exists_norm_fderiv_contourFamily_pairChart_composite_le`
at `i = 0`, `K = 2` (the row bound is that theorem's conclusion, restated); (iii) curvature: the
plaquette `⟨x, 0, 1⟩` of `exp (i Y 2)` is not `1` and its links lie in the double block of
`c₁ ∈ P 1`, read by the step `2 → 1` at `c₁`; the step `1 → 0` is at the flat background
(`Y 1 = 0`). The non-commuting and the non-Hermitian conjuncts are untied: they range over all
links of level `2`, not only the double block of `c₁`. Not (ii). -/
theorem exists_norm_fderiv_contourFamily_pairChart_composite_joint (L : ℕ) [NeZero L]
    (hL : 2 ≤ L) :
    ∃ r > 0, ∀ M₀ : ℕ, 2 * (coarsePlaquetteRadius (Fin 4) L + 1) ≤ L * M₀ →
      ∀ (N : ℕ) [NeZero N], M₀ ≤ N → ∀ c₀ : LatticeLink (Fin 4 → ZMod (towerSize L N 0)) (Fin 4),
      let P : (m : ℕ) → LatticeLink (Fin 4 → ZMod (towerSize L N m)) (Fin 4) → Prop := fun m c ↦
        (towerIndex L N m 0 c.site = c₀.site ∨
          towerIndex L N m 0 c.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N m 0 (c.site + Pi.single c.dir 1) = c₀.site ∨
          towerIndex L N m 0 (c.site + Pi.single c.dir 1) = c₀.site + Pi.single c₀.dir 1)
      ∃ (Y : (m : ℕ) → LatticeLink (Fin 4 → ZMod (towerSize L N m)) (Fin 4) →
          Matrix (Fin 2) (Fin 2) ℂ) (c₁ : LatticeLink (Fin 4 → ZMod (towerSize L N 1)) (Fin 4))
        (x : Fin 4 → ZMod (towerSize L N 2)),
        P 1 c₁ ∧
        (⟨x, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N 2)) (Fin 4)) ∈
          LargeField.doubleBlockLinks L (towerSize L N 1) c₁ ∧
        (⟨x + Pi.single 0 1, 1⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N 2)) (Fin 4)) ∈
          LargeField.doubleBlockLinks L (towerSize L N 1) c₁ ∧
        (⟨x + Pi.single 1 1, 0⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N 2)) (Fin 4)) ∈
          LargeField.doubleBlockLinks L (towerSize L N 1) c₁ ∧
        (⟨x, 1⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N 2)) (Fin 4)) ∈
          LargeField.doubleBlockLinks L (towerSize L N 1) c₁ ∧
        plaquetteHolonomy (Pi.single · 1) (expField (Y 2)) ⟨x, 0, 1, by decide⟩ ≠ 1 ∧
        (∃ l l', Y 2 l * Y 2 l' ≠ Y 2 l' * Y 2 l) ∧ (∃ l, star (Y 2 l) ≠ Y 2 l) ∧
        (∀ m l, ‖Y m l‖ ≤ r / 4) ∧
        (∀ m, m < 2 → ∀ c, P m c →
          ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, P (m + 1) l) ∧
        ∀ w : LatticeLink (Fin 4 → ZMod (towerSize L N 2)) (Fin 4) → Matrix (Fin 2) (Fin 2) ℂ,
          ∃ v : (m : ℕ) → LatticeLink (Fin 4 → ZMod (towerSize L N m)) (Fin 4) →
              Matrix (Fin 2) (Fin 2) ℂ,
            v 2 = w ∧
            (∀ m, m < 2 → ∀ c, P m c →
              v m c = fderiv ℂ (fun z ↦ stepChartAt (stepNewAverageUnits contourFamily L)
                (towerSize L N m) (Y (m + 1)) z c) 0 (v (m + 1))) ∧
            ∀ m, m ≤ 2 → ∀ c, P m c → ∀ B : ℝ, (∀ l, P 2 l → ‖v 2 l‖ ≤ B) →
              ‖v m c‖ ≤ (∏ e ∈ Ico m 2, ((L : ℝ) + 2 * Fintype.card (Fin 4) *
                (8 / r ^ 2 * (r / 4) * (L : ℝ) ^ Fintype.card (Fin 4)))) * B := by
  classical
  obtain ⟨r, hr, H⟩ := exists_norm_fderiv_contourFamily_pairChart_composite_le (ι := Fin 4)
    (L := L) (Matrix (Fin 2) (Fin 2) ℂ) hL
  refine ⟨r, hr, fun M₀ hM₀ N _ hN c₀ ↦ ?_⟩
  intro P
  have hσ₃ : (Matrix.diagonal ![(1 : ℂ), -1] : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0
    simp at this
  have hn : 0 < ‖(Matrix.diagonal ![(1 : ℂ), -1] : Matrix (Fin 2) (Fin 2) ℂ)‖ +
      ‖(!![(0 : ℂ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖ :=
    add_pos_of_pos_of_nonneg (norm_pos_iff.2 hσ₃) (norm_nonneg _)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = r / (8 * (‖(Matrix.diagonal ![(1 : ℂ), -1] :
      Matrix (Fin 2) (Fin 2) ℂ)‖ + ‖(!![(0 : ℂ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖)) :=
    ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hP0 : P 0 c₀ := ⟨Or.inl (towerIndex_self _), Or.inr (towerIndex_self _)⟩
  have hPc : ∀ m, m < 2 → ∀ c, P m c →
      ∀ l ∈ LargeField.doubleBlockLinks L (towerSize L N m) c, P (m + 1) l :=
    fun m _ c hc l hl ↦ backwardCone_closed_doubleBlockLinks c₀ (Nat.zero_le m) hc hl
  let c₁ : LatticeLink (Fin 4 → ZMod (towerSize L N 1)) (Fin 4) :=
    ⟨torusBlockCenter L (towerSize L N 0) c₀.site + 0 • Pi.single c₀.dir 1, c₀.dir⟩
  have hc₁ : P 1 c₁ := hPc 0 (by norm_num) c₀ hP0 c₁
    (lineLink_mem_doubleBlockLinks c₀ (torusBlockIndex_torusBlockCenter c₀.site) (t := 0)
      (NeZero.pos L))
  let x : Fin 4 → ZMod (towerSize L N 2) := torusBlockCenter L (towerSize L N 1) c₁.site +
    fun κ ↦ (((-Pi.single 0 1 - Pi.single 1 1 : Fin 4 → ℤ) κ : ℤ) : ZMod (L * towerSize L N 1))
  have hx := plaquetteLinks_mem_doubleBlockLinks (ι := Fin 4) (L := L) (M := towerSize L N 1)
    hL c₁ (μ := 0) (ν := 1) (by decide) (x := x) rfl
  let Y2 : LatticeLink (Fin 4 → ZMod (towerSize L N 2)) (Fin 4) → Matrix (Fin 2) (Fin 2) ℂ :=
    fun l ↦ if l = ⟨x, 0⟩ then ((s : ℂ) * Complex.I) • Matrix.diagonal ![(1 : ℂ), -1]
      else if l = ⟨x - Pi.single 2 1, 2⟩ then ((s : ℂ) * Complex.I) • !![(0 : ℂ), 1; 1, 0]
      else 0
  let Y : (m : ℕ) → LatticeLink (Fin 4 → ZMod (towerSize L N m)) (Fin 4) →
      Matrix (Fin 2) (Fin 2) ℂ := fun m ↦ match m with
    | 2 => Y2
    | _ => 0
  have hY2 : Y 2 = Y2 := rfl
  have hne : (1 : ZMod (towerSize L N 2)) ≠ 0 := by
    rw [Ne, ZMod.one_eq_zero_iff]
    have h4 : 4 ≤ towerSize L N 2 := by
      change 4 ≤ L * (L * N)
      calc 4 = 2 * (2 * 1) := by norm_num
        _ ≤ L * (L * N) := Nat.mul_le_mul hL (Nat.mul_le_mul hL (NeZero.pos N))
    omega
  have hxs : x + Pi.single 1 1 ≠ x := fun h ↦ hne (by
    have := congrFun (add_eq_left.1 h) 1
    simpa using this)
  have hv0 : Y2 ⟨x, 0⟩ = ((s : ℂ) * Complex.I) • Matrix.diagonal ![(1 : ℂ), -1] := by
    simp [Y2]
  have hv2 : Y2 ⟨x - Pi.single 2 1, 2⟩ = ((s : ℂ) * Complex.I) • !![(0 : ℂ), 1; 1, 0] := by
    simp [Y2]
  have hnorm : ∀ m l, ‖Y m l‖ ≤ r / 4 := by
    have hb : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, ‖M‖ ≤ ‖(Matrix.diagonal ![(1 : ℂ), -1] :
        Matrix (Fin 2) (Fin 2) ℂ)‖ + ‖(!![(0 : ℂ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖ →
        ‖((s : ℂ) * Complex.I) • M‖ ≤ r / 4 := fun M hM ↦ by
      rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hs0]
      calc s * ‖M‖ ≤ s * (‖(Matrix.diagonal ![(1 : ℂ), -1] : Matrix (Fin 2) (Fin 2) ℂ)‖ +
            ‖(!![(0 : ℂ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖) :=
            mul_le_mul_of_nonneg_left hM hs0.le
        _ = r / 8 := by rw [hs]; field_simp
        _ ≤ r / 4 := by linarith
    have hr4 : (0 : ℝ) ≤ r / 4 := by positivity
    intro m l
    rcases m with _ | _ | _ | m
    · simp [Y, hr4]
    · simp [Y, hr4]
    · change ‖Y2 l‖ ≤ r / 4
      simp only [Y2]
      split_ifs
      · exact hb _ (le_add_of_nonneg_right (norm_nonneg _))
      · exact hb _ (le_add_of_nonneg_left (norm_nonneg _))
      · simp [hr4]
    · simp [Y, hr4]
  refine ⟨Y, c₁, x, hc₁, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, ?_, ?_, ?_, hnorm, hPc, ?_⟩
  · rw [hY2]
    exact plaquetteHolonomy_expField_ne_one_of_imaginary_diagonal (by decide) x hs0.ne' hv0
      (by simp [Y2]) (by simp [Y2, hxs]) (by simp [Y2])
  · refine ⟨⟨x, 0⟩, ⟨x - Pi.single 2 1, 2⟩, ?_⟩
    rw [hY2, hv0, hv2]
    exact imaginaryPauli_mul_ne hs0.ne'
  · refine ⟨⟨x, 0⟩, ?_⟩
    rw [hY2, hv0]
    exact star_imaginaryPauli_ne hs0.ne'
  · intro w
    let v1 : LatticeLink (Fin 4 → ZMod (towerSize L N 1)) (Fin 4) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun c ↦ fderiv ℂ (fun z ↦ stepChartAt (stepNewAverageUnits contourFamily L)
        (towerSize L N 1) (Y 2) z c) 0 w
    let v : (m : ℕ) → LatticeLink (Fin 4 → ZMod (towerSize L N m)) (Fin 4) →
        Matrix (Fin 2) (Fin 2) ℂ := fun m ↦ match m with
      | 0 => fun c ↦ fderiv ℂ (fun z ↦ stepChartAt (stepNewAverageUnits contourFamily L)
          (towerSize L N 0) (Y 1) z c) 0 v1
      | 1 => v1
      | 2 => w
      | _ => 0
    have hv : ∀ m, m < 2 → ∀ c, P m c →
        v m c = fderiv ℂ (fun z ↦ stepChartAt (stepNewAverageUnits contourFamily L)
          (towerSize L N m) (Y (m + 1)) z c) 0 (v (m + 1)) := by
      intro m hm c _
      interval_cases m <;> rfl
    refine ⟨v, rfl, hv, fun m hm c hc B hB ↦ ?_⟩
    exact (H M₀ hM₀ N hN 0 2 P (fun m _ hm c hc l hl ↦ hPc m hm c hc l hl) Y (fun _ ↦ r / 4)
      (fun _ ↦ by positivity) (fun _ ↦ le_rfl)
      (fun m _ _ _ _ l _ ↦ hnorm (m + 1) l) v (fun m _ hm c hc ↦ hv m hm c hc)).1 m
      (Nat.zero_le m) hm c hc B hB

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.plaquetteHolonomy_expField_ne_one_of_imaginary_diagonal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.plaquetteHolonomy_expField_ne_one_of_imaginary_diagonal

/-- info:
'LatticeGauge.backwardCone_closed_doubleBlockLinks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.backwardCone_closed_doubleBlockLinks

/-- info:
'LatticeGauge.plaquetteLinks_mem_doubleBlockLinks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.plaquetteLinks_mem_doubleBlockLinks

/-- info:
'LatticeGauge.imaginaryPauli_mul_ne' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.imaginaryPauli_mul_ne

/-- info:
'LatticeGauge.star_imaginaryPauli_ne' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.star_imaginaryPauli_ne

/-- info:
'LatticeGauge.exists_norm_fderiv_contourFamily_pairChart_composite_joint' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_fderiv_contourFamily_pairChart_composite_joint
