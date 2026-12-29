/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintScale
public import GibbsMeasure.Mathlib.Analysis.Analytic.LinearizingMap

/-!
# The linearising map of CMP 102b (157) at `U₀ = 1` as carrier data

`exists_linearizingChange_towerFlatVariationalH` (`RetainedConstraintScale`) proves CMP 102b
(157) at `U₀ = 1` (F.md:87–93; the construction of §C, C.md:21–75) on the layered space with the
source `H` (`towerFlatVariationalH`), but gives the map `D` of (49) only as an existential
witness. This file names it: `towerFlatLinearizingMap` is `linearizingMap` (the limit of the
successive approximations of C.md:69) of the nonlinear part `Φ - Φ′(0)` of the retained rows
`Φ = structureNewCoordC contourFamily 1 (retainedBonds …)` and of `H`.

## Main definitions

* `towerFlatLinearizingMap A L K N Ω o`: Bałaban's `D(A′)` of (49)–(50) at `U₀ = 1` on the layered
  space `ScaledSup (layerCurlScaling A L K N Ω)`.

## Main statements

* `towerFlatLinearizingMap_spec` (CMP 102b (157) at `U₀ = 1`, Proposition 3 there, C.md:205):
  there are `a₃ > 0`, `K₂ ≥ 0`, `R₀ ≥ K₂ a₃²` and `ϱ₀`, depending on `d`, `L` and `A` only, such
  that for every volume, depth, domain sequence separated by `ϱ ≥ ϱ₀` and axial order, the
  definition is holomorphic on the layered ball of radius `a₃`, linearises the constraints
  (`Φ(A′ - H D(A′)) = Φ′(0) A′`, (48)–(49)), obeys `‖D(A′)‖ ≤ K₂ ‖A′‖²` ((55)), is the ONLY `X`
  with `‖X‖ ≤ R₀` and `Φ(A′ - H X) = Φ′(0) A′`, preserves the Landau rows, and gives the printed
  coverage with the constants `9` and `36` of F.md:87. The uniqueness clause makes a statement
  quantified over every `D` with (49) and `‖D(A′)‖ ≤ K₂ ‖A′‖²` on the ball (the hypotheses of
  `exists_linearizingChange_towerFlatVariationalH`'s conclusion) a statement about this `D`.
* `towerFlatLinearizingMap_spec_hypotheses`: witness of the hypotheses — for every separation
  `ϱ`, depth `K` and block side `L ≥ 1`, the domain sequence with every domain the whole torus
  (only the coarsest level carries rows (every bond of the coarsest torus); the other levels are
  empty), a volume with `2 (R + 1) ≤ L N` and a complete axial order.

The construction is the printed one carried out at the carrier's averaging (`contourFamily`,
CMP 109 (0.4) — all shortest contours, centred blocks; the print's (154) uses one contour per
block point: DATA-ID, lane BAL-RG): `towerFlatLinearizingMap` is the `D` of that construction at
that average, not the literal `D` of CMP 102b.
NOT the source statement in the norm: against the printed (51), (55) (the `(-1)` norm alone) the
spec is NARROWER (its ball, the layered curl ball, lies in the `(-1)` ball, and the bound (55) has
the layered norm on the right); against the statement of Proposition 3 (`|A′|` and `|∇A′|`) its
ball is larger; the `9`/`36` coverage clause is in the two-quantity curl norm, while the print's
(152) has four quantities. And, for `Ω₀` a proper subset of the torus, NOT the source operators
`H` and `R` (those of the torus geometry; Divergences E2-ROUTE), as for
`exists_linearizingChange_towerFlatVariationalH`.
-/

@[expose] public section

open Complex Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L K) in
/-- **Bałaban's linearising map `D` at `U₀ = 1` on the layered space** (CMP 102b (47)–(50) at the
trivial background, C.md:23–41, :69, F.md:87): `linearizingMap` of the nonlinear part
`C = Φ - Φ′(0)` of the retained rows `Φ(Z) = structureNewCoordC contourFamily 1 (retainedBonds …)
(Z)` (Bałaban's `C_j`, C.md:3–5, with the averages of every level `j` on `Λ_j`) and of the source
`H = towerFlatVariationalH`: the limit of the successive approximations `X_{n+1} = C(A′ - H X_n)`,
`X₀ = 0`. On the ball of `towerFlatLinearizingMap_spec` it is the unique solution of (49). This is
the printed construction at the carrier's averaging (`contourFamily`, CMP 109 (0.4) — all
shortest contours, centred blocks; the print's (154) uses one contour per block point: DATA-ID,
lane BAL-RG): the `D` of that construction, not the literal `D` of CMP 102b. -/
noncomputable def towerFlatLinearizingMap [FiniteDimensional ℂ A] (N : ℕ) [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι) :
    ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A :=
  linearizingMap (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (retainedBonds L N K Ω) (ScaledSup.toFun Z) -
        fderiv ℂ (fun Z' : ScaledSup (layerCurlScaling A L K N Ω) ↦
          structureNewCoordC contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (retainedBonds L N K Ω) (ScaledSup.toFun Z')) 0 Z)
    (towerFlatVariationalH A L K N Ω o)

variable (A L) in
/-- **CMP 102b (157) at `U₀ = 1` with `D` a definition** (F.md:87–93: "we make the change of
variables `A = A′ − H D(A′)`. The configuration `A′` satisfies (152) with 36 instead of 9 on the
right-hand side"; Proposition 3, C.md:205, (48), (49), (55)): there are `a₃ > 0`, `K₂ ≥ 0`,
`R₀ ≥ K₂ a₃²` and `ϱ₀`, depending on `d`, `L` and `A` only, such that for every volume with
`2 (R + 1) ≤ L N`, depth, domain sequence separated by `ϱ ≥ ϱ₀` and axial order `o`, with
`Φ = structureNewCoordC contourFamily 1 (retainedBonds …)`, `H = towerFlatVariationalH` and
`D = towerFlatLinearizingMap`:
* `D` is holomorphic on the layered ball of radius `a₃`;
* for `‖A′‖ < a₃`: `Φ(A′ − H D(A′)) = Φ′(0) A′`, `‖D(A′)‖ ≤ K₂ ‖A′‖²`, and every `X` with
  `‖X‖ ≤ R₀` and `Φ(A′ − H X) = Φ′(0) A′` is `D(A′)` ("exactly one fixed point", C.md:69);
* `R ∂* (A′ − H D(A′)) = R ∂* A′` (the Landau rows `towerFlatLandau`);
* for every `c` with `36 c ≤ a₃`, every `A` with `‖A‖ < 9 c` is `A′ − H D(A′)` for exactly one
  `A′` with `‖A′‖ ≤ 36 c`, and `‖A′‖ < 36 c`.
NOT the source statement in the norm: against the printed (51), (55) (the `(-1)` norm alone) it
is NARROWER (the layered curl ball lies in the `(-1)` ball; the layered norm on the right of
(55)); against the statement of Proposition 3 (`|A′|`, `|∇A′|`) its ball is larger; the `9`/`36`
coverage clause is in the two-quantity curl norm (the print's (152) has four quantities). For `Ω₀`
a proper subset of the torus NOT the source `H` and `R` (Divergences E2-ROUTE); `U₀ = 1`
(F.md:101); the averaging is `contourFamily` (CMP 109 (0.4); DATA-ID). -/
theorem towerFlatLinearizingMap_spec [Nonempty ι] [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a₃ > 0, ∃ K₂ ≥ 0, ∃ R₀ ≥ 0, ∃ ϱ₀ : ℝ, K₂ * a₃ ^ 2 ≤ R₀ ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        AnalyticOnNhd ℂ (towerFlatLinearizingMap A L K N Ω o) (ball 0 a₃) ∧
        (∀ A' ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) a₃,
          structureNewCoordC contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (retainedBonds L N K Ω)
              (ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
                (towerFlatLinearizingMap A L K N Ω o A'))) =
            fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 A' ∧
          ‖towerFlatLinearizingMap A L K N Ω o A'‖ ≤ K₂ * ‖A'‖ ^ 2 ∧
          ∀ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A, ‖X‖ ≤ R₀ →
            structureNewCoordC contourFamily
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                (retainedBonds L N K Ω)
                (ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o X)) =
              fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
                structureNewCoordC contourFamily
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
                  (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 A' →
              X = towerFlatLinearizingMap A L K N Ω o A') ∧
        (∀ A', towerFlatLandau A L K N Ω o (A' - towerFlatVariationalH A L K N Ω o
            (towerFlatLinearizingMap A L K N Ω o A')) = towerFlatLandau A L K N Ω o A') ∧
        ∀ c : ℝ, 36 * c ≤ a₃ → ∀ A₀ : ScaledSup (layerCurlScaling A L K N Ω), ‖A₀‖ < 9 * c →
          ∃ A', ‖A'‖ < 36 * c ∧ A' - towerFlatVariationalH A L K N Ω o
              (towerFlatLinearizingMap A L K N Ω o A') = A₀ ∧
            ∀ A'' : ScaledSup (layerCurlScaling A L K N Ω), ‖A''‖ ≤ 36 * c →
              A'' - towerFlatVariationalH A L K N Ω o
                (towerFlatLinearizingMap A L K N Ω o A'') = A₀ → A'' = A' := by
  obtain ⟨r, hr, M, hM, Hdom⟩ := exists_structureNewCoordC_domain (ι := ι) A L hL
  obtain ⟨η', ϱ₁, hη', Hri⟩ := exists_rightInverse_towerFlatVariationalH (ι := ι) A L hL
  have hk : 0 ≤ 24 * M / r ^ 2 := by have := hM; positivity
  have hK₂ : 0 ≤ 2 * (24 * M / r ^ 2) := mul_nonneg zero_le_two hk
  have hq : 0 ≤ 4 * (24 * M / r ^ 2) * η' := mul_nonneg (mul_nonneg (by norm_num) hk) hη'
  have hp : 0 ≤ 4 * η' * (2 * (24 * M / r ^ 2)) := mul_nonneg (mul_nonneg (by norm_num) hη') hK₂
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min s (1 / (4 * η' * (2 * (24 * M / r ^ 2)) + 1)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact lt_min (by positivity) (one_div_pos.2 (by linarith))
  have hβ0 : 0 < β := by rw [hβ]; exact lt_min hs0 (one_div_pos.2 (by linarith))
  have hβs : β ≤ s := by rw [hβ]; exact min_le_left _ _
  have hβη : 4 * η' * (2 * (24 * M / r ^ 2)) * β ≤ 1 := by
    have h1 : β ≤ 1 / (4 * η' * (2 * (24 * M / r ^ 2)) + 1) := by rw [hβ]; exact min_le_right _ _
    have h2 : 4 * η' * (2 * (24 * M / r ^ 2)) * β ≤
        4 * η' * (2 * (24 * M / r ^ 2)) * (1 / (4 * η' * (2 * (24 * M / r ^ 2)) + 1)) :=
      mul_le_mul_of_nonneg_left h1 hp
    refine h2.trans ?_
    rw [mul_one_div, div_le_one (by linarith)]
    linarith
  refine ⟨β / 2, by positivity, 2 * (24 * M / r ^ 2), hK₂, 4 * (24 * M / r ^ 2) * s ^ 2,
    mul_nonneg (mul_nonneg (by norm_num) hk) (sq_nonneg s),
    max ϱ₁ (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L), ?_,
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' ↦ ?_⟩
  · have h1 : (β / 2) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_left h1 hk, mul_nonneg hk (sq_nonneg s)]
  obtain ⟨hri, hRH, hHn⟩ := Hri ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ o ho ho'
  obtain ⟨han, h0, hbd⟩ := Hdom contourFamily isContourChoice_contourFamily N K Mc ϱ Ω hΩ hN
    ((le_max_right _ _).trans hϱ)
  obtain ⟨hDan, hD⟩ := linearizingMap_spec_of_fderiv (towerFlatVariationalH A L K N Ω o) hr han
    hbd (by simpa only [ScaledSup.toFun_zero] using h0) hri hHn
  rw [← hs] at hDan hD
  have hDan' : AnalyticOnNhd ℂ (towerFlatLinearizingMap A L K N Ω o) (ball 0 s) := hDan
  have hsub : ∀ A' ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) (β / 2), A' ∈ ball 0 s :=
    fun A' hA' ↦ ball_subset_ball (by linarith) hA'
  refine ⟨hDan'.mono (ball_subset_ball (by linarith)), fun A' hA' ↦
    ⟨(hD A' (hsub A' hA')).1, (hD A' (hsub A' hA')).2.1, fun X hX hXeq ↦
      (hD A' (hsub A' hA')).2.2 X (mem_closedBall_zero_iff.2 hX) hXeq⟩,
    fun A' ↦ by rw [map_sub, hRH, sub_zero], fun c hc A₀ hA₀ ↦ ?_⟩
  have hc0 : 0 < c := by have := norm_nonneg A₀; linarith
  have hDn (z : ScaledSup (layerCurlScaling A L K N Ω)) (hz : z ∈ ball 0 β) :
      ‖towerFlatLinearizingMap A L K N Ω o z‖ ≤ 2 * (24 * M / r ^ 2) * ‖z‖ ^ 2 :=
    (hD z (ball_subset_ball hβs hz)).2.1
  have hDβ : AnalyticOnNhd ℂ (towerFlatLinearizingMap A L K N Ω o) (ball 0 β) :=
    hDan'.mono (ball_subset_ball hβs)
  have hDb (z : ScaledSup (layerCurlScaling A L K N Ω)) (hz : z ∈ ball 0 β) :
      ‖towerFlatLinearizingMap A L K N Ω o z‖ ≤ 2 * (24 * M / r ^ 2) * β ^ 2 := by
    refine (hDn z hz).trans (mul_le_mul_of_nonneg_left ?_ hK₂)
    exact pow_le_pow_left₀ (norm_nonneg z) (mem_ball_zero_iff.1 hz).le 2
  have hcl (x : ScaledSup (layerCurlScaling A L K N Ω))
      (hx : x ∈ closedBall (0 : ScaledSup (layerCurlScaling A L K N Ω)) (36 * c)) :
      ‖x‖ ≤ β / 2 := (mem_closedBall_zero_iff.1 hx).trans (by linarith)
  have hcb (x : ScaledSup (layerCurlScaling A L K N Ω))
      (hx : x ∈ closedBall (0 : ScaledSup (layerCurlScaling A L K N Ω)) (36 * c)) :
      x ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) β :=
    mem_ball_zero_iff.2 ((hcl x hx).trans_lt (by linarith))
  -- `H D` maps the closed ball of radius `36 c` into the one of radius `9 c`
  have hP : ∀ x ∈ closedBall (0 : ScaledSup (layerCurlScaling A L K N Ω)) (36 * c),
      ‖towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o x)‖ ≤
        36 * c / 4 := fun x hx ↦ by
    have hxn := mem_closedBall_zero_iff.1 hx
    have h1 := (towerFlatVariationalH A L K N Ω o).le_of_opNorm_le hHn
      (towerFlatLinearizingMap A L K N Ω o x)
    have h2 : η' * ‖towerFlatLinearizingMap A L K N Ω o x‖ ≤
        η' * (2 * (24 * M / r ^ 2) * ((36 * c) * (36 * c))) := by
      refine mul_le_mul_of_nonneg_left ((hDn x (hcb x hx)).trans ?_) hη'
      refine mul_le_mul_of_nonneg_left ?_ hK₂
      rw [sq]
      exact mul_le_mul hxn hxn (norm_nonneg _) (by linarith)
    have h3 : η' * (2 * (24 * M / r ^ 2) * ((36 * c) * (36 * c))) ≤
        (36 * c) * (η' * (2 * (24 * M / r ^ 2)) * (β / 2)) := by
      have e : η' * (2 * (24 * M / r ^ 2) * ((36 * c) * (36 * c))) =
          (36 * c) * (η' * (2 * (24 * M / r ^ 2)) * (36 * c)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg hη' hK₂)) (by linarith)
    have h4 : (36 * c) * (η' * (2 * (24 * M / r ^ 2)) * (β / 2)) ≤ 36 * c / 4 := by
      have : η' * (2 * (24 * M / r ^ 2)) * (β / 2) ≤ 1 / 4 := by nlinarith
      nlinarith
    linarith
  -- `H D` is `1/2`-Lipschitz there (Cauchy on the ball of radius `β`)
  have hlip : ∀ x ∈ closedBall (0 : ScaledSup (layerCurlScaling A L K N Ω)) (36 * c),
      ∀ y ∈ closedBall (0 : ScaledSup (layerCurlScaling A L K N Ω)) (36 * c),
      ‖towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o x) -
          towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o y)‖ ≤
        1 / 2 * ‖x - y‖ := fun x hx y hy ↦ by
    have h1 := norm_sub_le_of_ball_zero hβ0 hDβ hDb (hcl x hx) (hcl y hy)
    rw [← map_sub]
    refine ((towerFlatVariationalH A L K N Ω o).le_of_opNorm_le hHn _).trans ?_
    have e : 2 * (2 * (24 * M / r ^ 2) * β ^ 2) / β = 2 * (2 * (24 * M / r ^ 2)) * β := by
      field_simp
    rw [e] at h1
    calc η' * ‖towerFlatLinearizingMap A L K N Ω o x - towerFlatLinearizingMap A L K N Ω o y‖
        ≤ η' * (2 * (2 * (24 * M / r ^ 2)) * β * ‖x - y‖) := mul_le_mul_of_nonneg_left h1 hη'
      _ = (4 * η' * (2 * (24 * M / r ^ 2)) * β) / 2 * ‖x - y‖ := by ring
      _ ≤ 1 / 2 * ‖x - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  obtain ⟨A', hA'n, hA'eq, hA'u⟩ := exists_unique_sub_eq_of_lipschitz
    (fun B ↦ towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o B))
    (by linarith) hP hlip A₀ (by linarith)
  exact ⟨A', by linarith, hA'eq, fun A'' hA'' h ↦ hA'u A'' (mem_closedBall_zero_iff.2 hA'') h⟩

/-- **Witness of the hypotheses of `towerFlatLinearizingMap_spec`** at nonzero data: for every block
side `L ≥ 1`, separation `ϱ`, depth `K` and `Mc`, the domain sequence with every domain the whole
torus is a domain sequence (only the coarsest level carries rows (every bond of the coarsest
torus); the other levels are empty: the layer is `K` at every site), the volume `N = 2 (R + 1)`
has `2 (R + 1) ≤ L N`, and the list of all directions is a complete axial order without
repetitions. A witness with two populated levels:
`towerFlatLinearizingMap_spec_hypotheses_two_levels` (RV80 F1). -/
theorem towerFlatLinearizingMap_spec_hypotheses (hL : 1 ≤ L) (ϱ : ℝ) (K Mc : ℕ) :
    ∃ N : ℕ, ∃ _ : NeZero N,
      IsDomainSequence L N K Mc ϱ (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) ∧
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
      ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o := by
  refine ⟨2 * (coarsePlaquetteRadius ι L + 1), ⟨by omega⟩, ⟨fun _ _ ↦ subset_rfl,
    fun _ _ _ _ _ _ ↦ Finset.mem_univ _, fun _ _ x hx ↦ (hx (Finset.mem_univ x)).elim⟩, ?_,
    (Finset.univ : Finset ι).toList, Finset.nodup_toList _,
    fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)⟩
  exact Nat.le_mul_of_pos_left _ (by omega)

end LatticeGauge
