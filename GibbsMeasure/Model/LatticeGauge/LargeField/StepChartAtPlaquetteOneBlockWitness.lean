/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteOneBlock
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceNewAverage
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexLocality
public import GibbsMeasure.Model.LatticeGauge.NoncommutingBackgroundWitness
public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistPremiseWitness

/-!
# The one-block statement applied at `M₂(ℂ)` at a background with a non-central plaquette

The hypotheses hold together; one entry at a flat block is not zero.

RV153-a. The one-block statement APPLIED at its own constants (named by choice) at `M₂(ℂ)`, every
hypothesis a conjunct, at a background that is `1` except on one link, whose plaquette is not
central. Shown: the hypotheses hold together, at the constants of the `M₂(ℂ)` instance, at a
background with (52) on every plaquette and a non-central plaquette; and one entry of (156) is
not zero. What that entry reads: the two blocks of its coarse link, where the background is `1`;
every object of the datum (the curved link, the field, the direction) is a diagonal matrix; the
field is carried by the link of the direction. The entry is the flat line-sum value `1/4` at the
field `0` (compiled); at `Z` it is shown positive and no more, and the left side of (157) is not
shown non-zero. The curvature and the non-commutativity are INVISIBLE to the displayed
conclusions: they read diagonal matrices on a flat block. An application showing that the
hypotheses hold at a background with a non-central plaquette; not a witness of (131), (156) or
(157) at a curved background or at a non-commutative datum.

Said first, what this does NOT show (the kernel test): the entry that is shown positive, at the
coarse link `c = ⟨(5, 5), 0⟩`, reads only the background and the field on the links of the two
blocks of `c` (`towerNewCoordC_apply_congr_of_towerIndex`), where the background is `1`; the
curvature of the background sits at the link `⟨0, 0⟩`, outside them, so it is INVISIBLE to that
entry, whose value at the field `0` is the flat value `σ_z / 4`, and no conjugation acts on `σ_z`
there. The left sides of (157) and of (131) are not shown non-zero. One datum: `d = 2` (`Fin 2`),
`L = 2`, `N = M₀ = 15`, depth `K = 1`, level `0`, the complex `2 × 2` matrices with the `L²`
operator norm.

What it shows, for `exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette` at
its constants `r, B, C₁′, a₀, ρ₁` (named by their defining equations, the choices of its own
statement), at the colour algebra `M₂(ℂ)` (non-commutative; every object of the datum is diagonal):
the datum exists (the diagonal generator is self-adjoint, `σ_z` is self-adjoint and unitary); the
background has curvature that is not central (its plaquette at `0` is `V = exp (i θ σ_z)`, `V σ_x ≠
σ_x V`, `V ≠ 1`); every hypothesis of the theorem at the datum, as a conjunct; the conclusions of
differentiability and of (156), (157) at `m = 0`, the fine link `b = ⟨(10, 10), 0⟩`, `w = σ_z` and
`c`; the field `Z` is not `0`; the left side of (156) at the field `0` is `1/4`, and at `Z` it is
POSITIVE (by the theorem's own (157) clause and the size of `e`).

* `fderiv_towerNewCoordC_apply_congr_of_towerIndex`: two backgrounds that agree on the links of the
  two blocks of a coarse link `c` give the same entries at `c` of the derivative of the chart, at a
  field where both charts are differentiable.
* `nsmul_fderiv_towerNewCoordC_one_single_corner`: the flat entry used below, `w / 4`.
* `norm_expUnitary_diagonal_sub_one_le_and_mul_ne`: the curved link `exp (i θ σ_z)`.
* `exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette_witness`
-/

@[expose] public section

open Complex Finset Matrix
open scoped Real Matrix.Norms.L2Operator

namespace LatticeGauge

section Transfer

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]
  {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N K : ℕ} [NeZero L] [NeZero N]

/-- **Two backgrounds that agree on the read region of a coarse link give the same entries of the
derivative of the chart there** (the read region of CMP 99a (1.23), the remark after (1.26); CMP 98
Proposition 4, PDF p. 38: "an analytic function of the variables A_b, b ⊂ Bᵏ(c₋) ∪ Bᵏ(c₊)"): for a
contour choice, a level `i ≤ K`, a coarse link `c` of level `i`, backgrounds `U`, `U′` equal on the
fine links whose two ends lie in the blocks of `c₋`, `c₊`, and a field `Z` at which both charts are
differentiable, the entries at `c` of the two derivatives at `Z` agree in every direction
(`towerNewCoordC_apply_congr_of_towerIndex`, the derivative of the entry at `c`). -/
theorem fderiv_towerNewCoordC_apply_congr_of_towerIndex (hF : IsContourChoice F)
    {U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (h : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.target (Pi.single · 1)) →
      (towerIndex L N K i (l.target (Pi.single · 1)) = c.site ∨
        towerIndex L N K i (l.target (Pi.single · 1)) = c.target (Pi.single · 1)) →
      U l = U' l)
    {Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A}
    (hd : DifferentiableAt ℂ (towerNewCoordC F U i) Z)
    (hd' : DifferentiableAt ℂ (towerNewCoordC F U' i) Z)
    (δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    fderiv ℂ (towerNewCoordC F U i) Z δ c = fderiv ℂ (towerNewCoordC F U' i) Z δ c := by
  have hf := hasFDerivAt_pi'.1 hd.hasFDerivAt c
  have hg := hasFDerivAt_pi'.1 hd'.hasFDerivAt c
  have hfun : (fun x ↦ towerNewCoordC F U i x c) = fun x ↦ towerNewCoordC F U' i x c :=
    funext fun x ↦ towerNewCoordC_apply_congr_of_towerIndex F hF hi c fun l h1 h2 ↦
      ⟨h l h1 h2, rfl⟩
  rw [hfun] at hf
  exact congrArg (fun T ↦ T δ) (hf.unique hg)

end Transfer

/-- Said first: a fact of the flat chart at one datum (`d = 2`, `L = 2`, `N = 15`, depth `1`,
level `0`), for the witness below; CMP 98 (124)–(125) at `U₀ = 1` (PDF p. 36), the line sums.

**The flat entry at the corner link**: at the trivial background, the entry at the coarse link
`⟨(5, 5), 0⟩` of the derivative at `0` of the chart of level `0`, in the direction of a
self-adjoint `w` carried by the fine link `⟨(10, 10), 0⟩` (the corner link of the block of `c₋` in
the direction of `c`), is `w / 4`: `4` times it is `w` (`nsmul_towerBlockSumAverage_one_eq_sum`;
of the pairs `(x, t)` of the line sums of `c`, only `x = (10, 10)`, `t = 0` meets the link). -/
theorem nsmul_fderiv_towerNewCoordC_one_single_corner {A : Type*} [CStarAlgebra A]
    (w : selfAdjoint A) :
    (4 : ℕ) • fderiv ℂ (towerNewCoordC contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) → unitary A) 0) 0
        (Pi.single ⟨![10, 10], 0⟩ (w : A)) ⟨![5, 5], 0⟩ = (w : A) := by
  obtain ⟨r', hr', H'⟩ := exists_fderiv_towerNewCoordC (ι := Fin 2) (A := A) (L := 2)
  have hU1 := towerLoopsNear_one (ι := Fin 2) (A := A) (L := 2) (N := 15) (K := 1) hr'
  obtain ⟨Y, hY⟩ : ∃ Y : FineField (Fin 2) A 2 15 1, Y = Pi.single ⟨![10, 10], 0⟩ w := ⟨_, rfl⟩
  have hYc : (fun l ↦ (Y l : A)) = Pi.single ⟨![10, 10], 0⟩ (w : A) := by
    funext l
    rw [hY]
    by_cases hl : l = ⟨![10, 10], 0⟩
    · rw [hl, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl]
      rfl
  have hflat := H' 15 1 1 hU1 contourFamily (i := 0) (by norm_num) Y
  rw [hYc] at hflat
  rw [hflat]
  have hn := nsmul_towerBlockSumAverage_one_eq_sum (ι := Fin 2) (A := A) (L := 2) (N := 15)
    (K := 1) (i := 0) (by norm_num) Y ⟨![5, 5], 0⟩
  have h4 : 2 ^ (Fintype.card (Fin 2) * (1 - 0)) = 4 := by norm_num [Fintype.card_fin]
  rw [h4] at hn
  change (4 : ℕ) • (towerBlockSumAverage contourFamily
    (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) → unitary A) 0 Y
      ⟨![5, 5], 0⟩ : A) = (w : A)
  rw [hn]
  dsimp only
  refine (Finset.sum_eq_single_of_mem (![10, 10] : Fin 2 → ZMod (towerSize 2 15 1)) ?_
    ?_).trans ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide +kernel⟩
  · intro x hx hx10
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have ht2 : t < 2 := by simpa using ht
    have hne : (⟨x + t • Pi.single 0 1, 0⟩ :
        LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2)) ≠ ⟨![10, 10], 0⟩ := by
      intro h
      have hs := congrArg LatticeLink.site h
      dsimp only at hs
      interval_cases t
      · rw [zero_nsmul, add_zero] at hs
        exact hx10 hs
      · have hx' : x = ![10, 10] - (1 : ℕ) • Pi.single 0 1 := eq_sub_of_add_eq hs
        rw [Finset.mem_filter, hx'] at hx
        exact absurd hx.2 (by decide +kernel)
    rw [hY, Pi.single_eq_of_ne hne]
    rfl
  · refine (Finset.sum_eq_single_of_mem 0 (by simp) ?_).trans ?_
    · intro t ht ht0
      have ht2 : t < 2 := by simpa using ht
      have ht1 : t = 1 := by omega
      subst ht1
      have hne : (⟨![10, 10] + (1 : ℕ) • Pi.single 0 1, 0⟩ :
          LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2)) ≠ ⟨![10, 10], 0⟩ := by
        decide +kernel
      rw [hY, Pi.single_eq_of_ne hne]
      rfl
    · rw [hY, zero_nsmul, add_zero, Pi.single_eq_same]

/-- Said first: a fact of `U(2)` for the witness below, not a statement of the print.

**The curved link**: for `0 < θ ≤ 1` and the self-adjoint `X = diag (θ, -θ)`, the unitary
`exp (i X)` is within `2 θ` of `1` and does not commute with `σ_x = !![0, 1; 1, 0]` (the entries
`(0, 1)` of the two products are `e^{iθ}` and `e^{-iθ}`, whose imaginary parts are `± sin θ`). -/
theorem norm_expUnitary_diagonal_sub_one_le_and_mul_ne {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
    (hX : (X : Matrix (Fin 2) (Fin 2) ℂ) = diagonal fun k ↦ ((![θ, -θ] k : ℝ) : ℂ)) :
    ‖((selfAdjoint.expUnitary X : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 * θ ∧
    ((selfAdjoint.expUnitary X : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] ≠
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) *
        ((selfAdjoint.expUnitary X : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) := by
  have hXn : ‖X‖ ≤ 2 * θ := by
    have h1 := sq_l2_opNorm_le_re_trace_star_mul_self (X : Matrix (Fin 2) (Fin 2) ℂ)
    rw [re_trace_star_mul_self_eq_sum] at h1
    have h2 : ∑ j, ∑ i, ‖(X : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ^ 2 = 2 * θ ^ 2 := by
      rw [hX]
      simp [Fin.sum_univ_two, diagonal_apply]
      ring
    rw [h2] at h1
    have h3 : ‖X‖ = ‖(X : Matrix (Fin 2) (Fin 2) ℂ)‖ := rfl
    rw [h3]
    nlinarith [norm_nonneg (X : Matrix (Fin 2) (Fin 2) ℂ), sq_nonneg θ]
  have hVcoe : ((selfAdjoint.expUnitary X : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) = diagonal fun k ↦ Complex.exp (I * ((![θ, -θ] k : ℝ) : ℂ)) := by
    rw [selfAdjoint.expUnitary_coe, hX]
    exact exp_I_smul_diagonal_ofReal _
  refine ⟨(Unitary.norm_expUnitary_sub_one_le X).trans hXn, fun h ↦ ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  rw [hVcoe, diagonal_mul, mul_diagonal] at h01
  have hx01 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 1 := by simp
  rw [hx01, mul_one, one_mul] at h01
  have e0 : (Complex.exp (I * ((θ : ℝ) : ℂ))).im = Real.sin θ := by
    rw [mul_comm]
    exact Complex.exp_ofReal_mul_I_im θ
  have e1 : (Complex.exp (I * ((-θ : ℝ) : ℂ))).im = Real.sin (-θ) := by
    rw [mul_comm]
    exact Complex.exp_ofReal_mul_I_im (-θ)
  have hs : Real.sin θ = Real.sin (-θ) := by
    rw [← e0, ← e1]
    exact congrArg Complex.im h01
  rw [Real.sin_neg] at hs
  have hsin : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [Real.pi_gt_three])
  linarith

/-- Said first: the arithmetic of the datum of the witness below; no printed counterpart.

**The numbers of the witness**: for `0 < r`, `0 ≤ B`, `0 ≤ C₁′`, `0 < a₀`, `0 < ρ₁` and
`a = min a₀ 1`, `θ = a / 32`, `Γ = exp (4 d C₁′ a / (L (L² - 1)))`, `C₃ = 16 d (8 B / r²) L^d / L²`
(`d = L = 2`) and `e` the minimum of `ρ₁ / 2`, `4 / (16 (8 B / r²) Γ + 1)`, `(r / 4) / (2 Γ + 1)`
and `1 / (8 C₃ Γ² + 8)`: the signs, `e ≤ ρ₁`, the three smallness conditions of the one-block
statement at `K = 1`, `j = 0`, and `C₃ Γ² e ≤ 1 / 8`. -/
theorem fine_plaquette_witness_numbers {r B C₁' a₀ ρ₁ a θ Γ C₃ e : ℝ} (hr0 : 0 < r) (hB0 : 0 ≤ B)
    (hC0 : 0 ≤ C₁') (ha₀0 : 0 < a₀) (hρ0 : 0 < ρ₁) (ha : a = min a₀ 1) (hθ : θ = a / 32)
    (hΓ : Γ = Real.exp (4 * Fintype.card (Fin 2) * C₁' * a /
      (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2 - 1))))
    (hC₃ : C₃ = 16 * Fintype.card (Fin 2) * (8 * B / r ^ 2) *
      ((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2) / ((2 : ℕ) : ℝ) ^ 2)
    (he : e = min (ρ₁ / 2) (min (4 / (16 * (8 * B / r ^ 2) * Γ + 1))
      (min (r / 4 / (2 * Γ + 1)) (1 / (8 * C₃ * Γ ^ 2 + 8))))) :
    0 < a ∧ a ≤ a₀ ∧ 0 < θ ∧ θ ≤ 1 ∧ 0 < Γ ∧ 0 ≤ C₃ ∧ 0 < e ∧ e ≤ ρ₁ ∧
    8 * (8 * B / r ^ 2) * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) * e ≤ ((2 : ℕ) : ℝ) ^ 2 ∧
    2 * (((2 : ℕ) : ℝ) ^ (1 - (0 + 1)) * Γ) * e ≤ r / 4 ∧
    C₃ * (((2 : ℕ) : ℝ) ^ (1 - (0 + 1)) * Γ * e) ≤ 1 ∧ C₃ * Γ ^ 2 * e ≤ 1 / 8 := by
  subst ha hθ hΓ hC₃ he
  have ha0 : 0 < min a₀ 1 := lt_min ha₀0 one_pos
  have ha1 : min a₀ 1 ≤ 1 := min_le_right _ _
  set a := min a₀ 1 with ha
  have hΓ1 : 1 ≤ Real.exp (4 * Fintype.card (Fin 2) * C₁' * a /
      (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2 - 1))) :=
    Real.one_le_exp (div_nonneg (by positivity) (by norm_num))
  set Γ := Real.exp (4 * Fintype.card (Fin 2) * C₁' * a /
    (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2 - 1))) with hΓ
  have hΓ0 : 0 < Γ := by linarith
  have hC₃0 : (0 : ℝ) ≤ 16 * Fintype.card (Fin 2) * (8 * B / r ^ 2) *
      ((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2) / ((2 : ℕ) : ℝ) ^ 2 := by positivity
  set C₃ := 16 * Fintype.card (Fin 2) * (8 * B / r ^ 2) *
    ((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2) / ((2 : ℕ) : ℝ) ^ 2 with hC₃
  have hD1 : (0 : ℝ) < 16 * (8 * B / r ^ 2) * Γ + 1 := by positivity
  have hD2 : (0 : ℝ) < 2 * Γ + 1 := by positivity
  have hD3 : (0 : ℝ) < 8 * C₃ * Γ ^ 2 + 8 := by positivity
  have he0 : 0 < min (ρ₁ / 2) (min (4 / (16 * (8 * B / r ^ 2) * Γ + 1))
      (min (r / 4 / (2 * Γ + 1)) (1 / (8 * C₃ * Γ ^ 2 + 8)))) :=
    lt_min (half_pos hρ0) (lt_min (div_pos (by norm_num) hD1)
      (lt_min (div_pos (div_pos hr0 (by norm_num)) hD2) (div_pos one_pos hD3)))
  set e := min (ρ₁ / 2) (min (4 / (16 * (8 * B / r ^ 2) * Γ + 1))
    (min (r / 4 / (2 * Γ + 1)) (1 / (8 * C₃ * Γ ^ 2 + 8)))) with he
  have he1 : e ≤ ρ₁ / 2 := min_le_left _ _
  have he2 : e ≤ 4 / (16 * (8 * B / r ^ 2) * Γ + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have he3 : e ≤ r / 4 / (2 * Γ + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have he4 : e ≤ 1 / (8 * C₃ * Γ ^ 2 + 8) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have p1 : ((2 : ℕ) : ℝ) ^ (1 - 0) = 2 := by norm_num
  have p0 : ((2 : ℕ) : ℝ) ^ (1 - (0 + 1)) = 1 := by norm_num
  have p4 : ((2 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
  have hsmall : C₃ * Γ ^ 2 * e ≤ 1 / 8 := by
    have hx := (le_div_iff₀ hD3).1 he4
    nlinarith [hx, he0]
  refine ⟨ha0, min_le_left _ _, div_pos ha0 (by norm_num), by linarith, hΓ0, hC₃0, he0,
    by linarith, ?_, ?_, ?_, hsmall⟩
  · have hx := (le_div_iff₀ hD1).1 he2
    rw [p1, p4]
    nlinarith [hx, he0]
  · have hx := (le_div_iff₀ hD2).1 he3
    rw [p0]
    nlinarith [hx, he0]
  · rw [p0]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC₃0 hΓ0.le) he0.le) (sub_nonneg.2 hΓ1)]

/-- Said first: facts of `M₂(ℂ)` for the witness below; no printed counterpart.

**`σ_z` and the real diagonal matrices**: `σ_z = !![1, 0; 0, -1]` is self-adjoint and unitary, so
its `L²` operator norm is `1`; a diagonal matrix with real entries is self-adjoint. -/
theorem pauliZ_mem_selfAdjoint_and_mem_unitary_and_diagonal (v : Fin 2 → ℝ) :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧
    ‖(!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 ∧
    (diagonal fun k ↦ ((v k : ℝ) : ℂ)) ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
  have hσsa : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hσu : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    refine (Matrix.mem_unitaryGroup_iff).2 ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  refine ⟨hσsa, hσu, CStarRing.norm_of_mem_unitary hσu, ?_⟩
  rw [selfAdjoint.mem_iff, star_eq_conjTranspose, diagonal_conjTranspose]
  congr 1
  funext k
  simp

/--
RV153-a. The one-block statement APPLIED at its own constants (named by choice) at `M₂(ℂ)`, every
hypothesis a conjunct, at a background that is `1` except on one link, whose plaquette is not
central. Shown: the hypotheses hold together, at the constants of the `M₂(ℂ)` instance, at a
background with (52) on every plaquette and a non-central plaquette; and one entry of (156) is
not zero. What that entry reads: the two blocks of its coarse link, where the background is `1`;
every object of the datum (the curved link, the field, the direction) is a diagonal matrix; the
field is carried by the link of the direction. The entry is the flat line-sum value `1/4` at the
field `0` (compiled); at `Z` it is shown positive and no more, and the left side of (157) is not
shown non-zero. The curvature and the non-commutativity are INVISIBLE to the displayed
conclusions: they read diagonal matrices on a flat block. An application showing that the
hypotheses hold at a background with a non-central plaquette; not a witness of (131), (156) or
(157) at a curved background or at a non-commutative datum.


Said first, what it does NOT show (the kernel test): the positive entry, at the coarse link
`c = ⟨(5, 5), 0⟩`, reads only the links of the two blocks of `c`, where the background is `1`; the
curvature (at the link `⟨0, 0⟩`) is INVISIBLE to it, its value at the field `0` is the flat value
`σ_z / 4`, and no conjugation acts on `σ_z` there; the left sides of (157) and (131) are not shown
non-zero; one datum (`d = 2`, `L = 2`, `N = M₀ = 15`, `K = 1`, level `0`, `M₂(ℂ)` with the `L²`
operator norm).

**The one-block statement applied at `M₂(ℂ)` at a background with a non-central plaquette, in the
form that names the constants and shows every hypothesis: the hypotheses hold together and one
entry at a flat block is not zero**: with
`r, B, C₁′, a₀, ρ₁` the constants of
`exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette` (by choice), at
`ι = Fin 2`, `L = 2`, `A = M₂(ℂ)`, `N = M₀ = 15`, `K = 1`, and the datum displayed by the `let`s
and the equations `hX`, `hV`, `hU`: `a = min a₀ 1`, `θ = a / 32`, `Γ`, `C₃` the factors of
the theorem at `a`, `e` the minimum of `ρ₁ / 2` and three smallness thresholds, the field `Z`
equal to `(e/2) σ_z` on the fine link `⟨(10, 10), 0⟩` (the corner link of the block of `c₋`) and
to `0` elsewhere, `X = diag (θ, -θ)`, `V = exp (i X)`, the background `U` equal to `V` on the link
`⟨0, 0⟩` and to `1` elsewhere, the coarse link `c = ⟨(5, 5), 0⟩`. The conjuncts: the datum
exists (the unconditional fact is `pauliZ_mem_selfAdjoint_and_mem_unitary_and_diagonal`; the
conjunct under `∀ X` does not show that `X` exists); `V σ_x ≠ σ_x V`; the plaquette of `U` at `0`
is `V` and `V ≠ 1`; the hypotheses of
the theorem (`2 ≤ 2`, the threshold, `4 ≤ 15`, `15 ≤ 15`, the volume, `0 ≤ a ≤ a₀`, (52),
`0 < e ≤ ρ₁`, the three smallness conditions, `‖Z‖ < e`, `0 ≤ 0 ≤ 1`); its conclusions of
differentiability and of (156), (157) at `(⟨(10, 10), 0⟩, σ_z, c)`; `Z ≠ 0`; the left side of (156)
at the field `0` equals `1/4`; and at `Z` it is positive. -/
theorem exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette_witness :
    let H := exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette
      (ι := Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) (L := 2) le_rfl
    let r := H.choose
    let H₁ := H.choose_spec.2
    let B := H₁.choose
    let H₂ := H₁.choose_spec.2
    let C₁' := H₂.choose
    let H₃ := H₂.choose_spec.2
    let a₀ := H₃.choose
    let H₄ := H₃.choose_spec.2
    let ρ₁ := H₄.choose
    let a := min a₀ 1
    let θ := a / 32
    let Γ := Real.exp (4 * Fintype.card (Fin 2) * C₁' * a /
      (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2 - 1)))
    let C₃ := 16 * Fintype.card (Fin 2) * (8 * B / r ^ 2) *
      ((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2) / ((2 : ℕ) : ℝ) ^ 2
    let e := min (ρ₁ / 2) (min (4 / (16 * (8 * B / r ^ 2) * Γ + 1))
      (min (r / 4 / (2 * Γ + 1)) (1 / (8 * C₃ * Γ ^ 2 + 8))))
    let Z : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ :=
      Pi.single ⟨![10, 10], 0⟩ (((e / 2 : ℝ) : ℂ) • !![1, 0; 0, -1])
    ∀ X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      (X : Matrix (Fin 2) (Fin 2) ℂ) = diagonal (fun k ↦ ((![θ, -θ] k : ℝ) : ℂ)) →
    ∀ V : unitary (Matrix (Fin 2) (Fin 2) ℂ), V = selfAdjoint.expUnitary X →
    ∀ U : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ), U = (fun l ↦ if l = ⟨0, 0⟩ then V else 1) →
    (diagonal fun k ↦ ((![θ, -θ] k : ℝ) : ℂ)) ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (V : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] ≠
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ) ∧
    plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ = V ∧ V ≠ 1 ∧
    (2 : ℕ) ≤ 2 ∧ 2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 15 ∧ 4 ≤ 15 ∧ 15 ≤ 15 ∧
    2 * ((2 * Fintype.card (Fin 2) + 3) * 2 + 1) ≤ 2 * 15 ∧ 0 ≤ a ∧ a ≤ a₀ ∧
    (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ a * ((((2 : ℕ) : ℝ) ^ 1)⁻¹) ^ 2) ∧
    0 < e ∧ e ≤ ρ₁ ∧
    8 * (8 * B / r ^ 2) * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) * e ≤ ((2 : ℕ) : ℝ) ^ 2 ∧
    2 * (((2 : ℕ) : ℝ) ^ (1 - (0 + 1)) * Γ) * e ≤ r / 4 ∧
    ‖Z‖ < e ∧ (0 : ℕ) ≤ 0 ∧ (0 : ℕ) ≤ 1 ∧
    C₃ * (((2 : ℕ) : ℝ) ^ (1 - (0 + 1)) * Γ * e) ≤ 1 ∧
    DifferentiableAt ℂ (towerNewCoordC contourFamily U 0) Z ∧
    ‖fderiv ℂ (towerNewCoordC contourFamily U 0) Z (Pi.single ⟨![10, 10], 0⟩ !![1, 0; 0, -1])
        ⟨![5, 5], 0⟩‖ ≤
      ((((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2)) ^ (1 - 0))⁻¹ * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) *
        (1 + C₃ * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ * e)) *
          ‖(!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)‖ ∧
    ‖(fderiv ℂ (towerNewCoordC contourFamily U 0) Z -
        fderiv ℂ (towerNewCoordC contourFamily U 0) 0)
          (Pi.single ⟨![10, 10], 0⟩ !![1, 0; 0, -1]) ⟨![5, 5], 0⟩‖ ≤
      C₃ * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ * e) *
        (((((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2)) ^ (1 - 0))⁻¹ * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) *
          ‖(!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)‖) ∧
    Z ≠ 0 ∧
    ‖fderiv ℂ (towerNewCoordC contourFamily U 0) 0 (Pi.single ⟨![10, 10], 0⟩ !![1, 0; 0, -1])
        ⟨![5, 5], 0⟩‖ = 1 / 4 ∧
    0 < ‖fderiv ℂ (towerNewCoordC contourFamily U 0) Z
        (Pi.single ⟨![10, 10], 0⟩ !![1, 0; 0, -1]) ⟨![5, 5], 0⟩‖ := by
  intro H r H₁ B H₂ C₁' H₃ a₀ H₄ ρ₁ a θ Γ C₃ e Z X hX V hV U hU
  -- the constants of the theorem
  have hr0 : 0 < r := H.choose_spec.1
  have hB0 : 0 ≤ B := H₁.choose_spec.1
  have hC0 : 0 ≤ C₁' := H₂.choose_spec.1
  have ha₀0 : 0 < a₀ := H₃.choose_spec.1
  have hρ0 : 0 < ρ₁ := H₄.choose_spec.1
  have Hm := H₄.choose_spec.2
  -- the numbers
  obtain ⟨ha0, haa₀, hθ0, hθ1, hΓ0, hC₃0, he0, heρ, h1, h2, h3, hsmall⟩ :=
    fine_plaquette_witness_numbers (a := a) (θ := θ) (Γ := Γ) (C₃ := C₃) (e := e) hr0 hB0 hC0 ha₀0
      hρ0 rfl rfl rfl rfl rfl
  have p1 : ((2 : ℕ) : ℝ) ^ (1 - 0) = 2 := by norm_num
  have p2 : (((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2)) ^ (1 - 0) = 4 := by
    norm_num [Fintype.card_fin]
  have hthr : 2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 15 := by
    norm_num [coarsePlaquetteRadius, Fintype.card_fin]
  have hvol : 2 * ((2 * Fintype.card (Fin 2) + 3) * 2 + 1) ≤ 2 * 15 := by
    norm_num [Fintype.card_fin]
  -- the generator, the curvature and `σ_z`
  obtain ⟨hσsa, hσu, hσn, hdiag⟩ := pauliZ_mem_selfAdjoint_and_mem_unitary_and_diagonal ![θ, -θ]
  obtain ⟨hV1, hVσx⟩ := norm_expUnitary_diagonal_sub_one_le_and_mul_ne hθ0 hθ1 X hX
  rw [← hV] at hV1 hVσx
  have hVne : V ≠ 1 := fun h ↦ hVσx (by rw [h]; simp)
  have hplaq : plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ = V := by
    rw [hU]
    exact plaquetteHolonomy_single_link_eq (by decide +kernel) V
  have hUl : ∀ l, ‖((U l : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
      2 * θ := by
    intro l
    rw [hU]
    dsimp only
    split_ifs
    · exact hV1
    · simp only [OneMemClass.coe_one, sub_self, norm_zero]
      positivity
  have h52U : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        a * ((((2 : ℕ) : ℝ) ^ 1)⁻¹) ^ 2 := by
    intro p
    refine (norm_plaquetteHolonomy_sub_one_le_four_mul _ U hUl p).trans (le_of_eq ?_)
    change 4 * (2 * (a / 32)) = a * ((((2 : ℕ) : ℝ) ^ 1)⁻¹) ^ 2
    push_cast
    ring
  have h521 : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
      (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ a * ((((2 : ℕ) : ℝ) ^ 1)⁻¹) ^ 2 := by
    intro p
    simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
      OneMemClass.coe_one, sub_self, norm_zero]
    positivity
  -- the field
  have hZb : ‖Z ⟨![10, 10], 0⟩‖ = e / 2 := by
    change ‖(Pi.single ⟨![10, 10], 0⟩ (((e / 2 : ℝ) : ℂ) • !![1, 0; 0, -1]) :
      LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
        ⟨![10, 10], 0⟩‖ = e / 2
    rw [Pi.single_eq_same, norm_smul, hσn, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ e / 2)]
  have hZn : ‖Z‖ < e := by
    have hle : ‖Z‖ ≤ e / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
      by_cases hl : l = ⟨![10, 10], 0⟩
      · rw [hl]
        exact hZb.le
      · change ‖(Pi.single ⟨![10, 10], 0⟩ (((e / 2 : ℝ) : ℂ) • !![1, 0; 0, -1]) :
          LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
            l‖ ≤ e / 2
        rw [Pi.single_eq_of_ne hl, norm_zero]
        positivity
    exact lt_of_le_of_lt hle (half_lt_self he0)
  have hZ0 : Z ≠ 0 := by
    intro h
    rw [h, Pi.zero_apply, norm_zero] at hZb
    linarith only [hZb, he0]
  -- the theorem at `U` (at `Z` and at `0`) and at the flat background `1` (at `0`)
  have h0e : ‖(0 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) →
      Matrix (Fin 2) (Fin 2) ℂ)‖ < e := by
    rw [norm_zero]
    exact he0
  have HU := Hm 15 hthr (by decide) 15 1 le_rfl hvol U a ha0.le haa₀ h52U 0 e he0 heρ h1 h2 Z
    hZn 0 le_rfl (Nat.zero_le 1)
  have hdU0 := (Hm 15 hthr (by decide) 15 1 le_rfl hvol U a ha0.le haa₀ h52U 0 e he0 heρ h1 h2
    0 h0e 0 le_rfl (Nat.zero_le 1)).2.2.2.2.1
  have hd10 := (Hm 15 hthr (by decide) 15 1 le_rfl hvol 1 a ha0.le haa₀ h521 0 e he0 heρ h1 h2
    0 h0e 0 le_rfl (Nat.zero_le 1)).2.2.2.2.1
  obtain ⟨-, -, -, -, hdU, H6⟩ := HU
  obtain ⟨E1, E2⟩ := H6 h3 ⟨![10, 10], 0⟩ !![1, 0; 0, -1] ⟨![5, 5], 0⟩
  -- the entry at `0` reads only the blocks of `c`, where `U = 1`: the flat value `σ_z / 4`
  have hent0 := fderiv_towerNewCoordC_apply_congr_of_towerIndex isContourChoice_contourFamily
    (U := U) (U' := 1) (Nat.zero_le 1) ⟨![5, 5], 0⟩ (fun l hl1 _ ↦ by
      rw [hU]
      have hl0 : l ≠ ⟨0, 0⟩ := by
        rintro rfl
        revert hl1
        decide +kernel
      simp [hl0]) hdU0 hd10 (Pi.single ⟨![10, 10], 0⟩ !![1, 0; 0, -1])
  have hflat := nsmul_fderiv_towerNewCoordC_one_single_corner (A := Matrix (Fin 2) (Fin 2) ℂ)
    ⟨!![1, 0; 0, -1], hσsa⟩
  have hval : ‖fderiv ℂ (towerNewCoordC contourFamily U 0) 0
      (Pi.single ⟨![10, 10], 0⟩ !![1, 0; 0, -1]) ⟨![5, 5], 0⟩‖ = 1 / 4 := by
    rw [hent0]
    have hf : (4 : ℕ) • fderiv ℂ (towerNewCoordC contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0) 0 (Pi.single ⟨![10, 10], 0⟩ !![1, 0; 0, -1])
            ⟨![5, 5], 0⟩ = !![1, 0; 0, -1] := hflat
    have hn := congrArg (fun x : Matrix (Fin 2) (Fin 2) ℂ ↦ ‖x‖) hf
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, hσn] at hn
    have h4 : ‖((4 : ℕ) : ℝ)‖ = 4 := by norm_num
    rw [h4] at hn
    linarith only [hn]
  -- the entry at `Z` is positive
  have htri := norm_sub_norm_le
    (fderiv ℂ (towerNewCoordC contourFamily U 0) 0 (Pi.single ⟨![10, 10], 0⟩ !![1, 0; 0, -1])
      ⟨![5, 5], 0⟩)
    (fderiv ℂ (towerNewCoordC contourFamily U 0) Z (Pi.single ⟨![10, 10], 0⟩ !![1, 0; 0, -1])
      ⟨![5, 5], 0⟩)
  rw [norm_sub_rev] at htri
  have hE2 : C₃ * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ * e) *
      (((((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2)) ^ (1 - 0))⁻¹ * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) *
        ‖(!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ)‖) = C₃ * Γ ^ 2 * e := by
    rw [hσn, p1, p2]
    ring
  have E2' : ‖fderiv ℂ (towerNewCoordC contourFamily U 0) Z
      (Pi.single ⟨![10, 10], 0⟩ !![1, 0; 0, -1]) ⟨![5, 5], 0⟩ -
        fderiv ℂ (towerNewCoordC contourFamily U 0) 0
          (Pi.single ⟨![10, 10], 0⟩ !![1, 0; 0, -1]) ⟨![5, 5], 0⟩‖ ≤ C₃ * Γ ^ 2 * e :=
    E2.trans_eq hE2
  have hpos : 0 < ‖fderiv ℂ (towerNewCoordC contourFamily U 0) Z
      (Pi.single ⟨![10, 10], 0⟩ !![1, 0; 0, -1]) ⟨![5, 5], 0⟩‖ := by
    linarith only [htri, E2', hval, hsmall]
  exact ⟨hdiag, hσsa, hσu, hVσx, hplaq, hVne, le_rfl, hthr, by decide, le_rfl, hvol, ha0.le,
    haa₀, h52U, he0, heρ, h1, h2, hZn, le_rfl, Nat.zero_le 1, h3, hdU, E1, E2, hZ0, hval, hpos⟩

end LatticeGauge
