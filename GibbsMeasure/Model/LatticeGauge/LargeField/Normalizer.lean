/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalGaussian
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist
public import GibbsMeasure.Model.LatticeGauge.LargeField.SharpRegion
public import GibbsMeasure.Model.LatticeGauge.LargeField.AnalyticCore
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Midpoint
public import GibbsMeasure.Mathlib.Analysis.PSeries.LatticeExp
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.Convex

/-!
# The finite operations of the Gaussian normalizer

The Gaussian normalizer of YM3_main.tex §"The Gaussian normalizer" (L38408–38583) is assembled from
finite operations, three of which are defined here on matrices, finite sets of cubes and colour
endomorphisms; the actual regional forms `A_{Y,N}` and pivot coefficients `m_c` they are applied
to are constructed in `FluctuationForm` / `PivotChart`, and the pointed sum (II-44-21) reads the
tents `h_z` of II-20-6 at the midpoints of the bonds (`LatticeGauge.tentWeight`).

* `normalizerDiagonal c A b = (#κ) log c - ∑_{n ≥ 1} n⁻¹ tr (1 - c⁻¹ A)^n (b, b)` (II-44-14,
  L38511–38514), the trace on the colour block of the bond `b`. The source trace is on the
  three-dimensional complex Lie algebra, `#κ = 3`. Under the midpoint estimate
  `‖1 - c⁻¹ A‖ ≤ q < 1` the series converges normally (`summable_normalizerDiagonal_series`) and
  `|f_b| ≤ (#κ) |log c| + (#κ) log (1/(1 - q))` (`norm_normalizerDiagonal_le`, the bound `F_N`
  of L38515–38516). The series does not depend on the centre on its convergence domain
  (`normalizerDiagonal_eq_of_norm_lt`).
* `normalizerDifference f S X = ∑_{S ⊆ Y ⊆ X} (-1)^{#X - #Y} f Y` (II-44-16, L38518–38521), the
  Möbius difference over the cubes of the regions between `S = S_N(b)` and `X`, with values in an
  additive group; `normalizerDifference_self`: it is `f X` at `S = X`. At `S = ∅` it is the
  connected coefficient `a_S = ∑_{Y ⊆ S} (-1)^{#S - #Y} g_Y` of the regional forms
  (`connectedCoefficient`, II-29-11), and `sum_connectedCoefficient` is the printed inversion
  `∑_{S ⊆ Y} a_S = g_Y` (L37702–37705).
* The constants of the series (L37907–37913, L38503–38516): `latticeSumConstant ι v = c_lat(v)`,
  `resolventCoefficientBound ι γ C_a δ_a = B_a = max{γ, 2√2 C_a c_lat(δ_a/2)}`,
  `normalizerCentre γ B_a = c_N = ½(B_a + γ/2)` and `normalizerRatio γ B_a = q_N`, closed formulas
  of the flat gap `γ` (eq:cv-flat-gap) and the constants `C_a`, `δ_a` of Proposition II-30-49,
  whose existence the source proves (inputs). `norm_one_sub_normalizerCentre_inv_smul_le` is the
  midpoint estimate `‖T_Y‖ ≤ q_N` from the spectral window `[γ/2, B_a]` and the perturbation
  bound `γ/8`; `norm_normalizerDiagonal_normalizerCentre_le` the bound `F_N`.
* `pivotLog L m = -Log det (L m)` (L38529–38531), the pivot contribution `z_c` at the pivot
  coefficient `m = m_c(𝓜^k 𝐔)`, with the principal logarithm `Log`.
  `pivotLog_eq_six_log_sub` is the identity `z_c = 6 log L - Log det (L³ m_c)` of
  (eq:normalizer-pivot-log), L38566–38567, on a three-dimensional colour space at every
  invertible `m`; `pivotLog_smul_one` is its vacuum value `z_c = 6 log L` at `m_c(𝟏) = L⁻³`
  (L38548).

At the step `k → k + 1` of the tower of depth `K` (level-`k` bonds, coarse cubes of level `k + 1`):

* `normalizerNeighbourhood L N K M k r b`: the clearance neighbourhood `S_N(b)` (L38436–38437) at
  `r = r_N` (`ConstructionData.normalizerClearance`), the coarse cubes of the level-`k` sites within
  sup distance `r` of an end point of `b`; witnesses: the coarse cubes of both end points lie in it;
* `normalizerInnerLinks L N K M k r Y`: the deep bonds `Y_N^- = {b ∈ 𝔛 : S_N(b) ⊆ Y}`
  (L38437–38439); witness `normalizerInnerLinks_of_forall_mem` (all nonpivot bonds, `Y` everything);
* `normalizerLocalSeries`: `f_b(Y; P)` (II-44-14) at a form `A` of the bonds of `Y`, i.e.
  `normalizerDiagonal` of the compression `A_{Y,N} = χ_{Y_N^-} A χ_{Y_N^-}ᵀ`;
* `normalizerUnnormalizedOn`: `N^{un}(X, b; P)` (L38573–38577) at given regional forms and pivot
  logarithms: `-½ E^N(X; P, b)` on nonpivot bonds with `S_N(b) ⊆ X`
  (`normalizerUnnormalizedOn_of_notMem`), `z_c` at `b₀(c)`, `X = X(c)`
  (`normalizerUnnormalizedOn_levelPivotLink`), `0` otherwise.

* `tentPointed L N K k F z = ∑_b h_z(b) F(b)` (II-44-21), YM3-D's tents `bondTent`;
  `sum_tentPointed`: summed over `z` it is `∑_b F(b)` (partition of unity);
* `normalizerDomain D N K k X`: `𝒬^N(X) = 𝒬_t(X; α_N, a_N, a_N)` (II-44-10) on YM3-D's
  `simpleDomain`; witness `trivialTriple_mem_normalizerDomain`.

* `pairPivotTerm L N K k P c`: `z_c(P)` at a pair (the terms depend only on the pair, II-44-37);
* `normalizerBondOn`: `N(X, b; P) = N^{un}(X, b; P) - N^{un}(X, b; P₀)` (II-44-18) at a family of
  regional forms of the pairs; it vanishes at `P₀` (`normalizerBondOn_vacuum`);
* `normalizerPointedOn`: the pointed normalizer `N^{(t)}(X, P, z)` (II-44-21) of every level as
  `PointedTerms` (`sum_normalizerPointedOn`, `normalizerPointedOn_vacuum`);
* `simpleDomain_cubeGauge_eq_of_boxRatio_eq`: at an integer box ratio `𝔬 = cubeSide` with
  `𝔬 B^{(cg)} = cubeGauge`, the cube-gauge side and bound of `𝒬_j` are those of CMP 109 (1.12).

The regional forms `𝖠_Y` (the fluctuation form of the maximal tower over `Y`, eq:cv-form) read the
decoupled response of rs113 §3.1 and are owed; at them `normalizerBondOn` and
`normalizerPointedOn` (with `r = r_N`, `cN = c_N`) are the exports `normalizerBond`,
`normalizerPointed`.
The midpoint estimate at the actual forms, the branch of `Log` on the source domain and the decay
of the connected terms are owed theorems of Proposition II-44-37; these definitions are total.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

/-! ### The diagonal series and the connected difference -/

section Diagonal

variable {B κ : Type*} [Fintype B] [DecidableEq B] [Fintype κ] [DecidableEq κ]

/-- **The local normalizer series** `f_b = (#κ) log c - ∑_{n ≥ 1} n⁻¹ tr T^n(b, b)`,
`T = 1 - c⁻¹ A`, of a form `A` on bonds `B` with colours `κ` (II-44-14, L38508–38514: `c = c_N`,
`A = A_{Y,N}`, `#κ = 3`); the trace is on the colour block of the bond `b`. -/
noncomputable def normalizerDiagonal (c : ℝ) (A : Matrix (B × κ) (B × κ) ℂ) (b : B) : ℂ :=
  (Fintype.card κ : ℂ) * (Real.log c : ℂ) -
    ∑' q : ℕ, ((q + 1 : ℕ) : ℂ)⁻¹ * ∑ a : κ, ((1 - (c : ℂ)⁻¹ • A) ^ (q + 1)) (b, a) (b, a)

/-- At the form `A = c 𝟙`, `T = 0` and `f_b = (#κ) log c`. -/
theorem normalizerDiagonal_smul_one {c : ℝ} (hc : c ≠ 0) (b : B) :
    normalizerDiagonal c ((c : ℂ) • (1 : Matrix (B × κ) (B × κ) ℂ)) b =
      (Fintype.card κ : ℂ) * (Real.log c : ℂ) := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  have hT : (1 : Matrix (B × κ) (B × κ) ℂ) - (c : ℂ)⁻¹ • (c : ℂ) • 1 = 0 := by
    rw [smul_smul, inv_mul_cancel₀ hc', one_smul, sub_self]
  simp only [normalizerDiagonal, hT]
  simp

open scoped Matrix.Norms.L2Operator in
/-- **The local normalizer series converges normally** (II-44-14, L38511–38516): if
`‖1 - c⁻¹ A‖ ≤ q < 1` in the `L²` operator norm (the midpoint estimate `‖T_Y‖ ≤ q_N`), the series
`∑_{n ≥ 1} n⁻¹ tr T^n(b, b)` converges absolutely, with sum of modulus at most
`(#κ) log (1/(1 - q))`. -/
theorem summable_normalizerDiagonal_series {c q : ℝ} {A : Matrix (B × κ) (B × κ) ℂ}
    (hq : ‖1 - (c : ℂ)⁻¹ • A‖ ≤ q) (hq1 : q < 1) (b : B) :
    Summable (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℂ)⁻¹ * ∑ a : κ, ((1 - (c : ℂ)⁻¹ • A) ^ (n + 1)) (b, a) (b, a)) ∧
      ‖∑' n : ℕ, ((n + 1 : ℕ) : ℂ)⁻¹ *
          ∑ a : κ, ((1 - (c : ℂ)⁻¹ • A) ^ (n + 1)) (b, a) (b, a)‖ ≤
        Fintype.card κ * -Real.log (1 - q) := by
  set T := 1 - (c : ℂ)⁻¹ • A
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hq
  have hb (n : ℕ) : ‖((n + 1 : ℕ) : ℂ)⁻¹ * ∑ a : κ, (T ^ (n + 1)) (b, a) (b, a)‖ ≤
      (Fintype.card κ : ℝ) * (q ^ (n + 1) / (n + 1)) := by
    have hs : ‖∑ a : κ, (T ^ (n + 1)) (b, a) (b, a)‖ ≤ Fintype.card κ * q ^ (n + 1) := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∀ a ∈ (univ : Finset κ), ‖(T ^ (n + 1)) (b, a) (b, a)‖ ≤ q ^ (n + 1) :=
        fun a _ ↦ (Matrix.norm_apply_le_l2_opNorm _ _ _).trans
          ((norm_pow_le' T n.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) hq _))
      refine (sum_le_sum h1).trans ?_
      simp
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * ‖∑ a : κ, (T ^ (n + 1)) (b, a) (b, a)‖
        ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (Fintype.card κ * q ^ (n + 1)) := by gcongr
      _ = (Fintype.card κ : ℝ) * (q ^ (n + 1) / (n + 1)) := by push_cast; ring
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := q)
    (by rw [abs_of_nonneg hq0]; exact hq1)
  have hg := hlog.mul_left (Fintype.card κ : ℝ)
  have hn : Summable fun n : ℕ ↦
      ‖((n + 1 : ℕ) : ℂ)⁻¹ * ∑ a : κ, (T ^ (n + 1)) (b, a) (b, a)‖ :=
    hg.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  refine ⟨hn.of_norm, (norm_tsum_le_tsum_norm hn).trans ?_⟩
  exact hasSum_le hb hn.hasSum hg

open scoped Matrix.Norms.L2Operator in
/-- **The bound `F_N` of the local normalizer series** (L38515–38516): if `‖1 - c⁻¹ A‖ ≤ q < 1`,
then `|f_b| ≤ (#κ) |log c| + (#κ) log (1/(1 - q))`. -/
theorem norm_normalizerDiagonal_le {c q : ℝ} {A : Matrix (B × κ) (B × κ) ℂ}
    (hq : ‖1 - (c : ℂ)⁻¹ • A‖ ≤ q) (hq1 : q < 1) (b : B) :
    ‖normalizerDiagonal c A b‖ ≤
      Fintype.card κ * |Real.log c| + Fintype.card κ * -Real.log (1 - q) := by
  refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_)
    (summable_normalizerDiagonal_series hq hq1 b).2)
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]

open scoped Matrix.Norms.L2Operator in
/-- **The local normalizer series does not depend on its centre** (II-44-14, L38506–38514, where
`c = c_N` is a choice): for `c, c′ > 0` with `‖1 - c⁻¹ A‖ < 1` and `‖1 - c′⁻¹ A‖ < 1`,
`f_b` at `c` equals `f_b` at `c′` (on its convergence domain `f_b = tr_b log A`). In `s = c⁻¹` the
function `-(#κ) log s - ∑ (n+1)⁻¹ tr_b (1 - sA)^{n+1}` has derivative
`-(#κ)/s + tr_b ((sA)⁻¹ A) = 0` (termwise, `hasDerivAt_tsum_of_isPreconnected`; the Neumann
series) on the convex open set `{Re s > 0, ‖1 - sA‖ < ρ}` containing both centres. -/
theorem normalizerDiagonal_eq_of_norm_lt {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    {A : Matrix (B × κ) (B × κ) ℂ} (h : ‖1 - (c : ℂ)⁻¹ • A‖ < 1)
    (h' : ‖1 - (c' : ℂ)⁻¹ • A‖ < 1) (b : B) :
    normalizerDiagonal c A b = normalizerDiagonal c' A b := by
  classical
  let ℓ : Matrix (B × κ) (B × κ) ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (∑ a : κ, Matrix.entryLinearMap ℂ ℂ (b, a) (b, a))
  have hℓ (M : Matrix (B × κ) (B × κ) ℂ) : ℓ M = ∑ a : κ, M (b, a) (b, a) := by
    change (∑ a : κ, Matrix.entryLinearMap ℂ ℂ (b, a) (b, a)) M = _
    rw [LinearMap.sum_apply]
    rfl
  let T : ℂ → Matrix (B × κ) (B × κ) ℂ := fun s ↦ 1 - s • A
  let ρ : ℝ := (max ‖T (c : ℂ)⁻¹‖ ‖T (c' : ℂ)⁻¹‖ + 1) / 2
  have hρ1 : ρ < 1 := by
    have : max ‖T (c : ℂ)⁻¹‖ ‖T (c' : ℂ)⁻¹‖ < 1 := max_lt h h'
    simp only [ρ]
    linarith
  have hρc : ‖T (c : ℂ)⁻¹‖ < ρ := by
    have : ‖T (c : ℂ)⁻¹‖ ≤ max ‖T (c : ℂ)⁻¹‖ ‖T (c' : ℂ)⁻¹‖ := le_max_left _ _
    simp only [ρ]
    linarith
  have hρc' : ‖T (c' : ℂ)⁻¹‖ < ρ := by
    have : ‖T (c' : ℂ)⁻¹‖ ≤ max ‖T (c : ℂ)⁻¹‖ ‖T (c' : ℂ)⁻¹‖ := le_max_right _ _
    simp only [ρ]
    linarith
  let t : Set ℂ := {s | 0 < s.re} ∩ {s | ‖T s‖ < ρ}
  have ht_open : IsOpen t := by
    refine (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt ?_ continuous_const)
    exact (continuous_const.sub (continuous_id.smul continuous_const)).norm
  have ht_conv : Convex ℝ t := by
    refine (convex_halfSpace_re_gt 0).inter ?_
    intro x hx y hy a e ha he hae
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hrw : T (a • x + e • y) = (a : ℂ) • T x + (e : ℂ) • T y := by
      have hae' : (a : ℂ) + (e : ℂ) = 1 := by exact_mod_cast hae
      simp only [T, Complex.real_smul, smul_sub, smul_smul]
      rw [sub_add_sub_comm, ← add_smul (a : ℂ) (e : ℂ) (1 : Matrix (B × κ) (B × κ) ℂ), hae',
        one_smul, ← add_smul (↑a * x) (↑e * y) A]
    rw [hrw]
    calc ‖(a : ℂ) • T x + (e : ℂ) • T y‖ ≤ a * ‖T x‖ + e * ‖T y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg he]
      _ < ρ := by
          rcases ha.eq_or_lt with ha0 | ha0
          · subst ha0
            simp only [zero_add] at hae
            subst hae
            simpa using hy
          · nlinarith
  have hmem (r : ℝ) (hr : 0 < r) (hT : ‖T (r : ℂ)⁻¹‖ < ρ) : ((r : ℂ)⁻¹) ∈ t := by
    refine ⟨?_, hT⟩
    simp only [Set.mem_ofPred_eq, Complex.inv_re, Complex.ofReal_re, Complex.normSq_ofReal]
    positivity
  -- the derivative of the powers
  have hcomm (s : ℂ) : Commute A (T s) :=
    (Commute.one_right A).sub_right ((Commute.refl A).smul_right s)
  have hTd (s : ℂ) : HasDerivAt T (-A) s := by
    have := ((hasDerivAt_id s).smul_const A).const_sub (1 : Matrix (B × κ) (B × κ) ℂ)
    simpa [T] using this
  have hpow (s : ℂ) (q : ℕ) :
      HasDerivAt (fun s ↦ T s ^ (q + 1)) (-((q + 1 : ℕ) : ℂ) • (T s ^ q * A)) s := by
    induction q with
    | zero => simpa using hTd s
    | succ q ih =>
      have hm := ih.mul (hTd s)
      have hf : (fun s ↦ T s ^ (q + 1 + 1)) = (fun s ↦ T s ^ (q + 1)) * T := by
        funext s
        simp [pow_succ]
      rw [hf]
      convert hm using 1
      have hA : T s ^ q * A * T s = T s ^ (q + 1) * A := by
        rw [mul_assoc, (hcomm s).eq, ← mul_assoc, pow_succ]
      rw [smul_mul_assoc, hA]
      push_cast
      rw [mul_neg, neg_add (↑q + 1 : ℂ) 1, add_smul, neg_one_smul]
  have hg (q : ℕ) (s : ℂ) :
      HasDerivAt (fun s ↦ ((q + 1 : ℕ) : ℂ)⁻¹ * ℓ (T s ^ (q + 1))) (-ℓ (T s ^ q * A)) s := by
    have hq : ((q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.succ_ne_zero
    refine ((ℓ.hasFDerivAt.comp_hasDerivAt s (hpow s q)).const_mul
      (((q + 1 : ℕ) : ℂ)⁻¹)).congr_deriv ?_
    rw [map_smul, smul_eq_mul]
    field_simp
  have hTpow (s : ℂ) (q : ℕ) : ‖T s ^ q‖ ≤ ‖T s‖ ^ q := by
    rcases q with _ | q
    · simpa using Matrix.l2_opNorm_one_le
    · exact norm_pow_le' _ q.succ_pos
  have hℓle (M : Matrix (B × κ) (B × κ) ℂ) : ‖ℓ M‖ ≤ Fintype.card κ * ‖M‖ := by
    rw [hℓ]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a, ‖M (b, a) (b, a)‖ ≤ ∑ _a : κ, ‖M‖ :=
          sum_le_sum fun a _ ↦ Matrix.norm_apply_le_l2_opNorm M (b, a) (b, a)
      _ = _ := by simp
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρc.le
  have hbound (q : ℕ) (s : ℂ) (hs : s ∈ t) :
      ‖-ℓ (T s ^ q * A)‖ ≤ Fintype.card κ * ‖A‖ * ρ ^ q := by
    rw [norm_neg]
    refine (hℓle _).trans ?_
    have h1 : ‖T s ^ q * A‖ ≤ ρ ^ q * ‖A‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((hTpow s q).trans (pow_le_pow_left₀ (norm_nonneg _) hs.2.le q)) (norm_nonneg _))
    calc (Fintype.card κ : ℝ) * ‖T s ^ q * A‖ ≤ Fintype.card κ * (ρ ^ q * ‖A‖) := by gcongr
      _ = _ := by ring
  have hu : Summable fun q : ℕ ↦ (Fintype.card κ : ℝ) * ‖A‖ * ρ ^ q :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left _
  have hsum0 : Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℂ)⁻¹ * ℓ (T (c : ℂ)⁻¹ ^ (q + 1)) := by
    refine (((summable_geometric_of_lt_one hρ0 hρ1).mul_left (Fintype.card κ : ℝ)).mul_left ρ
      ).of_norm_bounded fun q ↦ ?_
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖ℓ (T (c : ℂ)⁻¹ ^ (q + 1))‖ ≤ Fintype.card κ * ρ ^ (q + 1) :=
      (hℓle _).trans (by gcongr; exact (hTpow _ _).trans (pow_le_pow_left₀ (norm_nonneg _)
        hρc.le _))
    have h2 : ((q + 1 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_num)
    calc ((q + 1 : ℕ) : ℝ)⁻¹ * ‖ℓ (T (c : ℂ)⁻¹ ^ (q + 1))‖ ≤ 1 * (Fintype.card κ * ρ ^ (q + 1)) :=
          mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
      _ = ρ * (Fintype.card κ * ρ ^ q) := by ring
  have hsumD (s : ℂ) (hs : s ∈ t) :
      ∑' q : ℕ, -ℓ (T s ^ q * A) = -((Fintype.card κ : ℂ) * s⁻¹) := by
    have hT1 : ‖T s‖ < 1 := hs.2.trans hρ1
    have hsum : Summable fun q : ℕ ↦ T s ^ q := summable_geometric_of_norm_lt_one hT1
    have h1 : ∑' q : ℕ, T s ^ q * A = Ring.inverse (1 - T s) * A := by
      rw [hsum.tsum_mul_right, geom_series_eq_inverse _ hT1]
    have hs0 : s ≠ 0 := fun h0 ↦ by
      have := hs.1
      simp [h0] at this
    have hTA : 1 - T s = s • A := by simp [T]
    have hunit : IsUnit (s • A) := hTA ▸ (Units.oneSub (T s) hT1).isUnit
    have h2 : Ring.inverse (1 - T s) * A = s⁻¹ • 1 := by
      rw [hTA]
      calc Ring.inverse (s • A) * A = s⁻¹ • (Ring.inverse (s • A) * (s • A)) := by
            rw [mul_smul_comm, smul_smul, inv_mul_cancel₀ hs0, one_smul]
        _ = s⁻¹ • 1 := by rw [Ring.inverse_mul_cancel _ hunit]
    rw [tsum_neg, ← ℓ.map_tsum (hsum.mul_right A), h1, h2, map_smul, hℓ]
    simp [mul_comm]
  let G : ℂ → ℂ := fun s ↦ -(Fintype.card κ : ℂ) * Complex.log s -
    ∑' q : ℕ, ((q + 1 : ℕ) : ℂ)⁻¹ * ℓ (T s ^ (q + 1))
  have hG (s : ℂ) (hs : s ∈ t) : HasDerivAt G 0 s := by
    have hlog : HasDerivAt Complex.log s⁻¹ s :=
      Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.2 (Or.inl hs.1))
    have hD := hasDerivAt_tsum_of_isPreconnected hu ht_open ht_conv.isPreconnected
      (fun q y _ ↦ hg q y) (fun q y hy ↦ hbound q y hy) (hmem c hc hρc) hsum0 hs
    have := (hlog.const_mul (-(Fintype.card κ : ℂ))).sub hD
    convert this using 1
    rw [hsumD s hs]
    ring
  have hconst : G (c : ℂ)⁻¹ = G (c' : ℂ)⁻¹ :=
    ht_open.is_const_of_deriv_eq_zero ht_conv.isPreconnected
      (fun s hs ↦ (hG s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hG s hs).deriv) (hmem c hc hρc) (hmem c' hc' hρc')
  have hGc (r : ℝ) (hr : 0 < r) : G (r : ℂ)⁻¹ = normalizerDiagonal r A b := by
    have hl : Complex.log ((r : ℂ)⁻¹) = -(Real.log r : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_log (inv_nonneg.2 hr.le), Real.log_inv,
        Complex.ofReal_neg]
    simp only [G, hl, normalizerDiagonal, hℓ, T]
    ring
  rw [← hGc c hc, ← hGc c' hc', hconst]

variable {C E : Type*} [DecidableEq C] [AddCommGroup E]

/-- **The connected difference** `E = ∑_{S ⊆ Y ⊆ X} (-1)^{#X - #Y} f(Y)` over the regions between
`S` and `X`, counted in cubes, with values in an additive group: the normalizer's difference at
`E = ℂ` (II-44-16, L38518–38521: `S = S_N(b)`, `f(Y) = f_b(Y; P|_Y)`), and at `S = ∅` the
connected coefficients `a_S` of the regional forms (II-29-11, `connectedCoefficient`). -/
def normalizerDifference (f : Finset C → E) (S X : Finset C) : E :=
  ∑ Y ∈ X.powerset with S ⊆ Y, (-1 : ℤ) ^ (#X - #Y) • f Y

/-- At `S = X` the connected difference is the single term `f X`. -/
theorem normalizerDifference_self (f : Finset C → E) (X : Finset C) :
    normalizerDifference f X X = f X := by
  have h : {Y ∈ X.powerset | X ⊆ Y} = {X} := by
    ext Y
    simp only [mem_filter, mem_powerset, mem_singleton]
    exact ⟨fun h ↦ subset_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩
  simp [normalizerDifference, h]

/-- **The connected coefficients** `a_S = ∑_{Y ⊆ S} (-1)^{#S - #Y} g_Y` of a family `g` of
regional forms, `g_∅ = 0` in the source (II-29-11, L37700–37702: `g_Y` the fluctuation form of the
maximal separated tower over the grain region `Y`, compressed to `Y⁻` and extended by zero): the
connected difference from `∅`. -/
def connectedCoefficient (g : Finset C → E) (S : Finset C) : E :=
  normalizerDifference g ∅ S

/-- The alternating count of the regions between `T ⊆ Y` and `Y`:
`∑_{T ⊆ S ⊆ Y} (-1)^{#S - #T}` is `1` at `T = Y` and `0` otherwise. -/
theorem sum_neg_one_pow_card_sub_of_subset {T Y : Finset C} (hT : T ⊆ Y) :
    ∑ S ∈ Y.powerset with T ⊆ S, (-1 : ℤ) ^ (#S - #T) = if T = Y then 1 else 0 := by
  have e : ∑ S ∈ Y.powerset with T ⊆ S, (-1 : ℤ) ^ (#S - #T) =
      ∑ U ∈ (Y \ T).powerset, (-1 : ℤ) ^ #U := by
    refine Finset.sum_nbij' (fun S ↦ S \ T) (fun U ↦ U ∪ T) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_filter, mem_powerset] at hS
      exact mem_powerset.2 (sdiff_subset_sdiff hS.1 subset_rfl)
    · intro U hU
      rw [mem_powerset] at hU
      rw [mem_filter, mem_powerset]
      exact ⟨union_subset (hU.trans sdiff_subset) hT, subset_union_right⟩
    · intro S hS
      rw [mem_filter] at hS
      exact sdiff_union_of_subset hS.2
    · intro U hU
      rw [mem_powerset] at hU
      exact union_sdiff_cancel_right (disjoint_of_subset_left hU sdiff_disjoint)
    · intro S hS
      rw [mem_filter] at hS
      rw [card_sdiff_of_subset hS.2]
  rw [e, sum_powerset_neg_one_pow_card]
  exact if_congr (sdiff_eq_empty_iff_subset.trans
    ⟨fun h ↦ subset_antisymm hT h, fun h ↦ (congrArg (Y ⊆ ·) h).mpr subset_rfl⟩) rfl rfl

/-- **The connected coefficients sum to the regional form** (II-29-11, L37702–37705):
`∑_{S ⊆ Y} a_S = g_Y` ("the coefficient of `g_{Y'}` is `∑_{Y' ⊆ S ⊆ Y} (-1)^{#S - #Y'} =
𝟏_{Y' = Y}`"). -/
theorem sum_connectedCoefficient (g : Finset C → E) (Y : Finset C) :
    ∑ S ∈ Y.powerset, connectedCoefficient g S = g Y := by
  have h0 (S : Finset C) : connectedCoefficient g S =
      ∑ T ∈ S.powerset, (-1 : ℤ) ^ (#S - #T) • g T := by
    rw [connectedCoefficient, normalizerDifference, filter_true_of_mem fun T _ ↦ empty_subset T]
  simp only [h0]
  calc ∑ S ∈ Y.powerset, ∑ T ∈ S.powerset, (-1 : ℤ) ^ (#S - #T) • g T
      = ∑ T ∈ Y.powerset, ∑ S ∈ Y.powerset with T ⊆ S, (-1 : ℤ) ^ (#S - #T) • g T :=
        Finset.sum_comm' fun S T ↦ by
          simp only [mem_powerset, mem_filter]
          exact ⟨fun h ↦ ⟨⟨h.1, h.2⟩, h.2.trans h.1⟩, fun h ↦ ⟨h.1.1, h.1.2⟩⟩
    _ = ∑ T ∈ Y.powerset, if T = Y then g T else 0 := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        rw [← Finset.sum_smul, sum_neg_one_pow_card_sub_of_subset (mem_powerset.1 hT)]
        split_ifs <;> simp
    _ = g Y := by rw [Finset.sum_ite_eq', ite_eq_left (mem_powerset_self Y)]

end Diagonal

/-! ### The centre of the series -/

section Centre

variable (ι : Type*) [Fintype ι]

/-- **The lattice constant** `c_lat(v) = (#ι) ∑_{z ∈ ℤ^ι} e^{-v |z|_∞}` (L37907–37908, `ι = Fin 3`:
the factor `3` counts the positive bonds at a site); summable for `v > 0`
(`summable_latticeSumConstant`). -/
noncomputable def latticeSumConstant (v : ℝ) : ℝ :=
  Fintype.card ι * ∑' z : ι → ℤ, Real.exp (-(v * ‖z‖))

variable {ι} in
/-- **Witness**: the series of `c_lat(v)` converges for `v > 0`. -/
theorem summable_latticeSumConstant {v : ℝ} (hv : 0 < v) :
    Summable fun z : ι → ℤ ↦ Real.exp (-(v * ‖z‖)) :=
  summable_exp_neg_mul_norm_int hv

/-- **The coefficient-sum bound** `B_a = max{γ, 2√2 C_a c_lat(θ_a)}`, `θ_a = δ_a / 2`
(L37909–37913), at the flat gap `γ` of (eq:cv-flat-gap) (L31597–31600) and the constants `C_a`,
`δ_a` of Proposition II-30-49 (L37839–37842); these three are constants whose existence the source
proves, inputs here. -/
noncomputable def resolventCoefficientBound (γ Ca δa : ℝ) : ℝ :=
  max γ (2 * Real.sqrt 2 * Ca * latticeSumConstant ι (δa / 2))

variable {ι} in
theorem le_resolventCoefficientBound (γ Ca δa : ℝ) : γ ≤ resolventCoefficientBound ι γ Ca δa :=
  le_max_left _ _

/-- **The centre of the normalizer series** `c_N = ½(B_a + γ/2)` (L38506–38507), the midpoint of
the spectral window `[γ/2, B_a]` of the real-reference compression. -/
noncomputable def normalizerCentre (γ Ba : ℝ) : ℝ :=
  (Ba + γ / 2) / 2

/-- **The ratio** `q_N = (B_a - γ/4) / (B_a + γ/2)` (L38506–38507). -/
noncomputable def normalizerRatio (γ Ba : ℝ) : ℝ :=
  (Ba - γ / 4) / (Ba + γ / 2)

theorem normalizerCentre_pos {γ Ba : ℝ} (hγ : 0 < γ) (hγB : γ / 2 ≤ Ba) :
    0 < normalizerCentre γ Ba := by
  unfold normalizerCentre
  linarith

/-- `q_N < 1` (L38507). -/
theorem normalizerRatio_lt_one {γ Ba : ℝ} (hγ : 0 < γ) (hγB : γ / 2 ≤ Ba) :
    normalizerRatio γ Ba < 1 :=
  (div_lt_one (by linarith)).2 (by linarith)

theorem normalizerRatio_nonneg {γ Ba : ℝ} (hγ : 0 < γ) (hγB : γ / 4 ≤ Ba) :
    0 ≤ normalizerRatio γ Ba :=
  div_nonneg (by linarith) (by linarith)

/-- **The midpoint estimate** `‖T_Y‖ ≤ q_N` (L38503–38510): if the real-reference compression
`a₀` is self-adjoint with spectrum in `[γ/2, B_a]` and the complex perturbation has
`‖a - a₀‖ ≤ γ/8`, then `‖1 - c_N⁻¹ a‖ ≤ q_N`. The two hypotheses are the source's localisation
estimates (owed, Proposition II-44-37). -/
theorem norm_one_sub_normalizerCentre_inv_smul_le {A : Type*} [CStarAlgebra A] {γ Ba : ℝ}
    (hγ : 0 < γ) (hγB : γ / 2 ≤ Ba) {a a₀ : A} (ha₀ : IsSelfAdjoint a₀)
    (hs : spectrum ℝ a₀ ⊆ Set.Icc (γ / 2) Ba) (ha : ‖a - a₀‖ ≤ γ / 8) :
    ‖1 - (normalizerCentre γ Ba : ℂ)⁻¹ • a‖ ≤ normalizerRatio γ Ba := by
  have hc : normalizerCentre γ Ba = (γ / 2 + Ba) / 2 := by
    unfold normalizerCentre
    ring
  have hcpos := normalizerCentre_pos hγ hγB
  have h0 := IsSelfAdjoint.norm_one_sub_inv_smul_le ha₀ (by linarith) hγB hs
  rw [← hc] at h0
  have hsm : (normalizerCentre γ Ba : ℂ)⁻¹ • a₀ = (normalizerCentre γ Ba)⁻¹ • a₀ := by
    rw [← Complex.ofReal_inv]
    exact Complex.coe_smul _ _
  have e : (1 : A) - (normalizerCentre γ Ba : ℂ)⁻¹ • a =
      (1 - (normalizerCentre γ Ba : ℂ)⁻¹ • a₀) - (normalizerCentre γ Ba : ℂ)⁻¹ • (a - a₀) := by
    rw [smul_sub]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
  calc ‖1 - (normalizerCentre γ Ba : ℂ)⁻¹ • a₀‖ + (normalizerCentre γ Ba)⁻¹ * ‖a - a₀‖
      ≤ (Ba - γ / 2) / (Ba + γ / 2) + (normalizerCentre γ Ba)⁻¹ * (γ / 8) :=
        add_le_add (by rw [hsm]; exact h0)
          (mul_le_mul_of_nonneg_left ha (inv_nonneg.2 hcpos.le))
    _ = normalizerRatio γ Ba := by
        have hp : Ba + γ / 2 ≠ 0 := by linarith
        unfold normalizerCentre normalizerRatio
        field_simp
        ring

open scoped Matrix.Norms.L2Operator in
/-- **The bound `F_N` at the centre `c_N`** (L38510–38516): under the midpoint estimate
`‖1 - c_N⁻¹ A‖ ≤ q_N`, `|f_b| ≤ (#κ) |log c_N| + (#κ) log (1/(1 - q_N))`. -/
theorem norm_normalizerDiagonal_normalizerCentre_le {B κ : Type*} [Fintype B] [DecidableEq B]
    [Fintype κ] [DecidableEq κ] {γ Ba : ℝ} (hγ : 0 < γ) (hγB : γ / 2 ≤ Ba)
    {A : Matrix (B × κ) (B × κ) ℂ}
    (hA : ‖1 - (normalizerCentre γ Ba : ℂ)⁻¹ • A‖ ≤ normalizerRatio γ Ba) (b : B) :
    ‖normalizerDiagonal (normalizerCentre γ Ba) A b‖ ≤
      Fintype.card κ * |Real.log (normalizerCentre γ Ba)| +
        Fintype.card κ * -Real.log (1 - normalizerRatio γ Ba) :=
  norm_normalizerDiagonal_le hA (normalizerRatio_lt_one hγ hγB) b

end Centre

/-! ### The pivot logarithm -/

section PivotLog

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **The pivot contribution** `z_c = -Log det (L m)` at a pivot coefficient `m = m_c(𝓜^k 𝐔)`,
an endomorphism of the colour space, with the principal logarithm (L38529–38531). -/
noncomputable def pivotLog (L : ℕ) (m : Module.End ℂ V) : ℂ :=
  -Complex.log (LinearMap.det ((L : ℂ) • m))

variable [FiniteDimensional ℂ V]

/-- **(eq:normalizer-pivot-log), first identity** (L38566–38567): on a three-dimensional colour
space, `z_c = 6 log L - Log det (L³ m_c)` at every invertible pivot coefficient. -/
theorem pivotLog_eq_six_log_sub (hV : Module.finrank ℂ V = 3) {L : ℕ} (hL : 0 < L)
    {m : Module.End ℂ V} (hm : LinearMap.det m ≠ 0) :
    pivotLog L m = 6 * (Real.log L : ℂ) - Complex.log (LinearMap.det (((L : ℂ) ^ 3) • m)) := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have hp : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  have hp9 : (0 : ℝ) < ((L : ℝ) ^ 3) ^ 3 := by positivity
  rw [pivotLog, LinearMap.det_smul, LinearMap.det_smul, hV]
  have e1 : (L : ℂ) ^ 3 = (((L : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((L : ℂ) ^ 3) ^ 3 = ((((L : ℝ) ^ 3) ^ 3 : ℝ) : ℂ) := by push_cast; ring
  rw [e2, e1, Complex.log_ofReal_mul hp hm, Complex.log_ofReal_mul hp9 hm]
  simp only [Real.log_pow]
  push_cast
  ring

/-- **The vacuum pivot logarithm**: at `m_c(𝟏) = L⁻³ 𝟙` on a three-dimensional colour space
(L38548), `z_c = 6 log L` (L38566–38568). -/
theorem pivotLog_smul_one (hV : Module.finrank ℂ V = 3) {L : ℕ} (hL : 0 < L) :
    pivotLog L (((L : ℂ) ^ 3)⁻¹ • (1 : Module.End ℂ V)) = 6 * (Real.log L : ℂ) := by
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have hp : (0 : ℝ) < ((L : ℝ) ^ 2) ^ 3 := by positivity
  rw [pivotLog, smul_smul, LinearMap.det_smul, hV, map_one, mul_one]
  have e : ((L : ℂ) * ((L : ℂ) ^ 3)⁻¹) ^ 3 = (((((L : ℝ) ^ 2) ^ 3)⁻¹ : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [e, ← Complex.ofReal_log (inv_nonneg.2 hp.le), Real.log_inv]
  simp only [Real.log_pow]
  push_cast
  ring

end PivotLog

/-! ### The pivot term at a block field -/

section PivotTerm

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

variable (L N) in
/-- **The pivot term of the normalizer** `z_c = -Log det (L m_c(V))` at the block field `V`
(L38529–38531), on the colour space `𝔰𝔩(n, ℂ)`; `pivotLog_eq_six_log_sub` gives its second form
(eq:normalizer-pivot-log). -/
noncomputable def pivotNormalizerTerm (V : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod N) ι) : ℂ :=
  pivotLog L (pivotCoefficient L N V c : Module.End ℂ (tracelessSubmodule n))

end PivotTerm

/-! ### The clearance neighbourhood, the deep bonds and the unnormalised terms -/

section Clearance

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L N K M k : ℕ} [NeZero L] [NeZero N]

variable (L N K M k) in
/-- **The clearance neighbourhood** `S_N(b)` (II-44, L38436–38437) of a level-`k` bond `b` at the
clearance `r = r_N`: the coarse cubes (level `k + 1`, side `L M` in level-`k` units, corners on the
multiples of `L M`, `cubeIndex`) of the level-`k` sites within lattice sup distance `r` of an end
point of `b`. For `r ≥ 1` it is the source's "coarse cubes at sup distance less than `r_N` from
its segment" on the continuum torus `(ℝ/Tℤ)^ι` (`mem_normalizerNeighbourhood_iff_exists_dist_lt`,
NormalizerTorus; Divergences R4-1). -/
noncomputable def normalizerNeighbourhood (r : ℕ)
    (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) : Region ι L N K M (k + 1) :=
  (univ.filter fun y ↦ ZMod.torusSupDist y b.site ≤ r ∨
      ZMod.torusSupDist y (b.site + Pi.single b.dir 1) ≤ r).image
    (cubeIndex (L * M) (cubeCount (towerSize L N K) M L (k + 1)))

theorem mem_normalizerNeighbourhood {r : ℕ} {b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι}
    {q : Cubes ι L N K M (k + 1)} :
    q ∈ normalizerNeighbourhood L N K M k r b ↔ ∃ y, (ZMod.torusSupDist y b.site ≤ r ∨
      ZMod.torusSupDist y (b.site + Pi.single b.dir 1) ≤ r) ∧
        cubeIndex (L * M) (cubeCount (towerSize L N K) M L (k + 1)) y = q := by
  simp [normalizerNeighbourhood]

/-- **Witness**: the coarse cube of the start of `b` lies in `S_N(b)`. -/
theorem cubeIndex_site_mem_normalizerNeighbourhood (r : ℕ)
    (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :
    cubeIndex (L * M) (cubeCount (towerSize L N K) M L (k + 1)) b.site ∈
      normalizerNeighbourhood L N K M k r b :=
  mem_normalizerNeighbourhood.2 ⟨_, Or.inl (by simp), rfl⟩

/-- **Witness**: the coarse cube of the end of `b` lies in `S_N(b)`. -/
theorem cubeIndex_end_mem_normalizerNeighbourhood (r : ℕ)
    (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :
    cubeIndex (L * M) (cubeCount (towerSize L N K) M L (k + 1)) (b.site + Pi.single b.dir 1) ∈
      normalizerNeighbourhood L N K M k r b :=
  mem_normalizerNeighbourhood.2 ⟨_, Or.inr (by simp), rfl⟩

/-- `S_N(b)` grows with the clearance. -/
theorem normalizerNeighbourhood_mono {r r' : ℕ} (h : r ≤ r')
    (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :
    normalizerNeighbourhood L N K M k r b ⊆ normalizerNeighbourhood L N K M k r' b := by
  intro q hq
  obtain ⟨y, hy, rfl⟩ := mem_normalizerNeighbourhood.1 hq
  exact mem_normalizerNeighbourhood.2 ⟨y, hy.imp (·.trans h) (·.trans h), rfl⟩

variable (L N K M k) in
/-- **The deep bonds** `Y_N^- = {b ∈ 𝔛 : S_N(b) ⊆ Y}` of a coarse region `Y` (II-44,
L38437–38439): the positive nonpivot level-`k` bonds whose clearance neighbourhood lies in `Y`. -/
noncomputable def normalizerInnerLinks (r : ℕ) (Y : Region ι L N K M (k + 1)) :
    Finset (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :=
  univ.filter fun b ↦ normalizerNeighbourhood L N K M k r b ⊆ Y ∧ b ∉ levelPivotLinks L N K k

theorem mem_normalizerInnerLinks {r : ℕ} {Y : Region ι L N K M (k + 1)}
    {b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι} :
    b ∈ normalizerInnerLinks L N K M k r Y ↔
      normalizerNeighbourhood L N K M k r b ⊆ Y ∧ b ∉ levelPivotLinks L N K k := by
  simp [normalizerInnerLinks]

/-- `Y_N^-` grows with `Y`. -/
theorem normalizerInnerLinks_mono {r : ℕ} {Y Y' : Region ι L N K M (k + 1)} (h : Y ⊆ Y') :
    normalizerInnerLinks L N K M k r Y ⊆ normalizerInnerLinks L N K M k r Y' := fun _ hb ↦
  mem_normalizerInnerLinks.2 ⟨(mem_normalizerInnerLinks.1 hb).1.trans h,
    (mem_normalizerInnerLinks.1 hb).2⟩

/-- **Witness**: in a region containing every coarse cube, every nonpivot bond is deep. -/
theorem normalizerInnerLinks_of_forall_mem (r : ℕ) {Y : Region ι L N K M (k + 1)}
    (hY : ∀ q, q ∈ Y) :
    normalizerInnerLinks L N K M k r Y = univ.filter (· ∉ levelPivotLinks L N K k) := by
  ext b
  simp only [mem_normalizerInnerLinks, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun _ q _ ↦ hY q

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

variable (L N K M k) in
/-- **The local normalizer series** `f_b(Y; P)` (II-44-14, L38508–38514) of a coarse region `Y` at
a form `A` on the level-`k` bonds and the colours `κ` (`A = 𝖠_Y(P|_Y)`, the actual form of the
maximal tower over `Y`, L38438–38440): `normalizerDiagonal` at the centre `cN = c_N` of the
compression `A_{Y,N} = χ_{Y_N^-} A χ_{Y_N^-}ᵀ` to the deep bonds, at `b ∈ Y_N^-`; `0` at the other
bonds, which `E^N` does not read (`mem_normalizerInnerLinks`). -/
noncomputable def normalizerLocalSeries (r : ℕ) (cN : ℝ) (Y : Region ι L N K M (k + 1))
    (A : Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ)
    (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) : ℂ :=
  if h : b ∈ normalizerInnerLinks L N K M k r Y then
    normalizerDiagonal cN (A.submatrix (fun i : ↥(normalizerInnerLinks L N K M k r Y) × κ ↦
      (i.1.1, i.2)) (fun i : ↥(normalizerInnerLinks L N K M k r Y) × κ ↦ (i.1.1, i.2))) ⟨b, h⟩
  else 0

variable (L N K M k) in
/-- **The unnormalised normalizer term** `N^{un}(X, b; P)` (L38573–38577) at the clearance `r`,
the centre `cN = c_N`, the regional forms `A Y = 𝖠_Y(P|_Y)` and the pivot logarithms
`z c = z_c(P) = -Log det (L m_c(𝓜^k 𝐔))` (`pivotNormalizerTerm`): `-½ E^N(X; P, b)`,
`E^N = ∑_{S_N(b) ⊆ Y ⊆ X} (-1)^{#X - #Y} f_b(Y; P|_Y)` (II-44-16), when `b` is nonpivot and
`S_N(b) ⊆ X`; `z_c` when `b = b₀(c)` and `X = X(c)`, the coarse cubes of the end points of `c`
(`linkCubes` at level `k + 1`); `0` otherwise. The pivot case is a sum over `c`, with one term for
odd `L` and `k < K` (`normalizerUnnormalizedOn_levelPivotLink`). -/
noncomputable def normalizerUnnormalizedOn (r : ℕ) (cN : ℝ)
    (A : Region ι L N K M (k + 1) → Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ)
    (z : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι → ℂ)
    (X : Region ι L N K M (k + 1)) (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) : ℂ :=
  (if b ∉ levelPivotLinks L N K k ∧ normalizerNeighbourhood L N K M k r b ⊆ X then
      -(1 / 2) * normalizerDifference (fun Y ↦ normalizerLocalSeries L N K M k r cN Y (A Y) b)
        (normalizerNeighbourhood L N K M k r b) X
    else 0) +
    ∑ c, if b = levelPivotLink L N K k c ∧ X = linkCubes L N K M (k + 1) c then z c else 0

/-- At a nonpivot bond, `N^{un}(X, b) = -½ E^N(X, b)` if `S_N(b) ⊆ X` and `0` otherwise. -/
theorem normalizerUnnormalizedOn_of_notMem {r : ℕ} {cN : ℝ}
    {A : Region ι L N K M (k + 1) → Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ}
    {z : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι → ℂ}
    {X : Region ι L N K M (k + 1)} {b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι}
    (hb : b ∉ levelPivotLinks L N K k) :
    normalizerUnnormalizedOn L N K M k r cN A z X b =
      if normalizerNeighbourhood L N K M k r b ⊆ X then
        -(1 / 2) * normalizerDifference (fun Y ↦ normalizerLocalSeries L N K M k r cN Y (A Y) b)
          (normalizerNeighbourhood L N K M k r b) X
      else 0 := by
  have hs (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) :
      ¬(b = levelPivotLink L N K k c ∧ X = linkCubes L N K M (k + 1) c) := fun h ↦
    hb (h.1 ▸ mem_image_of_mem _ (mem_univ c))
  unfold normalizerUnnormalizedOn
  rw [Finset.sum_eq_zero fun c _ ↦ ite_eq_right (hs c), add_zero]
  by_cases hX : normalizerNeighbourhood L N K M k r b ⊆ X
  · rw [ite_eq_left ⟨hb, hX⟩, ite_eq_left hX]
  · rw [ite_eq_right fun h ↦ hX h.2, ite_eq_right hX]

/-- At the pivot of `c` (odd `L`, `k < K`), `N^{un}(X, b₀(c)) = z_c` if `X = X(c)` and `0`
otherwise. -/
theorem normalizerUnnormalizedOn_levelPivotLink (hL : Odd L) (hk : k < K) {r : ℕ} {cN : ℝ}
    {A : Region ι L N K M (k + 1) → Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
      (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ}
    {z : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι → ℂ}
    {X : Region ι L N K M (k + 1)} (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) :
    normalizerUnnormalizedOn L N K M k r cN A z X (levelPivotLink L N K k c) =
      if X = linkCubes L N K M (k + 1) c then z c else 0 := by
  have hmem : levelPivotLink L N K k c ∈ levelPivotLinks L N K k :=
    mem_image_of_mem _ (mem_univ c)
  unfold normalizerUnnormalizedOn
  rw [ite_eq_right fun h ↦ h.1 hmem, zero_add, Finset.sum_eq_single c]
  · simp
  · intro c' _ hne
    exact ite_eq_right fun h ↦ hne (levelPivotLink_injective hL hk h.1).symm
  · simp

end Clearance

/-! ### The pointed version and the domain -/

section Pointed

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L N K k : ℕ} [NeZero L] [NeZero N]

variable (L N K k) in
/-- **The tent pointing of bond terms** (II-44-21, L38457–38459): `∑_b h_z(b) F(b)` over the
positive level-`k` bonds, `h_z(b)` the tent of the level-`(k + 1)` site `z` at the midpoint of `b`
(YM3-D's `bondTent`, II-20-6). At `F b = N(X, b; P)` it is the pointed normalizer
`N^{(k+1)}(X, P, z)`. -/
noncomputable def tentPointed (F : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι → ℂ)
    (z : ι → ZMod (towerSize L N (K - (k + 1)))) : ℂ :=
  ∑ b, (bondTent L N K k z b : ℂ) * F b

/-- **The pointed terms sum to the bond terms** (the tents are a partition of unity at every bond,
II-20-13): `∑_z ∑_b h_z(b) F(b) = ∑_b F(b)`. -/
theorem sum_tentPointed (F : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι → ℂ) :
    ∑ z, tentPointed L N K k F z = ∑ b, F b := by
  simp only [tentPointed]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_bondTent, Complex.ofReal_one, one_mul]

end Pointed

/-! ### The bond terms and the pointed normalizer -/

section Bond

open scoped Matrix.Norms.L2Operator

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Fintype κ]
  [DecidableEq κ] {L N K M : ℕ} [NeZero L] [NeZero N]

variable (L N K) in
/-- **The pivot term of a pair** `z_c(P) = -Log det (L m_c(𝓜^k 𝐔))` (L38529–38531) at the step
`k → k + 1`: `pivotNormalizerTerm` at the level-`k` block field `𝓜^k 𝐔` of the configuration `𝐔`
of `P` (the complex iterate `complexLevelAverage`, read through `castLink`), read on the fine
torus of the step (`stepField`). The terms depend only on the pair (II-44-37); at the pair of a
triple this is the block field `stepBlockField` of `StepPotential` (by `rfl`). -/
noncomputable def pairPivotTerm (k : ℕ) (P : Pair ι n (BareSite ι L N K))
    (c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι) : ℂ :=
  pivotNormalizerTerm L (towerSize L N (K - (k + 1)))
    (stepField L N K k (complexLevelAverage L N (K - k) k fun l ↦ P.1 (castLink _ _ l))) c

variable (L N K M) in
/-- **The normalizer bond term** `N(X, b; P) = N^{un}(X, b; P) - N^{un}(X, b; P₀)` (II-44-18,
L38573–38579) at the step `k → k + 1`, `P₀ = (𝟏, 0)`: `normalizerUnnormalizedOn` at the clearance
`r = r_N`, the centre `cN = c_N`, the regional forms `A P Y = 𝖠_Y(P|_Y)` of the pair and the pivot
terms `pairPivotTerm`. The actual forms `𝖠_Y` (the fluctuation forms of the maximal towers over
the regions, eq:cv-form) are the owed input of the export `normalizerBond`. -/
noncomputable def normalizerBondOn (k r : ℕ) (cN : ℝ)
    (A : Pair ι n (BareSite ι L N K) → Region ι L N K M (k + 1) →
      Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
        (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ)
    (X : Region ι L N K M (k + 1)) (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι)
    (P : Pair ι n (BareSite ι L N K)) : ℂ :=
  normalizerUnnormalizedOn L N K M k r cN (A P) (pairPivotTerm L N K k P) X b -
    normalizerUnnormalizedOn L N K M k r cN (A (1, 0))
      (pairPivotTerm L N K k ((1, 0) : Pair ι n (BareSite ι L N K))) X b

/-- **The bond terms vanish at `P₀`** (II-44-37: "vanish at `P₀`"). -/
@[simp]
theorem normalizerBondOn_vacuum {k r : ℕ} {cN : ℝ}
    {A : Pair ι n (BareSite ι L N K) → Region ι L N K M (k + 1) →
      Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
        (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ}
    (X : Region ι L N K M (k + 1)) (b : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι) :
    normalizerBondOn L N K M k r cN A X b (1, 0) = 0 :=
  sub_self _

variable (L N K M) in
/-- **The pointed normalizer** `N^{(t)}(X, P, z) = ∑_b h_z(b) N(X, b; P)` (II-44-21, L38455–38459)
at every level `t`, as pointed terms: at `t = k + 1` the tent pointing `tentPointed` of the bond
terms `normalizerBondOn` of the step `k → k + 1` at the forms `A k`; `0` at `t = 0`. The coupling
slot of `PointedTerms` is not read: the normalizer is independent of the couplings (L42300–42307).
-/
noncomputable def normalizerPointedOn (r : ℕ) (cN : ℝ)
    (A : (k : ℕ) → Pair ι n (BareSite ι L N K) → Region ι L N K M (k + 1) →
      Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
        (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ) :
    Pointed ι n L N K M
  | 0, _, _, _, _ => 0
  | k + 1, X, z, _, P => tentPointed L N K k (fun b ↦ normalizerBondOn L N K M k r cN (A k) X b P) z

theorem normalizerPointedOn_succ {r : ℕ} {cN : ℝ}
    {A : (k : ℕ) → Pair ι n (BareSite ι L N K) → Region ι L N K M (k + 1) →
      Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
        (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ}
    (k : ℕ) (X : Region ι L N K M (k + 1)) (z : ι → ZMod (towerSize L N (K - (k + 1)))) (g : ℝ)
    (P : Pair ι n (BareSite ι L N K)) :
    normalizerPointedOn L N K M r cN A (k + 1) X z g P =
      tentPointed L N K k (fun b ↦ normalizerBondOn L N K M k r cN (A k) X b P) z :=
  rfl

/-- **The pointed normalizer sums to the bond terms** (partition of unity of the tents). -/
theorem sum_normalizerPointedOn {r : ℕ} {cN : ℝ}
    {A : (k : ℕ) → Pair ι n (BareSite ι L N K) → Region ι L N K M (k + 1) →
      Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
        (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ}
    (k : ℕ) (X : Region ι L N K M (k + 1)) (g : ℝ) (P : Pair ι n (BareSite ι L N K)) :
    ∑ z, normalizerPointedOn L N K M r cN A (k + 1) X z g P =
      ∑ b, normalizerBondOn L N K M k r cN (A k) X b P :=
  sum_tentPointed _

/-- **The pointed normalizer vanishes at `P₀`** (II-44-37). -/
theorem normalizerPointedOn_vacuum {r : ℕ} {cN : ℝ}
    {A : (k : ℕ) → Pair ι n (BareSite ι L N K) → Region ι L N K M (k + 1) →
      Matrix (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ)
        (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × κ) ℂ}
    (j : ℕ) (X : Region ι L N K M j) (z : ι → ZMod (towerSize L N (K - j))) (g : ℝ) :
    normalizerPointedOn L N K M r cN A j X z g (1, 0) = 0 := by
  cases j with
  | zero => rfl
  | succ k => simp [normalizerPointedOn_succ, tentPointed]

end Bond

section Domain

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **The domain of the normalizer** `𝒬^N(X) = 𝒬_t(X; α_N, a_N, a_N)` (II-44-10, L38427–38431) of
a coarse region `X` at the step `k → k + 1` (`t = k + 1`): YM3-D's simple domain `𝒬_t`
(`simpleDomain`, II-16-12) on the bare sites of the cubes of `X`, at the construction's box ratio
`𝔬`, cube-gauge constant `B^{(cg)}` and radii `α_N` (`normalizerCurvatureRadius`), `a_N`, `a_N`. -/
noncomputable def normalizerDomain (D : ConstructionData ι n) (N K k : ℕ)
    (X : Region ι D.L N K D.M (k + 1)) : Set (Triple ι n (BareSite ι D.L N K)) :=
  simpleDomain D D.boxRatio D.cubeGaugeBound N K (k + 1)
    (domainSites (towerSize D.L N K) D.M D.L (k + 1) X) D.normalizerCurvatureRadius
    D.normalizerRadius D.normalizerRadius

/-- **Witness**: the trivial triple lies in the normalizer's domain when `L`, `𝔬`, `B^{(cg)}` and
`a_N` are positive. -/
theorem trivialTriple_mem_normalizerDomain {D : ConstructionData ι n} {N K k : ℕ}
    (X : Region ι D.L N K D.M (k + 1)) (hL : 0 < D.L) (ho : 0 < D.boxRatio)
    (hB : 0 < D.cubeGaugeBound) (ha : 0 < D.normalizerRadius) :
    ((1, 0, 0) : Triple ι n (BareSite ι D.L N K)) ∈ normalizerDomain D N K k X :=
  trivialTriple_mem_simpleDomain hL ho hB (div_pos ha (lt_max_of_lt_left one_pos)) ha ha

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
/-- **The YM3 cube-gauge constants at an integer box ratio are Bałaban's** (Divergences R4-2;
II-16-12, L37155–37157, against CMP 109 (1.12)): if the box ratio is the parent's integer factor,
`𝔬 = cubeSide` (the `O(1)` of the side `O(1) L M`), and `𝔬 B^{(cg)} = cubeGauge` (the parent's
product `O(1) B`), then the side `⌊𝔬 L M L^j⌋` and the bound `𝔬 L M B^{(cg)} b₀` of the cube-gauge
clause of the simple domain `𝒬_j` (`simpleDomain`) are the parent's side `cubeSide · L M L^j` and
bound `cubeGauge · L M b₀` of `BalabanParameters.analyticityDomains`. The converse fails: YM3's
`𝔬` is real (II-87-15 requires only `𝔬 L³ ≥ 3`, L50525; II-94-64 treats `𝔬 L M < 24 / L`,
L52124), so the parent's pair is the integer case. -/
theorem simpleDomain_cubeGauge_eq_of_boxRatio_eq (D : ConstructionData ι n)
    (ho : D.boxRatio = D.cubeSide) (hB : D.boxRatio * D.cubeGaugeBound = D.cubeGauge) (j : ℕ)
    (b₀ : ℝ) :
    ⌊D.boxRatio * D.L * D.M * (D.L : ℝ) ^ j⌋₊ = D.cubeSide * D.L * D.L ^ D.m' * D.L ^ j ∧
      D.boxRatio * D.L * D.M * D.cubeGaugeBound * b₀ =
        D.cubeGauge * D.L * (D.L : ℝ) ^ D.m' * b₀ := by
  rw [D.M_eq]
  refine ⟨?_, ?_⟩
  · rw [ho]
    have e : (D.cubeSide : ℝ) * D.L * ((D.L ^ D.m' : ℕ) : ℝ) * (D.L : ℝ) ^ j =
        ((D.cubeSide * D.L * D.L ^ D.m' * D.L ^ j : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e, Nat.floor_natCast]
  · rw [← hB]
    push_cast
    ring

end Domain

end LatticeGauge.LargeField
