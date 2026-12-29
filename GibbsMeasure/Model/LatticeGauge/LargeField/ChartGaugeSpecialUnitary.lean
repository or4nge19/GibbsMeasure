/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeUnitary
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.SpecialUnitaryLog

/-!
# The levels of the formula CMP 98 (106) lie in `SU(n)`

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 98 (1985), 17, (105)–(107), PDF p. 33: the gauge transformation of (106) is
built from the logarithms of the relative contour variables, their mean (105) over a block, its
exponential and the ordered products (107). In the print the logarithms lie in the Lie algebra
`su(n)` and the gauge is `SU(n)`-valued by construction. Here the logarithm is the carrier's
local logarithm, and the membership in `SU(n)` of the levels (107) over a transport is proved
from the determinant: a relative contour variable `r ∈ SU(n)` with `exp (log r) = r` and
`n ‖log r‖ < 2π` has a traceless logarithm (`Matrix.trace_eq_zero_of_exp_mem_specialUnitaryGroup`,
`det (exp (i Y)) = exp (i tr Y)`), the mean (105) of traceless skew-Hermitian matrices is traceless
and skew-Hermitian, so its exponential lies in `SU(n)`
(`Matrix.exp_mem_specialUnitaryGroup_of_star_eq_neg`), and the bracket of (106) and the levels
(107) are products of elements of `SU(n)`.

**Carrier-side hypothesis, said first.** The smallness `n λₘ < 2π` of the bounds `λₘ` of the
logarithms (`hs`, `n` the rank) has no counterpart in the print, whose logarithms lie in `su(n)`
by construction; it is the hypothesis `hs` of `Matrix.trace_eq_zero_of_det_exp_eq_one` on every
level. Also carrier-side, as in `ChartGaugeUnitary`: a radius `δ` on which the local logarithm
inverts the exponential (the print has none).

**Weaker than the print, said first.** The whole torus; one bound per level; the level fields
`W₀`, `W` are arbitrary families of `G`-valued fields (the double-bar averages of CMP 98 (90)–(91)
and the axial gauge of a field are not composed here); the map `φ : G →* GL` is assumed to land in
`SU(n)`. No statement here has flatness as a hypothesis.

* Lemmas: `val_mem_of_recursion` (the recursion (107) stays in a submonoid),
  `trace_localLog_eq_zero_of_mem_specialUnitaryGroup`.
* Over a transport: `mem_specialUnitaryGroup_chartGaugeFactorOf` (the mean (105) is traceless,
  its exponential and the bracket of (106) lie in `SU(n)`),
  `mem_specialUnitaryGroup_and_norm_chartGaugeLevelOf_sub_one_le` (the levels (107)).
* At the averaged contour variable CMP 109 (0.11):
  `mem_specialUnitaryGroup_and_norm_chartGaugeLevelOf_contourLieMean_sub_one_le` (an application).
-/

@[expose] public section

open NormedSpace
open Complex (I)
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### Lemmas -/

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of a monoid. **The recursion of CMP 98 (107) stays in a submonoid**: if `P 0 = 1`,
`P (i + 1) x = t(x)⁻¹ (P i (b x) c(x)) t(x)`, the values of `t` and `t⁻¹` lie in a submonoid `S`
and those of `c` lie in `S` on the levels `i < K`, then on every level `i ≤ K` the values of `P i`
lie in `S`. -/
theorem val_mem_of_recursion {M : Type*} [Monoid M] (S : Submonoid M) {X : ℕ → Type*}
    (P : (i : ℕ) → X i → Mˣ) (b : (i : ℕ) → X (i + 1) → X i) (t c : (i : ℕ) → X (i + 1) → Mˣ)
    (K : ℕ) (h0 : ∀ x, P 0 x = 1)
    (hP : ∀ i x, P (i + 1) x = (t i x)⁻¹ * (P i (b i x) * c i x) * t i x)
    (ht : ∀ i x, ((t i x : Mˣ) : M) ∈ S ∧ (((t i x)⁻¹ : Mˣ) : M) ∈ S)
    (hc : ∀ i < K, ∀ x, ((c i x : Mˣ) : M) ∈ S) :
    ∀ i ≤ K, ∀ x, ((P i x : Mˣ) : M) ∈ S := by
  intro i
  induction i with
  | zero =>
    intro _ x
    rw [h0, Units.val_one]
    exact S.one_mem
  | succ i ih =>
    intro hi x
    rw [hP, Units.val_mul, Units.val_mul, Units.val_mul]
    exact S.mul_mem (S.mul_mem (ht i x).2 (S.mul_mem (ih (by omega) (b i x))
      (hc i (by omega) x))) (ht i x).1

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the matrix algebra (`L²` operator norm). **The local logarithm of a special unitary
matrix below `2π / n` is traceless**: if `r ∈ SU(n)`, `exp (log r) = r` and `n ‖log r‖ < 2π`,
then `tr (log r) = 0` (`Matrix.trace_eq_zero_of_exp_mem_specialUnitaryGroup` at `Y = −i log r`).
The bound `n ‖log r‖ < 2π` is the carrier-side hypothesis; the print takes its logarithms in
`su(n)`. -/
theorem trace_localLog_eq_zero_of_mem_specialUnitaryGroup {r : Matrix n n ℂ}
    (hr : r ∈ Matrix.specialUnitaryGroup n ℂ)
    (hexp : NormedSpace.exp (localLog ℂ (Matrix n n ℂ) r) = r)
    (hs : (Fintype.card n : ℝ) * ‖localLog ℂ (Matrix n n ℂ) r‖ < 2 * Real.pi) :
    (localLog ℂ (Matrix n n ℂ) r).trace = 0 := by
  have hIY : I • (-(I • localLog ℂ (Matrix n n ℂ) r)) = localLog ℂ (Matrix n n ℂ) r := by
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
  have hn : ‖-(I • localLog ℂ (Matrix n n ℂ) r)‖ = ‖localLog ℂ (Matrix n n ℂ) r‖ := by
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
  have hu : NormedSpace.exp (localLog ℂ (Matrix n n ℂ) r) ∈ Matrix.specialUnitaryGroup n ℂ := by
    rw [hexp]
    exact hr
  have h := Matrix.trace_eq_zero_of_exp_mem_specialUnitaryGroup
    (Y := -(I • localLog ℂ (Matrix n n ℂ) r)) (by rw [hIY]; exact hu) (by rw [hn]; exact hs)
  rw [Matrix.trace_neg, Matrix.trace_smul, neg_eq_zero, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left Complex.I_ne_zero

/-! ### Over a transport -/

section Block

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {G : Type*} [Group G] (L : ℕ) {M : ℕ}
  (φ : G →* (Matrix n n ℂ)ˣ)

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every pair of `G`-valued fields; the tier names its use. Carrier-side
hypothesis, said first: `n λ < 2π` (`hs`; the print has none), and a radius `δ` on which the local
logarithm inverts the exponential (the print has none). **The mean (105) over a transport is
traceless, and its exponential and the bracket of CMP 98 (106) lie in `SU(n)`** (CMP 98 PDF
p. 33): if `φ` lands in `SU(n)` and the relative contour variables `r = φ(T(V)(y) T(V₀)(y)⁻¹)` of
the sites `y` of the block of `x` have `exp (log r) = r` and `‖log r‖ ≤ λ < δ`, then
`tr (relativeLogAverageOf L φ T V₀ V x₁) = 0`, its exponential lies in `SU(n)`, and the bracket
`chartGaugeFactorOf L φ T V₀ V x` lies in `SU(n)`. -/
theorem mem_specialUnitaryGroup_chartGaugeFactorOf [NeZero L] [NeZero M] {lam : ℝ}
    (hs : (Fintype.card n : ℝ) * lam < 2 * Real.pi)
    (hφ : ∀ g, ((φ g : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ)
    {δ : ℝ} (hδ : ∀ y : Matrix n n ℂ, ‖y‖ < δ →
      localLog ℂ (Matrix n n ℂ) (NormedSpace.exp y) = y) (hlamδ : lam < δ)
    (T : (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → G) (x : ι → ZMod (L * M))
    (hexp : ∀ y, torusBlockIndex L M y = torusBlockIndex L M x →
      NormedSpace.exp (localLog ℂ (Matrix n n ℂ)
          ((φ (T V y * (T V₀ y)⁻¹) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) =
        ((φ (T V y * (T V₀ y)⁻¹) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
    (hlam : ∀ y, torusBlockIndex L M y = torusBlockIndex L M x →
      ‖localLog ℂ (Matrix n n ℂ) ((φ (T V y * (T V₀ y)⁻¹) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤
        lam) :
    (relativeLogAverageOf L φ T V₀ V (torusBlockIndex L M x)).trace = 0 ∧
      ((expUnit (relativeLogAverageOf L φ T V₀ V (torusBlockIndex L M x)) :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ ∧
      ((chartGaugeFactorOf L φ T V₀ V x : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
        Matrix.specialUnitaryGroup n ℂ := by
  have hφu : ∀ g, ((φ g : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) :=
    fun g ↦ Matrix.specialUnitaryGroup_le_unitaryGroup (hφ g)
  obtain ⟨ha, -⟩ := relativeLogAverageOf_mem_skewAdjoint_and_norm_le L φ hφu hδ hlamδ T V₀ V
    (torusBlockIndex L M x) hexp hlam
  have hsum : ∀ (s : Finset (ι → ℤ)) (f : (ι → ℤ) → Matrix n n ℂ),
      (∀ q ∈ s, (f q).trace = 0) → (∑ q ∈ s, f q).trace = 0 := fun s f h ↦ by
    rw [Matrix.trace_sum]
    exact Finset.sum_eq_zero h
  have hsmul : ∀ (c : ℝ) (Y : Matrix n n ℂ), Y.trace = 0 → (c • Y).trace = 0 := fun c Y h ↦ by
    rw [Matrix.trace_smul, h, smul_zero]
  have htr : (relativeLogAverageOf L φ T V₀ V (torusBlockIndex L M x)).trace = 0 := by
    rw [relativeLogAverageOf_eq_sum]
    refine hsum _ _ fun q hq ↦ ?_
    have hix := (torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M)
      (torusBlockIndex L M x) (mem_blockOffsets.1 hq)).1
    exact hsmul _ _ (trace_localLog_eq_zero_of_mem_specialUnitaryGroup (hφ _) (hexp _ hix)
      ((mul_le_mul_of_nonneg_left (hlam _ hix) (Nat.cast_nonneg _)).trans_lt hs))
  have hsk : star (relativeLogAverageOf L φ T V₀ V (torusBlockIndex L M x)) =
      -relativeLogAverageOf L φ T V₀ V (torusBlockIndex L M x) := skewAdjoint.mem_iff.1 ha
  have h1 := Matrix.exp_mem_specialUnitaryGroup_of_star_eq_neg hsk htr
  have h2 := Matrix.exp_mem_specialUnitaryGroup_of_star_eq_neg
    (X := -relativeLogAverageOf L φ T V₀ V (torusBlockIndex L M x)) (by rw [star_neg, hsk])
    (by rw [Matrix.trace_neg, htr, neg_zero])
  refine ⟨htr, ?_, ?_⟩
  · rw [coe_expUnit]
    exact h1
  · rw [chartGaugeFactorOf, Units.val_mul, coe_expUnit_inv]
    exact Submonoid.mul_mem _ h2 (hφ _)

end Block

section Tower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {G : Type*} [Group G] {L N : ℕ}
  (φ : G →* (Matrix n n ℂ)ˣ)
  (T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
  {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

RV157-g. CMP 98 (105)–(107) (PDF p. 33) print the formula and no statement of membership: the
print's logarithms are those of group elements near `1`. COMPILED here: under `φ` with values in
`SU(n)`, `exp (log r) = r`, `‖log r‖ ≤ λₘ < δ` and `n λₘ < 2π` for the relative contour variables
of the levels `m < K`, the levels `i ≤ K` of the formula lie in `SU(n)`; the norm bound is that of
`mem_unitary_and_norm_chartGaugeLevelOf_sub_one_le`, with one bound per level over all the sites in
the place of the maximum over a block of CMP 99a (1.70) (PDF p. 88). The hypothesis `n λₘ < 2π` has
no printed counterpart. The hypotheses are compiled to hold together at two data, both with
`n = 2`, the axial transport and site-independent fields: the unit background with two relative
contour variables that do not commute, and a constant background that is not central with the
relative contour variable compiled at one site of each block. No datum at the transport
`specialUnitaryContourLieMean`, and none at level fields that are averages of a configuration.
`T(·)(y, y) = 1` is not a hypothesis: the statement is about the formula (107), not about a family
of averages.

The statement holds at every family of `G`-valued level fields; the tier names its use.
Carrier-side hypothesis, said first: `n λₘ < 2π` on every level `m < K` (`hs`, `n` the rank), with
no counterpart in the print (its logarithms lie in `su(n)` by construction); also a radius `δ` on
which the local logarithm inverts the exponential (the print has none). Weaker than the print: the
whole torus; one bound per level; `W₀`, `W` are arbitrary families of level fields (the
double-bar averages of CMP 98 (90)–(91) are not composed here). **The levels (107) of the formula
CMP 98 (106) over a transport lie in `SU(n)` and within `2 Σ_{m<i} λₘ` of `1`** (CMP 98 PDF
p. 33; the bound is the second line of CMP 99a (1.70), PDF p. 88, in linear form): if `φ` lands in
`SU(n)` and on every level `m + 1 ≤ K` the relative contour variables `φ(T(W)(y) T(W₀)(y)⁻¹)` have
`exp (log r) = r` and `‖log r‖ ≤ λₘ < δ`, then on every level `i ≤ K` and at every site the value
of `chartGaugeLevelOf L N φ T W₀ W i` lies in `SU(n)`. The norm bound is
`mem_unitary_and_norm_chartGaugeLevelOf_sub_one_le`. -/
theorem mem_specialUnitaryGroup_and_norm_chartGaugeLevelOf_sub_one_le [NeZero L] [NeZero N]
    (K : ℕ) (lam : ℕ → ℝ) (hs : ∀ m < K, (Fintype.card n : ℝ) * lam m < 2 * Real.pi)
    (hφ : ∀ g, ((φ g : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ)
    {δ : ℝ} (hδ : ∀ y : Matrix n n ℂ, ‖y‖ < δ →
      localLog ℂ (Matrix n n ℂ) (NormedSpace.exp y) = y) (hlamδ : ∀ m < K, lam m < δ)
    (hexp : ∀ m < K, ∀ y : ι → ZMod (towerSize L N (m + 1)),
      NormedSpace.exp (localLog ℂ (Matrix n n ℂ) ((φ (T (towerSize L N m) (W (m + 1)) y *
          (T (towerSize L N m) (W₀ (m + 1)) y)⁻¹) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) =
        ((φ (T (towerSize L N m) (W (m + 1)) y * (T (towerSize L N m) (W₀ (m + 1)) y)⁻¹) :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
    (hlam : ∀ m < K, ∀ y : ι → ZMod (towerSize L N (m + 1)),
      ‖localLog ℂ (Matrix n n ℂ) ((φ (T (towerSize L N m) (W (m + 1)) y *
          (T (towerSize L N m) (W₀ (m + 1)) y)⁻¹) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ lam m) :
    ∀ i ≤ K, ∀ x : ι → ZMod (towerSize L N i),
      ((chartGaugeLevelOf L N φ T W₀ W i x : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
          Matrix.specialUnitaryGroup n ℂ ∧
        ‖((chartGaugeLevelOf L N φ T W₀ W i x : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
          2 * ∑ m ∈ Finset.range i, lam m := by
  have hφu : ∀ g, ((φ g : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) :=
    fun g ↦ Matrix.specialUnitaryGroup_le_unitaryGroup (hφ g)
  have hnorm := mem_unitary_and_norm_chartGaugeLevelOf_sub_one_le φ T hφu hδ K lam hlamδ hexp
    hlam
  have hinv : ∀ g, (((φ g)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
      Matrix.specialUnitaryGroup n ℂ := by
    intro g
    have h := hφ g⁻¹
    rw [map_inv] at h
    exact h
  have hmem := val_mem_of_recursion (Matrix.specialUnitaryGroup n ℂ)
    (X := fun i ↦ ι → ZMod (towerSize L N i)) (chartGaugeLevelOf L N φ T W₀ W)
    (fun i x ↦ torusBlockIndex L (towerSize L N i) x)
    (fun i x ↦ φ (T (towerSize L N i) (W₀ (i + 1)) x))
    (fun i x ↦ chartGaugeFactorOf L φ (T (towerSize L N i)) (W₀ (i + 1)) (W (i + 1)) x) K
    (fun _ ↦ rfl) (fun i x ↦ chartGaugeLevelOf_succ φ T i x)
    (fun i x ↦ ⟨hφ _, hinv _⟩)
    (fun m hm y ↦ (mem_specialUnitaryGroup_chartGaugeFactorOf L φ (hs m hm) hφ hδ (hlamδ m hm)
      (T (towerSize L N m)) (W₀ (m + 1)) (W (m + 1)) y (fun y' _ ↦ hexp m hm y')
      (fun y' _ ↦ hlam m hm y')).2.2)
  exact fun i hi x ↦ ⟨hmem i hi x, (hnorm i hi x).2⟩

end Tower

/-! ### At the averaged contour variable CMP 109 (0.11) -/

section Mean

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family of `SU(n)`-valued level fields; the tier names its use.
Carrier-side hypothesis, said first: `n λₘ < 2π` (`hs`; the print has none) and a radius `δ` on
which the local logarithm inverts the exponential (the print has none). An APPLICATION of
`mem_specialUnitaryGroup_and_norm_chartGaugeLevelOf_sub_one_le` at the transport (0.11); it has
no witness of its own (the witness of the general statement is at the axial transport). Weaker
than the print: `W₀`, `W` are arbitrary families of `SU(n)`-valued level fields (the (0.12)
averages are not composed here); the whole torus; one bound per level. **At the averaged contour
variable CMP 109 (0.11) the levels (107) of the formula CMP 98 (106) lie in `SU(n)`**: at
`G = SU(n)`, `φ = Unitary.toUnits ∘ toUnitary` and the transport
`T(U)(x) = specialUnitaryContourLieMean U x₁ (offset of x)` from the centre `x₁` of the block of
`x` (CMP 109 PDF p. 266), on every level `i ≤ K` and at every site. -/
theorem mem_specialUnitaryGroup_and_norm_chartGaugeLevelOf_contourLieMean_sub_one_le
    [NeZero L] [NeZero N]
    {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι →
      Matrix.specialUnitaryGroup n ℂ}
    (K : ℕ) (lam : ℕ → ℝ) (hs : ∀ m < K, (Fintype.card n : ℝ) * lam m < 2 * Real.pi)
    {δ : ℝ} (hδ : ∀ y : Matrix n n ℂ, ‖y‖ < δ →
      localLog ℂ (Matrix n n ℂ) (NormedSpace.exp y) = y) (hlamδ : ∀ m < K, lam m < δ)
    (hexp : ∀ m < K, ∀ y : ι → ZMod (towerSize L N (m + 1)),
      NormedSpace.exp (localLog ℂ (Matrix n n ℂ)
          ((specialUnitaryContourLieMean (W (m + 1))
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) y))
              (torusBlockOffset L (towerSize L N m) y) *
            (specialUnitaryContourLieMean (W₀ (m + 1))
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) y))
              (torusBlockOffset L (towerSize L N m) y))⁻¹ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)) =
        ((specialUnitaryContourLieMean (W (m + 1))
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) y))
              (torusBlockOffset L (towerSize L N m) y) *
            (specialUnitaryContourLieMean (W₀ (m + 1))
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) y))
              (torusBlockOffset L (towerSize L N m) y))⁻¹ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ))
    (hlam : ∀ m < K, ∀ y : ι → ZMod (towerSize L N (m + 1)),
      ‖localLog ℂ (Matrix n n ℂ)
          ((specialUnitaryContourLieMean (W (m + 1))
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) y))
              (torusBlockOffset L (towerSize L N m) y) *
            (specialUnitaryContourLieMean (W₀ (m + 1))
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) y))
              (torusBlockOffset L (towerSize L N m) y))⁻¹ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ ≤ lam m) :
    ∀ i ≤ K, ∀ x : ι → ZMod (towerSize L N i),
      ((chartGaugeLevelOf L N (Unitary.toUnits.comp Matrix.specialUnitaryGroup.toUnitary)
          (fun (M : ℕ) (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
              (x : ι → ZMod (L * M)) ↦
            specialUnitaryContourLieMean U (torusBlockCenter L M (torusBlockIndex L M x))
              (torusBlockOffset L M x)) W₀ W i x : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
          Matrix.specialUnitaryGroup n ℂ ∧
        ‖((chartGaugeLevelOf L N (Unitary.toUnits.comp Matrix.specialUnitaryGroup.toUnitary)
          (fun (M : ℕ) (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
              (x : ι → ZMod (L * M)) ↦
            specialUnitaryContourLieMean U (torusBlockCenter L M (torusBlockIndex L M x))
              (torusBlockOffset L M x)) W₀ W i x : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
          2 * ∑ m ∈ Finset.range i, lam m :=
  mem_specialUnitaryGroup_and_norm_chartGaugeLevelOf_sub_one_le _ _ K lam hs (fun g ↦ g.2) hδ
    hlamδ hexp hlam

end Mean

end LatticeGauge
