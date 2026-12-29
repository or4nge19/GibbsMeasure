/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SecondMoment
public import Mathlib.Analysis.Normed.Group.Tannery
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength
public import GibbsMeasure.Mathlib.Topology.Algebra.InfiniteSum.PiProd
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CubeWallGraph

/-!
# The coupling increment of a localised family of second variations

Fix a cube side `M ≥ 1`. The sites of `ℤ^ι` are partitioned into the cubes of side `M`; the cube
containing `z` has corner `⌊z / M⌋` (`cubeOf`). A localisation domain is a finite set `X` of
cubes, in units of `M`, connected through common walls (`CubeDomain`: connected in the cube wall
graph `SimpleGraph.cubeWallGraph ι ℤ`), and its linear size `d(X)` is Bałaban's tree length
(`latticeLinearSize`, the `treeLength` of `EuclideanSpace`, in units of the cube side).

A **localised family of second variations** (`LocalHessian`) assigns to a domain `X`, a base
point `z` and two bonds `x, y` a number `Q(X, z, x, y)`; in the application it is the second
derivative at `(U, J) = (1, 0)` of the localised term `E(X; (U, J), z)` of the regular part of a
renormalisation step, in the directions `𝔥 δ_x`, `𝔥 δ_y` of the linearised background map `𝔥`
(colour indices suppressed). From it:

* the **pointed kernel** `Π(x, y, ẑ) = ∑_{X ∋ ẑ} Q(X, ẑ, x, y)` (`pointedKernel`);
* the **Hessian kernel** `Π(x, y) = ∑_ẑ Π(x, y, ẑ)` (`hessianKernel`);
* the **coupling increment** `β = ∑_u Π((u, μ), (0, ν)) u_μ u_ν`, `μ ≠ ν` (`couplingIncrement`).

## Main results

* `summable_exp_neg_mul_latticeLinearSize`, `tsum_exp_neg_mul_latticeLinearSize_le`: the
  domain count `∑_{X ∋ n} e^{-κ d(X)} ≤ K_d` (`domainCountConst`) for
  `κ ≥ 3ᵈ (2 log 2d + 1)`, `d = #ι`, uniformly in `n`.
* **Existence.** For a family with `HessianDecay Q C κ m`,
  `|Q(X, z, x, y)| ≤ C e^{-κ d(X)} e^{-m (|x - z|₁ + |y - z|₁)}`, `κ ≥ 3ᵈ (2 log 2d + 1)`, `m > 0`:
  `HessianDecay.summable_pointedKernel`, `HessianDecay.summable_hessianKernel`,
  `HessianDecay.summable_couplingIncrement` (the three sums converge absolutely),
  `HessianDecay.abs_pointedKernel_le`, `HessianDecay.abs_hessianKernel_le`
  (`|Π(x, y)| ≤ C K_d S_{m/2} e^{-(m/2) |x - y|₁}`).
* **Continuity in the family** (research note RS20 §25.3, (23.17)–(23.18)): for families
  `Q_n → Q` pointwise with a common `HessianDecay` bound, `Q` has the same bound
  (`HessianDecay.of_tendsto`), the kernels converge (`tendsto_pointedKernel`,
  `tendsto_hessianKernel`), the weighted kernels converge in `ℓ¹`
  (`tendsto_tsum_abs_mul_hessianKernel_sub`) and so do the coupling increments
  (`tendsto_couplingIncrement`); the summand bound is `HessianDecay.abs_hessianKernel_mul_le`.
* **Linearity in the family**: `pointedKernel_add`, `hessianKernel_add`, `couplingIncrement_add`
  (for decaying families), `pointedKernel_smul`, `hessianKernel_smul`, `couplingIncrement_smul`;
  `HessianDecay.add`, `HessianDecay.smul`, `HessianDecay.mono`.

* **Decay from a Cauchy bound**: `HessianDecay.of_spread`: a bound
  `E e^{-κ d(X)} e^{-δ (d_x + d_y)}` in the distances of the bonds to the domain, with domains
  spreading at most linearly (`|x - z|₁ ≤ d_x + A d(X) + c` on the admissible pairs), gives
  `HessianDecay Q (E e^{2mc}) (κ/2) m` for `0 ≤ m ≤ δ`, `m A ≤ κ/4` (RS7 (5.2)–(5.8)).
* **The linear spread**: `oneNorm_sub_le_cubeDist`: on a wall-connected domain `X` containing the
  cube of `z`, `|x - z|₁ ≤ M cubeDist(x, X) + M d · d(X) + 3 M d`, from the tree-length bound
  `EuclideanSpace.ofReal_abs_sub_le_treeLength_add_one`; `HessianDecay.of_cubeDist`: the decay of a
  family supported on wall-connected domains from a Cauchy bound in the cube distances.

## Not formalised here

The Cauchy bound itself is what Cauchy's estimate gives from analyticity of the localised terms
on polydiscs with bound `E e^{-κ d(X)}` and exponential decay of `𝔥 δ_x` (RS7 `GN-WALK`). Not
formalised: that derivation; the families themselves (the Gaussian normaliser
`log Z^{(j-1)} - log Z^{(j-1)}(1)` read through the minimal configurations `U_j`, the
fluctuation integral built from the effective action, and their localised representation by the
random-walk expansion of the fluctuation covariance); the free-boundary response `𝔥` and its
decay; translation invariance of `Π(x, y)` (it is read here at `y = (0, ν)`); and the invariance of
the coefficient under reading a functional through a coarser minimal configuration.
-/

@[expose] public section

open Finset Real EuclideanSpace

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Domains and their linear size -/

/-- The localisation domains containing the cube `n`: the finite sets of cubes containing `n`
and connected through common walls. -/
abbrev CubeDomain (n : ι → ℤ) : Type _ :=
  {X : Finset (ι → ℤ) //
    n ∈ X ∧ ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected}

/-- The cube of side `M` containing the site `z`, by its corner `⌊z / M⌋` in units of `M`. -/
def cubeOf (M : ℕ) (z : ι → ℤ) : ι → ℤ := fun i ↦ z i / (M : ℤ)

/-- **Bałaban's linear size** `d(X)` of a finite set of cubes of `ℤ^ι`: the tree length of the
union of the cubes, in units of the cube side. -/
noncomputable def latticeLinearSize (X : Finset (ι → ℤ)) : ℝ :=
  (treeLength (⋃ n ∈ X, unitCube n) (unitCube '' (X : Set (ι → ℤ)))).toReal

omit [DecidableEq ι] in
theorem latticeLinearSize_nonneg (X : Finset (ι → ℤ)) : 0 ≤ latticeLinearSize X :=
  ENNReal.toReal_nonneg

/-- The domain-count constant `e^{3ᵈ (2 log 2d + 1)} / ((2d)² (e - 1))`, `d = #ι`. -/
noncomputable def domainCountConst (ι : Type*) [Fintype ι] : ℝ :=
  exp (3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1)) /
    ((2 * Fintype.card ι) ^ 2 * (exp 1 - 1))

omit [DecidableEq ι] in
theorem one_le_two_mul_card [Nonempty ι] : 1 ≤ 2 * Fintype.card ι := by
  have := Fintype.card_pos (α := ι)
  omega

/-- **The domain count is summable**: `∑_{X ∋ n} e^{-κ d(X)} < ∞` for `κ ≥ 3ᵈ (2 log 2d + 1)`. -/
theorem summable_exp_neg_mul_latticeLinearSize [Nonempty ι] (n : ι → ℤ) {κ : ℝ}
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ) :
    Summable fun X : CubeDomain n ↦ exp (-κ * latticeLinearSize (X : Finset (ι → ℤ))) :=
  SimpleGraph.summable_exp_neg_mul_of_card_le (G := SimpleGraph.cubeWallGraph ι ℤ)
    one_le_two_mul_card
    (fun v ↦ SimpleGraph.degree_addCayley_range_single_le v) n latticeLinearSize
    (c := 3 ^ Fintype.card ι) (fun X _ _ ↦ latticeLinearSize_nonneg X)
    (fun _ _ hX ↦ card_le_three_pow_mul_toReal_treeLength_add_one hX) (by push_cast; exact hκ)

/-- **The domain count** (CMP 109 (0.26)): `∑_{X ∋ n} e^{-κ d(X)} ≤ K_d` for
`κ ≥ 3ᵈ (2 log 2d + 1)`, uniformly in `n`. -/
theorem tsum_exp_neg_mul_latticeLinearSize_le [Nonempty ι] (n : ι → ℤ) {κ : ℝ}
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ) :
    ∑' X : CubeDomain n, exp (-κ * latticeLinearSize (X : Finset (ι → ℤ))) ≤
      domainCountConst ι := by
  have h := SimpleGraph.tsum_exp_neg_mul_le_of_card_le (G := SimpleGraph.cubeWallGraph ι ℤ)
    one_le_two_mul_card
    (fun v ↦ SimpleGraph.degree_addCayley_range_single_le v) n latticeLinearSize
    (c := 3 ^ Fintype.card ι) (fun X _ _ ↦ latticeLinearSize_nonneg X)
    (fun _ _ hX ↦ card_le_three_pow_mul_toReal_treeLength_add_one hX) (by push_cast; exact hκ)
  simpa only [domainCountConst, Nat.cast_mul, Nat.cast_ofNat] using h

omit [DecidableEq ι] in
theorem domainCountConst_nonneg [Nonempty ι] : 0 ≤ domainCountConst ι := by
  classical
  exact (tsum_nonneg fun _ ↦ (exp_pos _).le).trans
    (tsum_exp_neg_mul_latticeLinearSize_le (κ := 3 ^ Fintype.card ι *
      (2 * log (2 * Fintype.card ι) + 1)) (0 : ι → ℤ) le_rfl)

/-! ### The `ℓ¹` norm on `ℤ^ι` -/

/-- The `ℓ¹` norm `∑ᵢ |wᵢ|` of a vector of `ℤ^ι`. -/
noncomputable def oneNorm (w : ι → ℤ) : ℝ := ∑ i, |(w i : ℝ)|

omit [DecidableEq ι] in
theorem oneNorm_nonneg (w : ι → ℤ) : 0 ≤ oneNorm w :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

omit [DecidableEq ι] in
theorem abs_le_oneNorm (w : ι → ℤ) (i : ι) : |(w i : ℝ)| ≤ oneNorm w :=
  Finset.single_le_sum (f := fun i ↦ |(w i : ℝ)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)

omit [DecidableEq ι] in
theorem oneNorm_sub_le (x y z : ι → ℤ) : oneNorm (x - y) ≤ oneNorm (x - z) + oneNorm (y - z) := by
  rw [oneNorm, oneNorm, oneNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.sub_apply, Int.cast_sub]
  calc |(x i : ℝ) - y i| ≤ |(x i : ℝ) - z i| + |(z i : ℝ) - y i| := abs_sub_le _ _ _
    _ = |(x i : ℝ) - z i| + |(y i : ℝ) - z i| := by rw [abs_sub_comm (z i : ℝ)]

/-- `∑_{k ∈ ℤ} e^{-m |k|} < ∞` for `m > 0`. -/
theorem summable_exp_neg_mul_abs_int {m : ℝ} (hm : 0 < m) :
    Summable fun k : ℤ ↦ exp (-m * |(k : ℝ)|) := by
  have h := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.2 hm)
  refine Summable.of_nat_of_neg (h.congr fun n ↦ ?_) (h.congr fun n ↦ ?_)
  · simp only [Int.cast_natCast, Nat.abs_cast]
    ring_nf
  · simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    ring_nf

omit [DecidableEq ι] in
/-- `∑_{w ∈ ℤ^ι} e^{-m |w|₁} < ∞` for `m > 0`. -/
theorem summable_exp_neg_mul_oneNorm {m : ℝ} (hm : 0 < m) :
    Summable fun w : ι → ℤ ↦ exp (-m * oneNorm w) := by
  refine (summable_pi_prod (ι := ι) (summable_exp_neg_mul_abs_int hm)
    fun _ ↦ (exp_pos _).le).congr fun w ↦ ?_
  rw [oneNorm, Finset.mul_sum, Real.exp_sum]

/-- `t² e^{-(m/2) t} ≤ (64/m²) e^{-(m/4) t}` for `t ≥ 0`, `m > 0`. -/
theorem sq_mul_exp_neg_le {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    t ^ 2 * exp (-(m / 2) * t) ≤ 64 / m ^ 2 * exp (-(m / 4) * t) := by
  have h1 : m / 8 * t ≤ exp (m / 8 * t) := by linarith [add_one_le_exp (m / 8 * t)]
  have h2 : t ≤ 8 / m * exp (m / 8 * t) :=
    calc t = 8 / m * (m / 8 * t) := by field_simp
      _ ≤ 8 / m * exp (m / 8 * t) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : t ^ 2 ≤ 64 / m ^ 2 * exp (m / 4 * t) :=
    calc t ^ 2 ≤ (8 / m * exp (m / 8 * t)) ^ 2 := pow_le_pow_left₀ ht h2 2
      _ = 64 / m ^ 2 * exp (m / 4 * t) := by
          rw [mul_pow, sq (exp _), ← exp_add]
          congr 1
          · ring
          · ring_nf
  calc t ^ 2 * exp (-(m / 2) * t) ≤ 64 / m ^ 2 * exp (m / 4 * t) * exp (-(m / 2) * t) :=
        mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    _ = 64 / m ^ 2 * exp (-(m / 4) * t) := by
        rw [mul_assoc, ← exp_add]
        ring_nf

/-! ### The pointed kernel, the Hessian kernel and the coupling increment -/

/-- A **localised family of second variations**: a number `Q X z x y` for a domain `X`, a base
point `z` and two bonds `x, y` of `ℤ^ι`. -/
abbrev LocalHessian (ι : Type*) : Type _ :=
  Finset (ι → ℤ) → (ι → ℤ) → LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ

/-- **The pointed kernel** `Π(x, y, ẑ) = ∑_{X ∋ ẑ} Q(X, ẑ, x, y)`, the sum over the domains
containing the cube of `ẑ`. -/
noncomputable def pointedKernel (M : ℕ) (Q : LocalHessian ι) (x y : LatticeLink (ι → ℤ) ι)
    (z : ι → ℤ) : ℝ :=
  ∑' X : CubeDomain (cubeOf M z), Q X z x y

/-- **The Hessian kernel** `Π(x, y) = ∑_ẑ Π(x, y, ẑ)`. -/
noncomputable def hessianKernel (M : ℕ) (Q : LocalHessian ι) (x y : LatticeLink (ι → ℤ) ι) :
    ℝ :=
  ∑' z : ι → ℤ, pointedKernel M Q x y z

/-- **The coupling increment** `β = ∑_u Π((u, μ), (0, ν)) u_μ u_ν` of a localised family. -/
noncomputable def couplingIncrement (M : ℕ) (Q : LocalHessian ι) (μ ν : ι) : ℝ :=
  ∑' u : ι → ℤ, hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩ * ((u μ : ℝ) * (u ν : ℝ))

/-- **Decay of a localised family of second variations** with constant `C` and rates `κ`, in the
linear size of the domain, and `m`, in the `ℓ¹` distances of the two bonds from the base point:
`|Q(X, z, x, y)| ≤ C e^{-κ d(X)} e^{-m (|x - z|₁ + |y - z|₁)}`. -/
def HessianDecay (Q : LocalHessian ι) (C κ m : ℝ) : Prop :=
  ∀ X z x y, |Q X z x y| ≤ C * exp (-κ * latticeLinearSize X) *
    exp (-m * (oneNorm (x.site - z) + oneNorm (y.site - z)))

namespace HessianDecay

variable {Q Q' : LocalHessian ι} {C C' κ m : ℝ}

omit [DecidableEq ι] in
theorem nonneg [Nonempty ι] (h : HessianDecay Q C κ m) : 0 ≤ C := by
  set x : LatticeLink (ι → ℤ) ι := ⟨0, Classical.arbitrary ι⟩
  have h0 := (abs_nonneg _).trans (h ∅ 0 x x)
  by_contra hC
  have : C * exp (-κ * latticeLinearSize (∅ : Finset (ι → ℤ))) *
      exp (-m * (oneNorm (x.site - 0) + oneNorm (x.site - 0))) < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (not_le.1 hC) (exp_pos _)) (exp_pos _)
  linarith

omit [DecidableEq ι] in
theorem add (h : HessianDecay Q C κ m) (h' : HessianDecay Q' C' κ m) :
    HessianDecay (Q + Q') (C + C') κ m := fun X z x y ↦
  (abs_add_le _ _).trans ((add_le_add (h X z x y) (h' X z x y)).trans_eq (by ring))

omit [DecidableEq ι] in
theorem smul (h : HessianDecay Q C κ m) (c : ℝ) : HessianDecay (c • Q) (|c| * C) κ m :=
  fun X z x y ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((h X z x y).trans_eq (by ring)) (abs_nonneg _)

omit [DecidableEq ι] in
theorem mono (h : HessianDecay Q C κ m) {C₁ κ₁ m₁ : ℝ} (hC : C ≤ C₁) (hκ : κ₁ ≤ κ)
    (hm : m₁ ≤ m) (hC₀ : 0 ≤ C) : HessianDecay Q C₁ κ₁ m₁ := fun X z x y ↦ by
  refine (h X z x y).trans ?_
  have hd := latticeLinearSize_nonneg X
  have hn := add_nonneg (oneNorm_nonneg (x.site - z)) (oneNorm_nonneg (y.site - z))
  have hC₁ : 0 ≤ C₁ := hC₀.trans hC
  refine mul_le_mul (mul_le_mul hC (exp_le_exp.2 ?_) (exp_pos _).le hC₁)
    (exp_le_exp.2 ?_) (exp_pos _).le (mul_nonneg hC₁ (exp_pos _).le)
  · nlinarith [mul_nonneg (sub_nonneg.2 hκ) hd]
  · nlinarith [mul_nonneg (sub_nonneg.2 hm) hn]

omit [DecidableEq ι] in
/-- **Decay from a Cauchy bound and the spread of the domains** (RS7 (5.2)–(5.8)): if
`|Q(X, z, x, y)| ≤ E e^{-κ d(X)} e^{-δ (d_x + d_y)}` with the distances `d_x = dX x X ≥ 0` of the
bonds to the domain, `Q` vanishes unless `(X, z)` is admissible (`P X z`), and on admissible
pairs the domains spread at most linearly, `|x - z|₁ ≤ d_x + A d(X) + c`, then for `0 ≤ m ≤ δ`
with `m A ≤ κ/4`, `HessianDecay Q (E e^{2mc}) (κ/2) m`. -/
theorem of_spread {Q : LocalHessian ι} {E κ δ m A c : ℝ}
    (P : Finset (ι → ℤ) → (ι → ℤ) → Prop)
    (dX : LatticeLink (ι → ℤ) ι → Finset (ι → ℤ) → ℝ) (hdX : ∀ x X, 0 ≤ dX x X)
    (hE : 0 ≤ E) (hm : 0 ≤ m) (hmδ : m ≤ δ) (hmA : m * A ≤ κ / 4)
    (hQ : ∀ X z x y, |Q X z x y| ≤
      E * exp (-κ * latticeLinearSize X) * exp (-δ * (dX x X + dX y X)))
    (hsupp : ∀ X z x y, ¬ P X z → Q X z x y = 0)
    (hspread : ∀ (X : Finset (ι → ℤ)) z (x : LatticeLink (ι → ℤ) ι), P X z →
      oneNorm (x.site - z) ≤ dX x X + A * latticeLinearSize X + c) :
    HessianDecay Q (E * exp (2 * m * c)) (κ / 2) m := fun X z x y ↦ by
  by_cases hz : P X z
  · refine (hQ X z x y).trans ?_
    have hx := hspread X z x hz
    have hy := hspread X z y hz
    have hd := latticeLinearSize_nonneg X
    have key : -κ * latticeLinearSize X + -δ * (dX x X + dX y X) ≤
        2 * m * c + -(κ / 2) * latticeLinearSize X +
          -m * (oneNorm (x.site - z) + oneNorm (y.site - z)) := by
      have h1 : m * (oneNorm (x.site - z) + oneNorm (y.site - z)) ≤
          m * (dX x X + dX y X) + 2 * (m * A) * latticeLinearSize X + 2 * m * c := by
        nlinarith
      have h2 : m * (dX x X + dX y X) ≤ δ * (dX x X + dX y X) :=
        mul_le_mul_of_nonneg_right hmδ (add_nonneg (hdX x X) (hdX y X))
      have h3 : 2 * (m * A) * latticeLinearSize X ≤ κ / 2 * latticeLinearSize X := by
        nlinarith
      linarith
    calc E * exp (-κ * latticeLinearSize X) * exp (-δ * (dX x X + dX y X))
        = E * exp (-κ * latticeLinearSize X + -δ * (dX x X + dX y X)) := by
          rw [mul_assoc, ← exp_add]
      _ ≤ E * exp (2 * m * c + -(κ / 2) * latticeLinearSize X +
            -m * (oneNorm (x.site - z) + oneNorm (y.site - z))) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.2 key) hE
      _ = E * exp (2 * m * c) * exp (-(κ / 2) * latticeLinearSize X) *
            exp (-m * (oneNorm (x.site - z) + oneNorm (y.site - z))) := by
          rw [exp_add, exp_add]
          ring
  · rw [hsupp X z x y hz, abs_zero]
    positivity

variable [Nonempty ι] {M : ℕ}

theorem summable_abs (h : HessianDecay Q C κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ)
    (x y : LatticeLink (ι → ℤ) ι) (z : ι → ℤ) :
    Summable fun X : CubeDomain (cubeOf M z) ↦ |Q X z x y| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun _ ↦ h _ _ _ _)
    (((summable_exp_neg_mul_latticeLinearSize _ hκ).mul_left C).mul_right _)

/-- **The pointed kernel of a decaying family converges absolutely.** -/
theorem summable_pointedKernel (h : HessianDecay Q C κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ)
    (x y : LatticeLink (ι → ℤ) ι) (z : ι → ℤ) :
    Summable fun X : CubeDomain (cubeOf M z) ↦ Q X z x y :=
  (h.summable_abs hκ x y z).of_abs

/-- **Bound on the pointed kernel**: `|Π(x, y, z)| ≤ C K_d e^{-m (|x - z|₁ + |y - z|₁)}`. -/
theorem abs_pointedKernel_le (h : HessianDecay Q C κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ)
    (x y : LatticeLink (ι → ℤ) ι) (z : ι → ℤ) :
    |pointedKernel M Q x y z| ≤
      C * domainCountConst ι * exp (-m * (oneNorm (x.site - z) + oneNorm (y.site - z))) := by
  have hs := h.summable_abs (M := M) hκ x y z
  have hsum := summable_exp_neg_mul_latticeLinearSize (cubeOf M z) hκ
  calc |pointedKernel M Q x y z|
      ≤ ∑' X : CubeDomain (cubeOf M z), |Q X z x y| := by
        change |∑' X : CubeDomain (cubeOf M z), Q X z x y| ≤ _
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
          (f := fun X : CubeDomain (cubeOf M z) ↦ Q X z x y)
          (by simpa only [Real.norm_eq_abs] using hs)
    _ ≤ ∑' X : CubeDomain (cubeOf M z), C * exp (-κ * latticeLinearSize (X : Finset (ι → ℤ))) *
          exp (-m * (oneNorm (x.site - z) + oneNorm (y.site - z))) :=
        hs.tsum_le_tsum (fun X ↦ h _ _ _ _) ((hsum.mul_left C).mul_right _)
    _ = C * (∑' X : CubeDomain (cubeOf M z),
          exp (-κ * latticeLinearSize (X : Finset (ι → ℤ)))) *
          exp (-m * (oneNorm (x.site - z) + oneNorm (y.site - z))) := by
        rw [tsum_mul_right, tsum_mul_left]
    _ ≤ _ := by
        gcongr
        · exact h.nonneg
        · exact tsum_exp_neg_mul_latticeLinearSize_le _ hκ

theorem abs_pointedKernel_le' (h : HessianDecay Q C κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ) (hm : 0 ≤ m)
    (x y : LatticeLink (ι → ℤ) ι) (z : ι → ℤ) :
    |pointedKernel M Q x y z| ≤ C * domainCountConst ι *
      (exp (-(m / 2) * oneNorm (x.site - y.site)) * exp (-(m / 2) * oneNorm (x.site - z))) := by
  refine (h.abs_pointedKernel_le hκ x y z).trans ?_
  have hCK : 0 ≤ C * domainCountConst ι := mul_nonneg h.nonneg domainCountConst_nonneg
  refine mul_le_mul_of_nonneg_left ?_ hCK
  rw [← exp_add]
  refine exp_le_exp.2 ?_
  have htri := oneNorm_sub_le x.site y.site z
  have hy := oneNorm_nonneg (y.site - z)
  nlinarith

/-- **The Hessian kernel of a decaying family converges absolutely.** -/
theorem summable_hessianKernel (h : HessianDecay Q C κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ) (hm : 0 < m)
    (x y : LatticeLink (ι → ℤ) ι) : Summable fun z ↦ pointedKernel M Q x y z := by
  have hs : Summable fun z : ι → ℤ ↦ exp (-(m / 2) * oneNorm (x.site - z)) :=
    (Equiv.subLeft x.site).summable_iff.2 (summable_exp_neg_mul_oneNorm (by linarith))
  refine Summable.of_norm_bounded ((hs.mul_left (exp (-(m / 2) *
    oneNorm (x.site - y.site)))).mul_left (C * domainCountConst ι)) fun z ↦ ?_
  rw [Real.norm_eq_abs]
  exact h.abs_pointedKernel_le' hκ hm.le x y z

/-- **Decay of the Hessian kernel**: `|Π(x, y)| ≤ C K_d S e^{-(m/2) |x - y|₁}`, with
`S = ∑_w e^{-(m/2) |w|₁}`. -/
theorem abs_hessianKernel_le (h : HessianDecay Q C κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ) (hm : 0 < m)
    (x y : LatticeLink (ι → ℤ) ι) :
    |hessianKernel M Q x y| ≤ C * domainCountConst ι *
      (∑' w : ι → ℤ, exp (-(m / 2) * oneNorm w)) *
      exp (-(m / 2) * oneNorm (x.site - y.site)) := by
  have hs : Summable fun z : ι → ℤ ↦ exp (-(m / 2) * oneNorm (x.site - z)) :=
    (Equiv.subLeft x.site).summable_iff.2 (summable_exp_neg_mul_oneNorm (by linarith))
  have hb : Summable fun z : ι → ℤ ↦ C * domainCountConst ι *
      (exp (-(m / 2) * oneNorm (x.site - y.site)) * exp (-(m / 2) * oneNorm (x.site - z))) :=
    (hs.mul_left _).mul_left _
  have habs := (h.summable_hessianKernel (M := M) hκ hm x y).abs
  calc |hessianKernel M Q x y| ≤ ∑' z, |pointedKernel M Q x y z| := by
        change |∑' z : ι → ℤ, pointedKernel M Q x y z| ≤ _
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
          (f := fun z ↦ pointedKernel M Q x y z) (by simpa only [Real.norm_eq_abs] using habs)
    _ ≤ ∑' z : ι → ℤ, C * domainCountConst ι *
          (exp (-(m / 2) * oneNorm (x.site - y.site)) * exp (-(m / 2) * oneNorm (x.site - z))) :=
        habs.tsum_le_tsum (fun z ↦ h.abs_pointedKernel_le' hκ hm.le x y z) hb
    _ = C * domainCountConst ι * (exp (-(m / 2) * oneNorm (x.site - y.site)) *
          ∑' z : ι → ℤ, exp (-(m / 2) * oneNorm (x.site - z))) := by
        rw [tsum_mul_left, tsum_mul_left]
    _ = _ := by
        have he : ∑' z : ι → ℤ, exp (-(m / 2) * oneNorm (x.site - z)) =
            ∑' w : ι → ℤ, exp (-(m / 2) * oneNorm w) :=
          (Equiv.subLeft x.site).tsum_eq fun w ↦ exp (-(m / 2) * oneNorm w)
        rw [he]
        ring

/-- **The summand of the coupling increment is dominated**:
`|Π((u, μ), (0, ν)) u_μ u_ν| ≤ C K_d S_{m/2} (64/m²) e^{-(m/4) |u|₁}`. -/
theorem abs_hessianKernel_mul_le (h : HessianDecay Q C κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ) (hm : 0 < m)
    (μ ν : ι) (u : ι → ℤ) :
    |hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩ * ((u μ : ℝ) * (u ν : ℝ))| ≤
      C * domainCountConst ι * (∑' w : ι → ℤ, exp (-(m / 2) * oneNorm w)) *
        (64 / m ^ 2 * exp (-(m / 4) * oneNorm u)) := by
  set A : ℝ := C * domainCountConst ι * (∑' w : ι → ℤ, exp (-(m / 2) * oneNorm w)) with hA
  have hA₀ : 0 ≤ A := mul_nonneg (mul_nonneg h.nonneg domainCountConst_nonneg)
    (tsum_nonneg fun _ ↦ (exp_pos _).le)
  have hK := h.abs_hessianKernel_le (M := M) hκ hm ⟨u, μ⟩ ⟨0, ν⟩
  simp only [sub_zero] at hK
  have hu : |(u μ : ℝ) * (u ν : ℝ)| ≤ oneNorm u ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul (abs_le_oneNorm u μ) (abs_le_oneNorm u ν) (abs_nonneg _)
      (oneNorm_nonneg u)
  rw [abs_mul]
  calc |hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩| * |(u μ : ℝ) * (u ν : ℝ)|
      ≤ A * exp (-(m / 2) * oneNorm u) * oneNorm u ^ 2 :=
        mul_le_mul hK hu (abs_nonneg _) (mul_nonneg hA₀ (exp_pos _).le)
    _ = A * (oneNorm u ^ 2 * exp (-(m / 2) * oneNorm u)) := by ring
    _ ≤ A * (64 / m ^ 2 * exp (-(m / 4) * oneNorm u)) :=
        mul_le_mul_of_nonneg_left (sq_mul_exp_neg_le hm (oneNorm_nonneg u)) hA₀

/-- **Existence of the coupling increment of a decaying family**: the sum
`∑_u Π((u, μ), (0, ν)) u_μ u_ν` converges absolutely. -/
theorem summable_couplingIncrement (h : HessianDecay Q C κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ) (hm : 0 < m)
    (μ ν : ι) :
    Summable fun u : ι → ℤ ↦ hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩ * ((u μ : ℝ) * (u ν : ℝ)) :=
  Summable.of_norm_bounded (((summable_exp_neg_mul_oneNorm (ι := ι)
    (m := m / 4) (by linarith)).mul_left (64 / m ^ 2)).mul_left _) fun u ↦ by
    rw [Real.norm_eq_abs]
    exact h.abs_hessianKernel_mul_le hκ hm μ ν u

end HessianDecay

/-! ### Linearity in the family -/

section Linear

variable {M : ℕ}

omit [Fintype ι] in
theorem pointedKernel_smul (Q : LocalHessian ι) (c : ℝ) (x y : LatticeLink (ι → ℤ) ι)
    (z : ι → ℤ) : pointedKernel M (c • Q) x y z = c * pointedKernel M Q x y z :=
  tsum_mul_left

omit [Fintype ι] in
theorem hessianKernel_smul (Q : LocalHessian ι) (c : ℝ) (x y : LatticeLink (ι → ℤ) ι) :
    hessianKernel M (c • Q) x y = c * hessianKernel M Q x y := by
  simp only [hessianKernel, pointedKernel_smul]
  exact tsum_mul_left

omit [Fintype ι] in
theorem couplingIncrement_smul (Q : LocalHessian ι) (c : ℝ) (μ ν : ι) :
    couplingIncrement M (c • Q) μ ν = c * couplingIncrement M Q μ ν := by
  simp only [couplingIncrement, hessianKernel_smul, mul_assoc]
  exact tsum_mul_left

variable [Nonempty ι] {Q Q' : LocalHessian ι} {C C' κ m : ℝ}

theorem pointedKernel_add (h : HessianDecay Q C κ m) (h' : HessianDecay Q' C' κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ)
    (x y : LatticeLink (ι → ℤ) ι) (z : ι → ℤ) :
    pointedKernel M (Q + Q') x y z = pointedKernel M Q x y z + pointedKernel M Q' x y z :=
  (h.summable_pointedKernel hκ x y z).tsum_add (h'.summable_pointedKernel hκ x y z)

theorem hessianKernel_add (h : HessianDecay Q C κ m) (h' : HessianDecay Q' C' κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ) (hm : 0 < m)
    (x y : LatticeLink (ι → ℤ) ι) :
    hessianKernel M (Q + Q') x y = hessianKernel M Q x y + hessianKernel M Q' x y := by
  simp only [hessianKernel, pointedKernel_add h h' hκ]
  exact (h.summable_hessianKernel hκ hm x y).tsum_add (h'.summable_hessianKernel hκ hm x y)

/-- **The coupling increment is linear in the family** (the splitting of a family into
sub-families splits the increment). -/
theorem couplingIncrement_add (h : HessianDecay Q C κ m) (h' : HessianDecay Q' C' κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ) (hm : 0 < m)
    (μ ν : ι) :
    couplingIncrement M (Q + Q') μ ν = couplingIncrement M Q μ ν + couplingIncrement M Q' μ ν := by
  simp only [couplingIncrement, hessianKernel_add h h' hκ hm, add_mul]
  exact (h.summable_couplingIncrement hκ hm μ ν).tsum_add
    (h'.summable_couplingIncrement hκ hm μ ν)

end Linear

/-! ### The linear spread of the domains -/

section Spread

/-- **The distance of a bond to a domain**, in units of the cube side: `min_{n ∈ X} |⌊x/M⌋ - n|₁`
(`0` for the empty domain). -/
noncomputable def cubeDist (M : ℕ) (x : LatticeLink (ι → ℤ) ι) (X : Finset (ι → ℤ)) : ℝ :=
  sInf ((fun n ↦ oneNorm (cubeOf M x.site - n)) '' (X : Set (ι → ℤ)))

omit [DecidableEq ι] in
theorem cubeDist_nonneg (M : ℕ) (x : LatticeLink (ι → ℤ) ι) (X : Finset (ι → ℤ)) :
    0 ≤ cubeDist M x X :=
  Real.sInf_nonneg fun _ ⟨_, _, hn⟩ ↦ hn ▸ oneNorm_nonneg _

omit [DecidableEq ι] in
theorem exists_mem_cubeDist_eq (M : ℕ) (x : LatticeLink (ι → ℤ) ι) {X : Finset (ι → ℤ)}
    (hX : X.Nonempty) : ∃ n ∈ X, cubeDist M x X = oneNorm (cubeOf M x.site - n) := by
  obtain ⟨n, hn, hmin⟩ := X.exists_min_image (fun n ↦ oneNorm (cubeOf M x.site - n)) hX
  exact ⟨n, hn, IsLeast.csInf_eq ⟨⟨n, hn, rfl⟩, fun _ ⟨n', hn', e⟩ ↦ e ▸ hmin n' hn'⟩⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A site lies within `M` of the corner of its cube in every coordinate. -/
theorem abs_sub_mul_cubeOf_le {M : ℕ} (hM : 0 < M) (z : ι → ℤ) (i : ι) :
    |(z i : ℝ) - M * (cubeOf M z i : ℤ)| ≤ M := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h1 := Int.emod_nonneg (z i) hM'.ne'
  have h2 := Int.emod_lt_of_pos (z i) hM'
  have e : (z i : ℝ) - M * (cubeOf M z i : ℤ) = ((z i % (M : ℤ) : ℤ) : ℝ) := by
    simp only [cubeOf]
    rw [Int.emod_def]
    push_cast
    ring
  rw [e, abs_of_nonneg (by exact_mod_cast h1)]
  exact_mod_cast h2.le

/-- **The linear spread of a wall-connected domain** (RS7 (5.3)): for the cube of `z` in a
wall-connected domain `X` and any bond `x`,
`|x - z|₁ ≤ M cubeDist(x, X) + M d · d(X) + 3 M d`, `d = card ι`: the corners of two cubes of `X`
differ by at most `d(X) + 1` in every coordinate. -/
theorem oneNorm_sub_le_cubeDist {M : ℕ} (hM : 0 < M) {X : Finset (ι → ℤ)}
    (hX : ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected) {z : ι → ℤ}
    (hz : cubeOf M z ∈ X) (x : LatticeLink (ι → ℤ) ι) :
    oneNorm (x.site - z) ≤ M * cubeDist M x X + (M * Fintype.card ι) * latticeLinearSize X +
      3 * M * Fintype.card ι := by
  obtain ⟨n, hn, hd⟩ := exists_mem_cubeDist_eq M x ⟨_, hz⟩
  have htop : treeLength (⋃ n ∈ X, unitCube n) (unitCube '' X) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
      (le_self_add.trans (treeLength_add_one_le_card hX))
  have hsp (i : ι) : |(n i : ℝ) - cubeOf M z i| ≤ latticeLinearSize X + 1 := by
    have h := ofReal_abs_sub_le_treeLength_add_one (⋃ n ∈ X, unitCube n) hn hz i
    rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact h
  set m₀ := cubeOf M x.site
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hi (i : ι) : |(x.site i : ℝ) - z i| ≤ M * |(m₀ i : ℝ) - n i| +
      (M * (latticeLinearSize X + 1) + 2 * M) := by
    have a := abs_sub_mul_cubeOf_le hM x.site i
    have b := abs_sub_mul_cubeOf_le hM z i
    have c := hsp i
    calc |(x.site i : ℝ) - z i| = |((x.site i : ℝ) - M * (m₀ i : ℤ)) + M * ((m₀ i : ℝ) - n i) +
          M * ((n i : ℝ) - cubeOf M z i) - ((z i : ℝ) - M * (cubeOf M z i : ℤ))| := by ring_nf
      _ ≤ |(x.site i : ℝ) - M * (m₀ i : ℤ)| + |(M : ℝ) * ((m₀ i : ℝ) - n i)| +
          |(M : ℝ) * ((n i : ℝ) - cubeOf M z i)| + |(z i : ℝ) - M * (cubeOf M z i : ℤ)| := by
          refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
            (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
      _ ≤ M + M * |(m₀ i : ℝ) - n i| + M * (latticeLinearSize X + 1) + M := by
          rw [abs_mul, abs_mul, abs_of_pos hMr]
          gcongr
      _ = M * |(m₀ i : ℝ) - n i| + (M * (latticeLinearSize X + 1) + 2 * M) := by ring
  calc oneNorm (x.site - z) = ∑ i, |(x.site i : ℝ) - z i| := by
        simp only [oneNorm, Pi.sub_apply, Int.cast_sub]
    _ ≤ ∑ i, (M * |(m₀ i : ℝ) - n i| + (M * (latticeLinearSize X + 1) + 2 * M)) :=
        Finset.sum_le_sum fun i _ ↦ hi i
    _ = M * oneNorm (m₀ - n) + Fintype.card ι * (M * (latticeLinearSize X + 1) + 2 * M) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        simp only [oneNorm, Pi.sub_apply, Int.cast_sub]
    _ = M * cubeDist M x X + (M * Fintype.card ι) * latticeLinearSize X +
          3 * M * Fintype.card ι := by
        rw [hd]
        ring

namespace HessianDecay

/-- **Decay of a localised family from a Cauchy bound in the cube distances** (RS7 (5.2)–(5.8)):
if `Q` vanishes off the wall-connected domains containing the cube of `z` and
`|Q(X, z, x, y)| ≤ E e^{-κ d(X)} e^{-δ (cubeDist(x, X) + cubeDist(y, X))}`, then for
`0 ≤ m ≤ δ/M` with `m M d ≤ κ/4`, `HessianDecay Q (E e^{6 m M d}) (κ/2) m`, `d = card ι`. -/
theorem of_cubeDist {M : ℕ} (hM : 0 < M) {Q : LocalHessian ι} {E κ δ m : ℝ} (hE : 0 ≤ E)
    (hm : 0 ≤ m) (hmδ : m ≤ δ / M) (hmA : m * (M * Fintype.card ι) ≤ κ / 4)
    (hQ : ∀ X z x y, |Q X z x y| ≤ E * exp (-κ * latticeLinearSize X) *
      exp (-δ * (cubeDist M x X + cubeDist M y X)))
    (hsupp : ∀ (X : Finset (ι → ℤ)) z x y, ¬ (cubeOf M z ∈ X ∧
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected) →
        Q X z x y = 0) :
    HessianDecay Q (E * exp (2 * m * (3 * M * Fintype.card ι))) (κ / 2) m := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  refine of_spread (fun X z ↦ cubeOf M z ∈ X ∧
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected)
    (fun x X ↦ M * cubeDist M x X) (fun x X ↦ mul_nonneg hMr.le (cubeDist_nonneg M x X)) hE hm
    hmδ hmA (fun X z x y ↦ (hQ X z x y).trans_eq ?_) hsupp
    fun X z x hP ↦ oneNorm_sub_le_cubeDist hM hP.2 hP.1 x
  congr 2
  field_simp

end HessianDecay

end Spread

/-! ### Continuity in the family -/

section Limit

open Filter Topology

variable [Nonempty ι] {M : ℕ} {α : Type*} {l : Filter α} {Qn : α → LocalHessian ι}
  {Q : LocalHessian ι} {C κ m : ℝ}

omit [DecidableEq ι] [Nonempty ι] in
/-- **A pointwise limit of uniformly decaying families decays** with the same constants (research
note RS20 (23.17)). -/
theorem HessianDecay.of_tendsto [l.NeBot] (h : ∀ n, HessianDecay (Qn n) C κ m)
    (hQ : ∀ X z x y, Tendsto (fun n ↦ Qn n X z x y) l (𝓝 (Q X z x y))) :
    HessianDecay Q C κ m := fun X z x y ↦
  le_of_tendsto (hQ X z x y).abs (Eventually.of_forall fun n ↦ h n X z x y)

/-- **The pointed kernels converge** along a pointwise convergent, uniformly decaying sequence of
families. -/
theorem tendsto_pointedKernel (h : ∀ n, HessianDecay (Qn n) C κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ)
    (hQ : ∀ X z x y, Tendsto (fun n ↦ Qn n X z x y) l (𝓝 (Q X z x y)))
    (x y : LatticeLink (ι → ℤ) ι) (z : ι → ℤ) :
    Tendsto (fun n ↦ pointedKernel M (Qn n) x y z) l (𝓝 (pointedKernel M Q x y z)) :=
  tendsto_tsum_of_dominated_convergence
    (((summable_exp_neg_mul_latticeLinearSize (cubeOf M z) hκ).mul_left C).mul_right
      (exp (-m * (oneNorm (x.site - z) + oneNorm (y.site - z)))))
    (fun X ↦ hQ X z x y) (Eventually.of_forall fun n X ↦ by
      rw [Real.norm_eq_abs]
      exact h n _ _ _ _)

/-- **The Hessian kernels converge** (research note RS20 §25.3). -/
theorem tendsto_hessianKernel (h : ∀ n, HessianDecay (Qn n) C κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ) (hm : 0 < m)
    (hQ : ∀ X z x y, Tendsto (fun n ↦ Qn n X z x y) l (𝓝 (Q X z x y)))
    (x y : LatticeLink (ι → ℤ) ι) :
    Tendsto (fun n ↦ hessianKernel M (Qn n) x y) l (𝓝 (hessianKernel M Q x y)) := by
  have hs : Summable fun z : ι → ℤ ↦ exp (-(m / 2) * oneNorm (x.site - z)) :=
    (Equiv.subLeft x.site).summable_iff.2 (summable_exp_neg_mul_oneNorm (by linarith))
  exact tendsto_tsum_of_dominated_convergence
    ((hs.mul_left (exp (-(m / 2) * oneNorm (x.site - y.site)))).mul_left
      (C * domainCountConst ι))
    (fun z ↦ tendsto_pointedKernel h hκ hQ x y z) (Eventually.of_forall fun n z ↦ by
      rw [Real.norm_eq_abs]
      exact (h n).abs_pointedKernel_le' hκ hm.le x y z)

/-- **The weighted kernels converge in `ℓ¹`** (research note RS20 (23.18)):
`∑_u |u_μ u_ν| |Π_n((u, μ), (0, ν)) - Π((u, μ), (0, ν))| → 0`. -/
theorem tendsto_tsum_abs_mul_hessianKernel_sub (h : ∀ n, HessianDecay (Qn n) C κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ) (hm : 0 < m)
    (hQ : ∀ X z x y, Tendsto (fun n ↦ Qn n X z x y) l (𝓝 (Q X z x y))) (μ ν : ι) :
    Tendsto (fun n ↦ ∑' u : ι → ℤ, |(u μ : ℝ) * (u ν : ℝ)| *
      |hessianKernel M (Qn n) ⟨u, μ⟩ ⟨0, ν⟩ - hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩|) l (𝓝 0) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hQd : HessianDecay Q C κ m := HessianDecay.of_tendsto h hQ
  set A : ℝ := C * domainCountConst ι * (∑' w : ι → ℤ, exp (-(m / 2) * oneNorm w))
  have hsum := ((summable_exp_neg_mul_oneNorm (ι := ι) (m := m / 4) (by linarith)).mul_left
    (64 / m ^ 2)).mul_left (2 * A)
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := l) (g := fun _ : ι → ℤ ↦ (0 : ℝ))
    (f := fun n u ↦ |(u μ : ℝ) * (u ν : ℝ)| *
      |hessianKernel M (Qn n) ⟨u, μ⟩ ⟨0, ν⟩ - hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩|) hsum
    (fun u ↦ by
      have := ((tendsto_hessianKernel (M := M) h hκ hm hQ ⟨u, μ⟩ ⟨0, ν⟩).sub_const
        (hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩)).abs.const_mul |(u μ : ℝ) * (u ν : ℝ)|
      simpa using this)
    (Eventually.of_forall fun n u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h₁ := (h n).abs_hessianKernel_mul_le (M := M) hκ hm μ ν u
      have h₂ := hQd.abs_hessianKernel_mul_le (M := M) hκ hm μ ν u
      rw [abs_mul] at h₁ h₂
      calc |(u μ : ℝ) * (u ν : ℝ)| *
            |hessianKernel M (Qn n) ⟨u, μ⟩ ⟨0, ν⟩ - hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩|
          ≤ |(u μ : ℝ) * (u ν : ℝ)| * (|hessianKernel M (Qn n) ⟨u, μ⟩ ⟨0, ν⟩| +
              |hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
        _ ≤ 2 * A * (64 / m ^ 2 * exp (-(m / 4) * oneNorm u)) := by linarith)
  simpa using key

/-- **The coupling increments converge** along a pointwise convergent, uniformly decaying
sequence of families (research note RS20 §25.3, from (23.17)). -/
theorem tendsto_couplingIncrement (h : ∀ n, HessianDecay (Qn n) C κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * log (2 * Fintype.card ι) + 1) ≤ κ) (hm : 0 < m)
    (hQ : ∀ X z x y, Tendsto (fun n ↦ Qn n X z x y) l (𝓝 (Q X z x y))) (μ ν : ι) :
    Tendsto (fun n ↦ couplingIncrement M (Qn n) μ ν) l (𝓝 (couplingIncrement M Q μ ν)) :=
  tendsto_tsum_of_dominated_convergence
    ((((summable_exp_neg_mul_oneNorm (ι := ι) (m := m / 4) (by linarith)).mul_left
      (64 / m ^ 2)).mul_left _))
    (fun u ↦ (tendsto_hessianKernel h hκ hm hQ ⟨u, μ⟩ ⟨0, ν⟩).mul_const _)
    (Eventually.of_forall fun n u ↦ by
      rw [Real.norm_eq_abs]
      exact (h n).abs_hessianKernel_mul_le hκ hm μ ν u)

end Limit

end LatticeGauge
