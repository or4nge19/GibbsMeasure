/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TorusCover

/-!
# The thermodynamic limit of the one-step abelian minimiser

Research note RS20 §32.4. For integer lifts `x, z ∈ ℤ^ι` of a fine and a coarse site, the
kernel `H_N([a]_{LN}, [c]_N)` of the abelian minimiser in axial gauge (`abelianMinimizer`,
extended by zero on the axial trees: `axialExtendMatrix L N o * abelianMinimizer L N o`)
converges as `N → ∞`, with an exponential rate in `LN - R`, `R = |x - c_L(z)|₁` the distance
from `x` to the centre `c_L(z) = L z + ⌊L/2⌋` of the block of `z`.

* (24.30) `sum_exp_neg_mul_torusDist_le_one_add_div` (in `LocalGreen`):
  `∑_y e^{-α d(x, y)} ≤ K_d(α) = ((1 + e^{-α}) / (1 - e^{-α}))^d`, uniformly in the torus size;
* (24.29) `mul_le_torusDist_torusBlockCenter`: distinct lifts of a coarse site have centres at
  distance at least `LN`;
* (24.28) as matrices, `axialExtendMatrix_mul_abelianMinimizer_torusReduce`, and the decay of the
  kernel on all fine links, `abs_axialExtendMatrix_mul_abelianMinimizer_apply_le`;
* (24.31) `abs_axialExtendMatrix_mul_abelianMinimizer_sub_le`: for `N ∣ P`,
  `|H_N - H_P| ≤ C K_d(δ/2) e^{-(δ/2) max(0, LN - R)}`;
* (24.23)–(24.24) `tendsto_abelianMinimizerLimit`, `exists_tendsto_abelianMinimizerLimit`: the
  limit `H_∞ = abelianMinimizerLimit` exists along all torus sizes (Cauchy on `lcm(N, M)`), with
  `|H_∞| ≤ C e^{-δ R}` and `|H_N - H_∞| ≤ C K_d(δ/2) e^{-(δ/2) max(0, LN - R)}`.
* (24.25) `hasSum_abelianMinimizerLimit`: the winding-image identity
  `H_N([a]_{LN}, [c]_N) = ∑_{v ∈ ℤ^ι} H_∞(a, c + N v)`, absolutely convergent (RS20 §32.5: the
  lifts to `(ℤ/kN)^ι` are `c + N v`, `v` centred mod `k`, `sum_filter_torusReduce_eq_sum_valMinAbs`;
  the bound (24.32) by `C e^{δR} e^{-δ LN |v|₁}`, summable by `summable_exp_neg_mul_sum_natAbs`;
  Tannery's theorem `tendsto_tsum_of_dominated_convergence` as `k → ∞`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Abelian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The lifts of a coarse site -/

section Geometry

variable {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]

omit [Fintype ι] [DecidableEq ι] in
/-- The reduction of the reduction of an integer site is its reduction. -/
theorem torusReduce_torusCast {m n : ℕ} (h : m ∣ n) (x : ι → ℤ) :
    torusReduce ι h (ZMod.torusCast n x) = ZMod.torusCast m x := by
  ext μ
  simp [torusReduce_apply]

omit [Fintype ι] [DecidableEq ι] [NeZero L] in
/-- **The centre of the block of an integer site** `z` is the reduction of `L z + ⌊L/2⌋`. -/
theorem torusBlockCenter_torusCast (z : ι → ℤ) :
    torusBlockCenter L N (ZMod.torusCast N z) =
      ZMod.torusCast (L * N) (fun μ ↦ L * z μ + (L / 2 : ℕ)) := by
  ext μ
  simp only [torusBlockCenter, ZMod.torusCast_apply]
  rw [← Int.cast_natCast (R := ZMod (L * N)), ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨z μ / N, ?_⟩
  push_cast
  rw [ZMod.val_intCast]
  linear_combination (-(L : ℤ)) * Int.emod_def (z μ) N

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
/-- **(24.29), the centres** (research note RS20 §32.4): distinct lifts in `(ℤ/P)^ι` of one
coarse site of `(ℤ/N)^ι` have block centres at distance at least `LN`. -/
theorem mul_le_torusDist_torusBlockCenter [Fintype ι] (h : N ∣ P) {z₁ z₂ : ι → ZMod P}
    (hz : torusReduce ι h z₁ = torusReduce ι h z₂) (hne : z₁ ≠ z₂) :
    ((L * N : ℕ) : ℝ) ≤ torusDist (torusBlockCenter L P z₁) (torusBlockCenter L P z₂) := by
  set u := torusBlockCenter L P z₁ - torusBlockCenter L P z₂ with hu
  have hu0 : torusReduce ι (mul_dvd_mul_left L h) u = 0 := by
    rw [hu, map_sub, torusReduce_torusBlockCenter h, torusReduce_torusBlockCenter h, hz, sub_self]
  have hune : u ≠ 0 := fun h0 ↦ hne (by
    have := congrArg (torusBlockIndex L P) (sub_eq_zero.1 h0)
    rwa [torusBlockIndex_torusBlockCenter, torusBlockIndex_torusBlockCenter] at this)
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hune
  have hdvd : ((L * N : ℕ) : ℤ) ∣ (u μ).valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := congrFun hu0 μ
    rw [torusReduce_apply, ← ZMod.coe_valMinAbs (u μ), map_intCast] at this
    exact this
  have hne0 : (u μ).valMinAbs ≠ 0 := by
    rw [Ne, ZMod.valMinAbs_eq_zero]
    exact hμ
  have hle : L * N ≤ (u μ).valMinAbs.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hne0) (Int.natCast_dvd.1 hdvd)
  calc ((L * N : ℕ) : ℝ) ≤ ((u μ).valMinAbs.natAbs : ℝ) := by exact_mod_cast hle
    _ ≤ torusDist (torusBlockCenter L P z₁) (torusBlockCenter L P z₂) :=
        single_le_sum (f := fun ν ↦ ((u ν).valMinAbs.natAbs : ℝ)) (fun _ _ ↦ by positivity)
          (mem_univ μ)

omit [DecidableEq ι] in
/-- The torus distance between reductions is at most the `ℓ¹` distance of the integer sites. -/
theorem torusDist_torusCast_le {M : ℕ} [NeZero M] (x y : ι → ℤ) :
    torusDist (ZMod.torusCast M x) (ZMod.torusCast M y) ≤ ∑ ν, ((x ν - y ν).natAbs : ℝ) :=
  sum_le_sum fun ν _ ↦ by
    exact_mod_cast natAbs_valMinAbs_le_of_intCast_eq (by simp)

omit [DecidableEq ι] in
/-- The torus distance between reductions is the `ℓ¹` distance of the integer sites when every
coordinate difference `k` has `2k ∈ (-M, M]` (its centred representative is itself). -/
theorem torusDist_torusCast_eq_of_mem_Ioc {M : ℕ} [NeZero M] {x y : ι → ℤ}
    (hM : ∀ ν, (x ν - y ν) * 2 ∈ Set.Ioc (-(M : ℤ)) M) :
    torusDist (ZMod.torusCast M x) (ZMod.torusCast M y) = ∑ ν, ((x ν - y ν).natAbs : ℝ) := by
  refine sum_congr rfl fun ν _ ↦ ?_
  have hv : ((ZMod.torusCast M x ν) - (ZMod.torusCast M y ν)).valMinAbs = x ν - y ν :=
    (ZMod.valMinAbs_spec _ _).2 ⟨by simp, hM ν⟩
  rw [hv]

omit [DecidableEq ι] in
/-- The torus distance between reductions is the `ℓ¹` distance of the integer sites when the
torus is more than twice as large as their coordinate differences. -/
theorem torusDist_torusCast_eq {M : ℕ} [NeZero M] {x y : ι → ℤ}
    (hM : ∀ ν, 2 * |x ν - y ν| < M) :
    torusDist (ZMod.torusCast M x) (ZMod.torusCast M y) = ∑ ν, ((x ν - y ν).natAbs : ℝ) :=
  torusDist_torusCast_eq_of_mem_Ioc fun ν ↦ by
    have := hM ν
    rw [Set.mem_Ioc]
    exact ⟨by linarith [neg_abs_le (x ν - y ν)], by linarith [le_abs_self (x ν - y ν)]⟩

/-! ### The lifts to a `k`-fold cover -/

section Lifts

variable {k N : ℕ} [NeZero k] [NeZero N]

/-- The centred representative of the quotient by `N` of a lift recovers it: for `z ∈ ℤ` and
`u ∈ ℤ/k`, the site `z + N u.valMinAbs` of `ℤ/kN` gives back `u`. -/
theorem intCast_ediv_val_intCast_add_mul_valMinAbs (z : ℤ) (u : ZMod k) :
    ((((((z + N * u.valMinAbs : ℤ) : ZMod (k * N)).val : ℤ) - z) / N : ℤ) : ZMod k) = u := by
  set y : ℤ := z + N * u.valMinAbs
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 : (((y : ZMod (k * N)).val : ℤ) - z) = N * (u.valMinAbs - k * (y / (k * N : ℕ))) := by
    rw [ZMod.val_intCast, Int.emod_def]
    push_cast
    ring
  rw [h1, Int.mul_ediv_cancel_left _ hN]
  push_cast
  simp

/-- A lift `s ∈ ℤ/kN` of `z mod N` is `z + N v` with `v` the centred representative of
`(s - z) / N` modulo `k`. -/
theorem intCast_add_mul_valMinAbs_ediv_eq {z : ℤ} {s : ZMod (k * N)}
    (hs : ((s.val : ℤ) : ZMod N) = (z : ZMod N)) :
    ((z + N * (((((s.val : ℤ) - z) / N : ℤ) : ZMod k)).valMinAbs : ℤ) : ZMod (k * N)) = s := by
  have hdvd : (N : ℤ) ∣ (s.val : ℤ) - z := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hs.symm
  set m : ℤ := ((s.val : ℤ) - z) / N
  set w : ℤ := ((m : ZMod k)).valMinAbs
  have hm : (s.val : ℤ) = z + N * m := by rw [Int.mul_ediv_cancel' hdvd]; ring
  have hk : (k : ℤ) ∣ m - w := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (ZMod.coe_valMinAbs _)
  obtain ⟨t, ht⟩ := hk
  calc ((z + N * w : ℤ) : ZMod (k * N)) = ((z + N * m : ℤ) : ZMod (k * N)) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        exact ⟨t, by push_cast; linear_combination (N : ℤ) * ht⟩
    _ = ((s.val : ℤ) : ZMod (k * N)) := by rw [hm]
    _ = s := by simp

variable (k N)

/-- **The lifts of a coarse site to a `k`-fold cover** (research note RS20 §32.5): the coarse links
of `(ℤ/kN)^ι` over `([z]_N, ν)` are the reductions of `(z + N v, ν)`, `v` running over the centred
representatives `v_i = (u_i).valMinAbs` of `u ∈ (ℤ/k)^ι`, each once. -/
theorem sum_filter_torusReduce_eq_sum_valMinAbs {M : Type*} [AddCommMonoid M]
    (z : ι → ℤ) (ν : ι) (f : LatticeLink (ι → ZMod (k * N)) ι → M) :
    ∑ c' ∈ univ.filter (fun c' : LatticeLink (ι → ZMod (k * N)) ι ↦
        (⟨torusReduce ι (dvd_mul_left N k) c'.site, c'.dir⟩ : LatticeLink (ι → ZMod N) ι) =
          ⟨ZMod.torusCast N z, ν⟩), f c' =
      ∑ u : ι → ZMod k,
        f ⟨ZMod.torusCast (k * N) (z + (N : ℤ) • fun i ↦ (u i).valMinAbs), ν⟩ := by
  have hfib : ∀ c' ∈ univ.filter (fun c' : LatticeLink (ι → ZMod (k * N)) ι ↦
      (⟨torusReduce ι (dvd_mul_left N k) c'.site, c'.dir⟩ : LatticeLink (ι → ZMod N) ι) =
        ⟨ZMod.torusCast N z, ν⟩), c'.dir = ν ∧
          ∀ i, (((c'.site i).val : ℤ) : ZMod N) = (z i : ZMod N) := by
    intro c' hc'
    have h := (mem_filter.1 hc').2
    refine ⟨congrArg LatticeLink.dir h, fun i ↦ ?_⟩
    have := congrFun (congrArg LatticeLink.site h) i
    simp only at this
    rw [torusReduce_apply, ZMod.castHom_apply, ZMod.cast_eq_val] at this
    simpa [ZMod.torusCast_apply] using this
  refine Finset.sum_nbij' (fun c' i ↦ ((((c'.site i).val : ℤ) - z i) / N : ℤ))
    (fun u ↦ ⟨ZMod.torusCast (k * N) (z + (N : ℤ) • fun i ↦ (u i).valMinAbs), ν⟩)
    (fun _ _ ↦ mem_univ _) (fun u _ ↦ ?_) (fun c' hc' ↦ ?_) (fun u _ ↦ ?_) (fun c' hc' ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and, torusReduce_torusCast, map_add,
      ZMod.torusCast_smul_self, add_zero]
  · obtain ⟨hd, hs⟩ := hfib c' hc'
    exact LatticeLink.ext (funext fun i ↦ intCast_add_mul_valMinAbs_ediv_eq (hs i)) hd.symm
  · funext i
    exact intCast_ediv_val_intCast_add_mul_valMinAbs (z i) (u i)
  · obtain ⟨hd, hs⟩ := hfib c' hc'
    exact congrArg f
      (LatticeLink.ext (funext fun i ↦ intCast_add_mul_valMinAbs_ediv_eq (hs i)) hd.symm).symm

end Lifts

end Geometry

/-! ### Summability of the exponential weights of `ℤ^ι` -/

section Summable

variable {ι : Type*} [Fintype ι]

/-- **The exponential weights of `ℤ^ι` are summable**: every finite sum `∑_{v ∈ S} e^{-α |v|₁}`
is a sum over a torus large enough to hold `S` without wrapping, hence at most `K_d(α)`. -/
theorem summable_exp_neg_mul_sum_natAbs {α : ℝ} (hα : 0 < α) :
    Summable fun v : ι → ℤ ↦ Real.exp (-(α * ∑ i, ((v i).natAbs : ℝ))) := by
  classical
  refine summable_of_sum_le (c := ((1 + Real.exp (-α)) / (1 - Real.exp (-α))) ^ Fintype.card ι)
    (fun _ ↦ (Real.exp_pos _).le) fun S ↦ ?_
  set M : ℕ := 2 * ∑ v ∈ S, ∑ i, (v i).natAbs + 1 with hMdef
  have : NeZero M := ⟨by omega⟩
  have hsmall : ∀ v ∈ S, ∀ i, 2 * |v i| < (M : ℤ) := by
    intro v hv i
    have h1 : (v i).natAbs ≤ ∑ j, (v j).natAbs :=
      single_le_sum (f := fun j ↦ (v j).natAbs) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have h2 : ∑ j, (v j).natAbs ≤ ∑ w ∈ S, ∑ j, (w j).natAbs :=
      single_le_sum (f := fun w : ι → ℤ ↦ ∑ j, (w j).natAbs) (fun _ _ ↦ Nat.zero_le _) hv
    rw [Int.abs_eq_natAbs]
    omega
  have hvma : ∀ v ∈ S, ∀ i, ((v i : ZMod M)).valMinAbs = v i := fun v hv i ↦ by
    have := hsmall v hv i
    refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
    rw [Set.mem_Ioc]
    exact ⟨by linarith [neg_abs_le (v i)], by linarith [le_abs_self (v i)]⟩
  have hinj : Set.InjOn (ZMod.torusCast M) (S : Set (ι → ℤ)) := fun v hv v' hv' he ↦
    funext fun i ↦ by
      rw [← hvma v hv i, ← hvma v' hv' i]
      exact congrArg ZMod.valMinAbs (congrFun he i)
  calc ∑ v ∈ S, Real.exp (-(α * ∑ i, ((v i).natAbs : ℝ)))
      = ∑ v ∈ S, Real.exp (-(α * torusDist (ZMod.torusCast M 0) (ZMod.torusCast M v))) :=
        sum_congr rfl fun v hv ↦ by
          rw [torusDist_torusCast_eq fun i ↦ by simpa using hsmall v hv i]
          simp
    _ = ∑ y ∈ S.image (ZMod.torusCast M),
          Real.exp (-(α * torusDist (ZMod.torusCast M 0) y)) :=
        (sum_image (f := fun y ↦ Real.exp (-(α * torusDist (ZMod.torusCast M 0) y))) hinj).symm
    _ ≤ ∑ y, Real.exp (-(α * torusDist (ZMod.torusCast M 0) y)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ (Real.exp_pos _).le
    _ ≤ _ := sum_exp_neg_mul_torusDist_le_one_add_div _ hα

end Summable

/-! ### The kernel and the common cover -/

section Kernel

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {o : List ι}

omit [NeZero P] in
/-- **The extension by zero on the axial trees, as a matrix product**: `(E M)(a, c)` is `0` on
the trees and `M(a, c)` off them. -/
theorem axialExtendMatrix_mul_apply {κ : Type*} (M : Matrix (AxialLink L N o) κ ℝ)
    (a : LatticeLink (ι → ZMod (L * N)) ι) (c : κ) :
    (axialExtendMatrix L N o * M) a c = if h : a ∈ treeLinks L N o then 0 else M ⟨a, h⟩ c := by
  rw [Matrix.mul_apply]
  simp only [axialExtendMatrix, LinearMap.toMatrix'_apply, axialExtend, LinearMap.coe_mk,
    AddHom.coe_mk]
  split_ifs with h
  · simp
  · simp [Pi.single_apply]

/-- The kernel `H_N(a, c)` of the abelian minimiser extended by zero on the axial trees is the
field `axialExtend (H δ_c)` at `a`. -/
theorem axialExtendMatrix_mul_abelianMinimizer_apply (a : LatticeLink (ι → ZMod (L * N)) ι)
    (c : LatticeLink (ι → ZMod N) ι) :
    (axialExtendMatrix L N o * abelianMinimizer L N o) a c =
      axialExtend L N o (abelianMinimizer L N o *ᵥ Pi.single c 1) a := by
  rw [axialExtendMatrix, ← LinearMap.toMatrix'_mulVec, mulVec_mulVec, mulVec_single_one]
  rfl

/-- **The fibre sum of the kernel, as matrices** (research note RS20 (24.28)). -/
theorem axialExtendMatrix_mul_abelianMinimizer_torusReduce (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (h : N ∣ P) (a : LatticeLink (ι → ZMod (L * P)) ι) (c : LatticeLink (ι → ZMod N) ι) :
    (axialExtendMatrix L N o * abelianMinimizer L N o)
        ⟨torusReduce ι (mul_dvd_mul_left L h) a.site, a.dir⟩ c =
      ∑ c' ∈ univ.filter (fun c' : LatticeLink (ι → ZMod P) ι ↦
          (⟨torusReduce ι h c'.site, c'.dir⟩ : LatticeLink (ι → ZMod N) ι) = c),
        (axialExtendMatrix L P o * abelianMinimizer L P o) a c' := by
  simp only [axialExtendMatrix_mul_abelianMinimizer_apply]
  exact axialExtend_abelianMinimizer_mulVec_single_torusReduce ho ho' h c a

omit [NeZero P] in
/-- **The decay of the kernel**, on all fine links: a decay bound `C e^{-δ d}` of the abelian
minimiser off the axial trees holds for the kernel extended by zero. -/
theorem abs_axialExtendMatrix_mul_abelianMinimizer_apply_le {C δ : ℝ} (hC : 0 ≤ C)
    (hH : ∀ (a : AxialLink L N o) (c : LatticeLink (ι → ZMod N) ι),
      |abelianMinimizer L N o a c| ≤
        C * Real.exp (-(δ * torusDist a.1.site (torusBlockCenter L N c.site))))
    (a : LatticeLink (ι → ZMod (L * N)) ι) (c : LatticeLink (ι → ZMod N) ι) :
    |(axialExtendMatrix L N o * abelianMinimizer L N o) a c| ≤
      C * Real.exp (-(δ * torusDist a.site (torusBlockCenter L N c.site))) := by
  rw [axialExtendMatrix_mul_apply]
  split_ifs with ha
  · rw [abs_zero]
    positivity
  · exact hH ⟨a, ha⟩ c

end Kernel

/-! ### The exponential Cauchy estimate -/

section Cauchy

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {o : List ι}

/-- **The exponential Cauchy estimate on a common cover** (research note RS20 (24.31)): let the
abelian minimiser decay as `|H_M(a, c)| ≤ C e^{-δ d(a, c_L(c))}` for every torus size `M`
(`Abelian.exists_abs_axialMinimizer_apply_le`). For `N ∣ P` and integer sites `x`, `z` at distance
`R = |x - c_L(z)|₁`, the kernels on the two tori differ by at most
`C K_d(δ/2) e^{-(δ/2) max(0, LN - R)}`. -/
theorem abs_axialExtendMatrix_mul_abelianMinimizer_sub_le (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hH : ∀ (M : ℕ) [NeZero M] (a : AxialLink L M o) (c : LatticeLink (ι → ZMod M) ι),
      |abelianMinimizer L M o a c| ≤
        C * Real.exp (-(δ * torusDist a.1.site (torusBlockCenter L M c.site))))
    {N P : ℕ} [NeZero N] [NeZero P] (h : N ∣ P) (x z : ι → ℤ) (μ ν : ι) :
    |(axialExtendMatrix L N o * abelianMinimizer L N o) ⟨ZMod.torusCast (L * N) x, μ⟩
        ⟨ZMod.torusCast N z, ν⟩ -
      (axialExtendMatrix L P o * abelianMinimizer L P o) ⟨ZMod.torusCast (L * P) x, μ⟩
        ⟨ZMod.torusCast P z, ν⟩| ≤
      C * ((1 + Real.exp (-(δ / 2))) / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι *
        Real.exp (-(δ / 2 * max 0 (((L * N : ℕ) : ℝ) -
          ∑ i, ((x i - (L * z i + (L / 2 : ℕ))).natAbs : ℝ)))) := by
  set R : ℝ := ∑ i, ((x i - (L * z i + (L / 2 : ℕ))).natAbs : ℝ)
  set m : ℝ := max 0 (((L * N : ℕ) : ℝ) - R)
  set a' : LatticeLink (ι → ZMod (L * P)) ι := ⟨ZMod.torusCast (L * P) x, μ⟩
  set c₀ : LatticeLink (ι → ZMod P) ι := ⟨ZMod.torusCast P z, ν⟩
  set F := univ.filter (fun c' : LatticeLink (ι → ZMod P) ι ↦
    (⟨torusReduce ι h c'.site, c'.dir⟩ : LatticeLink (ι → ZMod N) ι) = ⟨ZMod.torusCast N z, ν⟩)
  set d : LatticeLink (ι → ZMod P) ι → ℝ := fun c' ↦
    torusDist a'.site (torusBlockCenter L P c'.site)
  have ha : (⟨ZMod.torusCast (L * N) x, μ⟩ : LatticeLink (ι → ZMod (L * N)) ι) =
      ⟨torusReduce ι (mul_dvd_mul_left L h) a'.site, a'.dir⟩ := by
    simp [a', torusReduce_torusCast]
  have hc₀ : c₀ ∈ F := by simp [F, c₀, torusReduce_torusCast]
  rw [ha, axialExtendMatrix_mul_abelianMinimizer_torusReduce ho ho' h, ← sum_erase_add _ _ hc₀,
    add_sub_cancel_right]
  have hdir : ∀ c' ∈ F, c'.dir = ν := fun c' hc' ↦ congrArg LatticeLink.dir (mem_filter.1 hc').2
  have hfar : ∀ c' ∈ F.erase c₀, m ≤ d c' := by
    intro c' hc'
    obtain ⟨hne, hcF⟩ := mem_erase.1 hc'
    have hsite : torusReduce ι h c'.site = torusReduce ι h (ZMod.torusCast P z) := by
      rw [torusReduce_torusCast]
      exact congrArg LatticeLink.site (mem_filter.1 hcF).2
    have hsne : c'.site ≠ ZMod.torusCast P z := fun hs ↦ hne (LatticeLink.ext hs (hdir c' hcF))
    have h1 := mul_le_torusDist_torusBlockCenter (L := L) h hsite hsne
    have h2 : torusDist a'.site (torusBlockCenter L P (ZMod.torusCast P z)) ≤ R := by
      rw [torusBlockCenter_torusCast]
      exact torusDist_torusCast_le _ _
    have h3 := torusDist_triangle (torusBlockCenter L P c'.site) a'.site
      (torusBlockCenter L P (ZMod.torusCast P z))
    have h4 := torusDist_comm (torusBlockCenter L P c'.site) a'.site
    exact max_le (sum_nonneg fun _ _ ↦ by positivity) (by simp only [d]; linarith)
  have hinj : Set.InjOn (fun c' : LatticeLink (ι → ZMod P) ι ↦ torusBlockCenter L P c'.site)
      (F.erase c₀ : Set (LatticeLink (ι → ZMod P) ι)) := by
    intro c₁ h₁ c₂ h₂ he
    have hs := congrArg (torusBlockIndex L P) he
    simp only [torusBlockIndex_torusBlockCenter] at hs
    exact LatticeLink.ext hs ((hdir c₁ (mem_of_mem_erase h₁)).trans
      (hdir c₂ (mem_of_mem_erase h₂)).symm)
  have hsum : ∑ c' ∈ F.erase c₀, Real.exp (-(δ / 2 * d c')) ≤
      ((1 + Real.exp (-(δ / 2))) / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι := by
    rw [← sum_image (f := fun y ↦ Real.exp (-(δ / 2 * torusDist a'.site y))) hinj]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ (Real.exp_pos _).le).trans
      (sum_exp_neg_mul_torusDist_le_one_add_div a'.site (by linarith))
  calc |∑ c' ∈ F.erase c₀, (axialExtendMatrix L P o * abelianMinimizer L P o) a' c'|
      ≤ ∑ c' ∈ F.erase c₀, |(axialExtendMatrix L P o * abelianMinimizer L P o) a' c'| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ c' ∈ F.erase c₀, C * Real.exp (-(δ * d c')) := sum_le_sum fun c' _ ↦
        abs_axialExtendMatrix_mul_abelianMinimizer_apply_le hC (hH P) a' c'
    _ ≤ ∑ c' ∈ F.erase c₀, C * (Real.exp (-(δ / 2 * m)) * Real.exp (-(δ / 2 * d c'))) :=
        sum_le_sum fun c' hc' ↦ by
          gcongr
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith [hfar c' hc'])
    _ = C * Real.exp (-(δ / 2 * m)) * ∑ c' ∈ F.erase c₀, Real.exp (-(δ / 2 * d c')) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ C * Real.exp (-(δ / 2 * m)) *
          ((1 + Real.exp (-(δ / 2))) / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι := by
        gcongr
    _ = _ := by ring

end Cauchy

/-! ### The thermodynamic limit -/

section Limit

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (L : ℕ) [NeZero L] (o : List ι)

/-- **The infinite-volume kernel of the one-step abelian minimiser** (research note RS20
(24.23)): for integer fine and coarse links `a`, `c`, the limit as `N → ∞` of the kernels
`H_N([a]_{LN}, [c]_N)` of `abelianMinimizer` extended by zero on the axial trees, the tori
indexed by `N + 1`; `tendsto_abelianMinimizerLimit` bounds `|H_N - H_∞|` at every torus size. -/
noncomputable def abelianMinimizerLimit (a c : LatticeLink (ι → ℤ) ι) : ℝ :=
  Filter.limUnder Filter.atTop fun N : ℕ ↦
    (axialExtendMatrix L (N + 1) o * abelianMinimizer L (N + 1) o)
      ⟨ZMod.torusCast (L * (N + 1)) a.site, a.dir⟩ ⟨ZMod.torusCast (N + 1) c.site, c.dir⟩

variable {L o}

open Filter Topology in
/-- The rate `e^{-(δ/2) max(0, LM - R)}` of the thermodynamic limit tends to `0`. -/
theorem tendsto_exp_neg_mul_max_zero_sub (L : ℕ) [NeZero L] {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    Tendsto (fun M : ℕ ↦ Real.exp (-(δ / 2 * max 0 (((L * M : ℕ) : ℝ) - R)))) atTop (𝓝 0) := by
  have ht : Tendsto (fun M : ℕ ↦ δ / 2 * max 0 (((L * M : ℕ) : ℝ) - R)) atTop atTop := by
    refine Tendsto.const_mul_atTop (by linarith)
      (tendsto_atTop_mono (fun M ↦ le_max_right _ _) ?_)
    simp only [sub_eq_add_neg]
    refine tendsto_atTop_add_const_right _ (-R)
      (tendsto_atTop_mono (fun M ↦ ?_) tendsto_natCast_atTop_atTop)
    exact_mod_cast Nat.le_mul_of_pos_left M (NeZero.pos L)
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp ht

open Filter Topology in
/-- **The thermodynamic limit of the one-step abelian minimiser** (research note RS20 (24.23),
(24.24)): let the minimiser decay as `|H_M(a, c)| ≤ C e^{-δ d(a, c_L(c))}` for every torus size
`M` (`Abelian.exists_abs_axialMinimizer_apply_le`). For integer links `a`, `c` at distance
`R = |a - c_L(c)|₁`, the kernels `H_N([a]_{LN}, [c]_N)` converge to `H_∞(a, c)`, with
`|H_∞(a, c)| ≤ C e^{-δ R}` and, for every `N`,
`|H_N([a]_{LN}, [c]_N) - H_∞(a, c)| ≤ C K_d(δ/2) e^{-(δ/2) max(0, LN - R)}`,
`K_d(α) = ((1 + e^{-α}) / (1 - e^{-α}))^d`. -/
theorem tendsto_abelianMinimizerLimit (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {C δ : ℝ} (hC : 0 ≤ C)
    (hδ : 0 < δ)
    (hH : ∀ (M : ℕ) [NeZero M] (a : AxialLink L M o) (c : LatticeLink (ι → ZMod M) ι),
      |abelianMinimizer L M o a c| ≤
        C * Real.exp (-(δ * torusDist a.1.site (torusBlockCenter L M c.site))))
    (a c : LatticeLink (ι → ℤ) ι) :
    Tendsto (fun N : ℕ ↦ (axialExtendMatrix L (N + 1) o * abelianMinimizer L (N + 1) o)
        ⟨ZMod.torusCast (L * (N + 1)) a.site, a.dir⟩ ⟨ZMod.torusCast (N + 1) c.site, c.dir⟩)
      atTop (𝓝 (abelianMinimizerLimit L o a c)) ∧
    |abelianMinimizerLimit L o a c| ≤
      C * Real.exp (-(δ * ∑ i, ((a.site i - (L * c.site i + (L / 2 : ℕ))).natAbs : ℝ))) ∧
    ∀ (N : ℕ) [NeZero N],
      |(axialExtendMatrix L N o * abelianMinimizer L N o) ⟨ZMod.torusCast (L * N) a.site, a.dir⟩
          ⟨ZMod.torusCast N c.site, c.dir⟩ - abelianMinimizerLimit L o a c| ≤
        C * ((1 + Real.exp (-(δ / 2))) / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι *
          Real.exp (-(δ / 2 * max 0 (((L * N : ℕ) : ℝ) -
            ∑ i, ((a.site i - (L * c.site i + (L / 2 : ℕ))).natAbs : ℝ)))) := by
  set R : ℝ := ∑ i, ((a.site i - (L * c.site i + (L / 2 : ℕ))).natAbs : ℝ)
  set K : ℝ := ((1 + Real.exp (-(δ / 2))) / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι
  set H : (M : ℕ) → [NeZero M] → ℝ := fun M _ ↦
    (axialExtendMatrix L M o * abelianMinimizer L M o) ⟨ZMod.torusCast (L * M) a.site, a.dir⟩
      ⟨ZMod.torusCast M c.site, c.dir⟩
  set b : ℕ → ℝ := fun M ↦ C * K * Real.exp (-(δ / 2 * max 0 (((L * M : ℕ) : ℝ) - R)))
  have hK : 0 ≤ K := by
    have : Real.exp (-(δ / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have : 0 < 1 - Real.exp (-(δ / 2)) := by linarith
    positivity
  have hpair : ∀ (M M' : ℕ) [NeZero M] [NeZero M'], |H M - H M'| ≤ b M + b M' := by
    intro M M' _ _
    have : NeZero (Nat.lcm M M') := ⟨Nat.lcm_ne_zero (NeZero.ne M) (NeZero.ne M')⟩
    have h₁ := abs_axialExtendMatrix_mul_abelianMinimizer_sub_le ho ho' hC hδ hH
      (Nat.dvd_lcm_left M M') a.site c.site a.dir c.dir
    have h₂ := abs_axialExtendMatrix_mul_abelianMinimizer_sub_le ho ho' hC hδ hH
      (Nat.dvd_lcm_right M M') a.site c.site a.dir c.dir
    calc |H M - H M'| ≤ |H M - H (Nat.lcm M M')| + |H M' - H (Nat.lcm M M')| := by
          rw [← abs_neg (H M' - _)]
          exact (abs_add_le _ _).trans_eq' (by ring_nf)
      _ ≤ b M + b M' := add_le_add h₁ h₂
  have hanti : Antitone b := fun M M' hMM' ↦ by
    simp only [b]
    gcongr
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa [b] using (tendsto_exp_neg_mul_max_zero_sub L hδ R).const_mul (C * K)
  set s : ℕ → ℝ := fun N ↦ H (N + 1)
  have hcs : CauchySeq s := by
    refine cauchySeq_of_le_tendsto_0 (fun N ↦ 2 * b (N + 1)) (fun n m N hn hm ↦ ?_) ?_
    · rw [Real.dist_eq]
      have := hpair (n + 1) (m + 1)
      have h1 := hanti (Nat.succ_le_succ hn)
      have h2 := hanti (Nat.succ_le_succ hm)
      linarith
    · simpa using (hb.comp (tendsto_add_atTop_nat 1)).const_mul 2
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hcs
  have hlim : abelianMinimizerLimit L o a c = l := hl.limUnder_eq
  refine ⟨hlim ▸ hl, ?_, fun N _ ↦ ?_⟩
  · rw [hlim]
    refine le_of_tendsto hl.abs (eventually_atTop.2
      ⟨(∑ i, 2 * |a.site i - (L * c.site i + (L / 2 : ℕ))|).toNat, fun N hN ↦ ?_⟩)
    have hd : torusDist (ZMod.torusCast (L * (N + 1)) a.site)
        (torusBlockCenter L (N + 1) (ZMod.torusCast (N + 1) c.site)) = R := by
      rw [torusBlockCenter_torusCast, torusDist_torusCast_eq]
      intro ν
      have h1 : 2 * |a.site ν - (L * c.site ν + (L / 2 : ℕ))| ≤
          ∑ i, 2 * |a.site i - (L * c.site i + (L / 2 : ℕ))| :=
        single_le_sum (f := fun i ↦ 2 * |a.site i - (L * c.site i + (L / 2 : ℕ))|)
          (fun i _ ↦ by positivity) (mem_univ ν)
      have h2 := Int.self_le_toNat (∑ i, 2 * |a.site i - (L * c.site i + (L / 2 : ℕ))|)
      have h3 : (((∑ i, 2 * |a.site i - (L * c.site i + (L / 2 : ℕ))|).toNat : ℕ) : ℤ) ≤ N := by
        exact_mod_cast hN
      have hL : (1 : ℤ) ≤ L := by exact_mod_cast NeZero.pos L
      have h4 : (N : ℤ) + 1 ≤ ((L * (N + 1) : ℕ) : ℤ) := by
        push_cast
        nlinarith
      linarith
    have := abs_axialExtendMatrix_mul_abelianMinimizer_apply_le hC (hH (N + 1))
      ⟨ZMod.torusCast (L * (N + 1)) a.site, a.dir⟩ ⟨ZMod.torusCast (N + 1) c.site, c.dir⟩
    dsimp only at this
    rwa [hd] at this
  · have hT : Tendsto (fun M : ℕ ↦ |H N - s M|) atTop (𝓝 |H N - l|) :=
      (tendsto_const_nhds.sub hl).abs
    have hT' : Tendsto (fun M : ℕ ↦ b N + b (M + 1)) atTop (𝓝 (b N + 0)) :=
      tendsto_const_nhds.add (hb.comp (tendsto_add_atTop_nat 1))
    have := le_of_tendsto_of_tendsto' hT hT' fun M ↦ hpair N (M + 1)
    rw [add_zero] at this
    rw [hlim]
    exact this

open Filter Topology in
/-- **The thermodynamic limit of the one-step abelian minimiser** (research note RS20 (24.23),
(24.24)) with the constants `C`, `δ` of `Abelian.exists_abs_axialMinimizer_apply_le`, chosen
before `N`. -/
theorem exists_tendsto_abelianMinimizerLimit (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ a c : LatticeLink (ι → ℤ) ι,
      Tendsto (fun N : ℕ ↦ (axialExtendMatrix L (N + 1) o * abelianMinimizer L (N + 1) o)
          ⟨ZMod.torusCast (L * (N + 1)) a.site, a.dir⟩ ⟨ZMod.torusCast (N + 1) c.site, c.dir⟩)
        atTop (𝓝 (abelianMinimizerLimit L o a c)) ∧
      |abelianMinimizerLimit L o a c| ≤
        C * Real.exp (-(δ * ∑ i, ((a.site i - (L * c.site i + (L / 2 : ℕ))).natAbs : ℝ))) ∧
      ∀ (N : ℕ) [NeZero N],
        |(axialExtendMatrix L N o * abelianMinimizer L N o)
            ⟨ZMod.torusCast (L * N) a.site, a.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩ -
          abelianMinimizerLimit L o a c| ≤
          C * ((1 + Real.exp (-(δ / 2))) / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι *
            Real.exp (-(δ / 2 * max 0 (((L * N : ℕ) : ℝ) -
              ∑ i, ((a.site i - (L * c.site i + (L / 2 : ℕ))).natAbs : ℝ)))) := by
  obtain ⟨C, δ, hC, hδ, hH⟩ := exists_abs_axialMinimizer_apply_le o ho ho' L
  exact ⟨C, δ, hC, hδ, tendsto_abelianMinimizerLimit ho ho' hC hδ hH⟩

open Filter Topology in
/-- **The winding-image identity** (research note RS20 (24.25)): for every torus size `N`, the
kernel on `(ℤ/LN)^ι` is the absolutely convergent sum over the winding images `c + N v` of the
infinite-volume kernel, `H_N([a]_{LN}, [c]_N) = ∑_{v ∈ ℤ^ι} H_∞(a, c + N v)`; only the coarse site
is shifted. -/
theorem hasSum_abelianMinimizerLimit (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (a c : LatticeLink (ι → ℤ) ι) (N : ℕ) [NeZero N] :
    Summable (fun v : ι → ℤ ↦ |abelianMinimizerLimit L o a ⟨c.site + (N : ℤ) • v, c.dir⟩|) ∧
      HasSum (fun v : ι → ℤ ↦ abelianMinimizerLimit L o a ⟨c.site + (N : ℤ) • v, c.dir⟩)
        ((axialExtendMatrix L N o * abelianMinimizer L N o) ⟨ZMod.torusCast (L * N) a.site, a.dir⟩
          ⟨ZMod.torusCast N c.site, c.dir⟩) := by
  obtain ⟨C, δ, hC, hδ, hH⟩ := exists_abs_axialMinimizer_apply_le o ho ho' L
  set R : ℝ := ∑ i, ((a.site i - (L * c.site i + (L / 2 : ℕ))).natAbs : ℝ)
  set F : (ι → ℤ) → ℝ := fun v ↦
    C * Real.exp (δ * R) * Real.exp (-(δ * ((L * N : ℕ) : ℝ) * ∑ i, ((v i).natAbs : ℝ)))
  have hLN : (0 : ℝ) < ((L * N : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hF : Summable F := (summable_exp_neg_mul_sum_natAbs (mul_pos hδ hLN)).mul_left _
  set V : ℕ → Finset (ι → ℤ) := fun m ↦ univ.image fun u : ι → ZMod (m + 1) ↦
    fun i ↦ (u i).valMinAbs
  set H' : ℕ → (ι → ℤ) → ℝ := fun k v ↦
    (axialExtendMatrix L ((k + 1) * N) o * abelianMinimizer L ((k + 1) * N) o)
      ⟨ZMod.torusCast (L * ((k + 1) * N)) a.site, a.dir⟩
      ⟨ZMod.torusCast ((k + 1) * N) (c.site + (N : ℤ) • v), c.dir⟩
  set g : ℕ → (ι → ℤ) → ℝ := fun k v ↦ if v ∈ V k then H' k v else 0
  have hsum : ∀ k, ∑' v, g k v = (axialExtendMatrix L N o * abelianMinimizer L N o)
      ⟨ZMod.torusCast (L * N) a.site, a.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩ := by
    intro k
    rw [tsum_eq_sum (s := V k) fun v hv ↦ by simp [g, hv],
      sum_congr (g := H' k) rfl fun v hv ↦ by simp only [g, hv, ↓reduceIte],
      sum_image fun u _ u' _ he ↦ funext fun i ↦ ZMod.injective_valMinAbs (congrFun he i)]
    have h28 := axialExtendMatrix_mul_abelianMinimizer_torusReduce (L := L) ho ho'
      (dvd_mul_left N (k + 1)) ⟨ZMod.torusCast (L * ((k + 1) * N)) a.site, a.dir⟩
      ⟨ZMod.torusCast N c.site, c.dir⟩
    rw [sum_filter_torusReduce_eq_sum_valMinAbs (k + 1) N c.site c.dir] at h28
    simp only [torusReduce_torusCast] at h28
    exact h28.symm
  have hbound : ∀ k v, ‖g k v‖ ≤ F v := by
    intro k v
    simp only [g]
    split_ifs with hv
    · obtain ⟨u, -, rfl⟩ := mem_image.1 hv
      set w : ι → ℤ := fun i ↦ (u i).valMinAbs
      set P := (k + 1) * N
      have hcc : torusDist (torusBlockCenter L P (ZMod.torusCast P (c.site + (N : ℤ) • w)))
          (torusBlockCenter L P (ZMod.torusCast P c.site)) =
            ((L * N : ℕ) : ℝ) * ∑ i, ((w i).natAbs : ℝ) := by
        rw [torusBlockCenter_torusCast, torusBlockCenter_torusCast,
          torusDist_torusCast_eq_of_mem_Ioc fun i ↦ ?_, mul_sum]
        · refine sum_congr rfl fun i _ ↦ ?_
          have : L * (c.site + (N : ℤ) • w) i + ((L / 2 : ℕ) : ℤ) - (L * c.site i + (L / 2 : ℕ)) =
              ((L * N : ℕ) : ℤ) * w i := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            push_cast
            ring
          rw [this, Int.natAbs_mul, Int.natAbs_natCast]
          push_cast
          ring
        · have hw : -((k : ℤ) + 1) < w i * 2 ∧ w i * 2 ≤ (k : ℤ) + 1 := by
            have := ZMod.valMinAbs_mem_Ioc (u i)
            rw [Set.mem_Ioc] at this
            exact_mod_cast this
          rw [Set.mem_Ioc]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, P]
          have hLN' : (0 : ℤ) < L * N := by
            have := NeZero.pos L
            have := NeZero.pos N
            positivity
          push_cast
          constructor <;> nlinarith [mul_lt_mul_of_pos_left hw.1 hLN',
            mul_le_mul_of_nonneg_left hw.2 hLN'.le]
      have hac : torusDist (ZMod.torusCast (L * P) a.site)
          (torusBlockCenter L P (ZMod.torusCast P c.site)) ≤ R := by
        rw [torusBlockCenter_torusCast]
        exact torusDist_torusCast_le _ _
      have htri := torusDist_triangle
        (torusBlockCenter L P (ZMod.torusCast P (c.site + (N : ℤ) • w)))
        (ZMod.torusCast (L * P) a.site) (torusBlockCenter L P (ZMod.torusCast P c.site))
      have hcomm := torusDist_comm
        (torusBlockCenter L P (ZMod.torusCast P (c.site + (N : ℤ) • w)))
        (ZMod.torusCast (L * P) a.site)
      have hk := abs_axialExtendMatrix_mul_abelianMinimizer_apply_le hC (hH P)
        ⟨ZMod.torusCast (L * P) a.site, a.dir⟩
        ⟨ZMod.torusCast P (c.site + (N : ℤ) • w), c.dir⟩
      rw [Real.norm_eq_abs]
      refine hk.trans ?_
      simp only [F]
      rw [mul_assoc, ← Real.exp_add]
      gcongr
      have hd : ((L * N : ℕ) : ℝ) * ∑ i, ((w i).natAbs : ℝ) - R ≤
          torusDist (ZMod.torusCast (L * P) a.site)
            (torusBlockCenter L P (ZMod.torusCast P (c.site + (N : ℤ) • w))) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hd hδ.le]
    · rw [norm_zero]
      positivity
  have hconv : ∀ v, Tendsto (fun k ↦ g k v) atTop
      (𝓝 (abelianMinimizerLimit L o a ⟨c.site + (N : ℤ) • v, c.dir⟩)) := by
    intro v
    obtain ⟨-, -, hrate⟩ :=
      tendsto_abelianMinimizerLimit ho ho' hC hδ hH a ⟨c.site + (N : ℤ) • v, c.dir⟩
    have hev : ∀ᶠ k in atTop, H' k v = g k v := by
      refine eventually_atTop.2 ⟨(∑ i, 2 * |v i|).toNat, fun k hk ↦ ?_⟩
      have hmem : v ∈ V k := by
        refine mem_image.2 ⟨fun i ↦ (v i : ZMod (k + 1)), mem_univ _, funext fun i ↦
          (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩⟩
        have h1 : 2 * |v i| ≤ ∑ j, 2 * |v j| :=
          single_le_sum (f := fun j ↦ 2 * |v j|) (fun _ _ ↦ by positivity) (mem_univ i)
        have h2 := Int.self_le_toNat (∑ j, 2 * |v j|)
        have h3 : (((∑ j, 2 * |v j|).toNat : ℕ) : ℤ) ≤ k := by exact_mod_cast hk
        rw [Set.mem_Ioc]
        push_cast
        exact ⟨by linarith [neg_abs_le (v i)], by linarith [le_abs_self (v i)]⟩
      simp only [g, hmem, ↓reduceIte]
    refine (tendsto_congr' hev).1 ?_
    rw [tendsto_iff_dist_tendsto_zero]
    have hN1 : Tendsto (fun k : ℕ ↦ (k + 1) * N) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _
        (Nat.pos_of_ne_zero (NeZero.ne N)))) tendsto_id
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (Real.dist_eq _ _).trans_le
      (hrate ((k + 1) * N))) ?_
    simpa using ((tendsto_exp_neg_mul_max_zero_sub L hδ _).comp hN1).const_mul
      (C * ((1 + Real.exp (-(δ / 2))) / (1 - Real.exp (-(δ / 2)))) ^ Fintype.card ι)
  have hT := tendsto_tsum_of_dominated_convergence hF hconv (Eventually.of_forall hbound)
  rw [show (fun k ↦ ∑' v, g k v) = fun _ ↦ (axialExtendMatrix L N o * abelianMinimizer L N o)
      ⟨ZMod.torusCast (L * N) a.site, a.dir⟩ ⟨ZMod.torusCast N c.site, c.dir⟩ from funext hsum]
    at hT
  have heq := tendsto_nhds_unique tendsto_const_nhds hT
  have habs : ∀ v, |abelianMinimizerLimit L o a ⟨c.site + (N : ℤ) • v, c.dir⟩| ≤ F v :=
    fun v ↦ le_of_tendsto (hconv v).abs (Eventually.of_forall fun k ↦ by
      simpa [Real.norm_eq_abs] using hbound k v)
  have hs : Summable fun v : ι → ℤ ↦ |abelianMinimizerLimit L o a ⟨c.site + (N : ℤ) • v, c.dir⟩| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) habs hF
  refine ⟨hs, ?_⟩
  rw [heq]
  exact (summable_abs_iff.1 hs).hasSum

end Limit

end LatticeGauge
