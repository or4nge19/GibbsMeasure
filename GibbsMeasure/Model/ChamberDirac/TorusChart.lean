/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedSupBound
public import GibbsMeasure.Model.LatticeGauge.CubePartition
public import GibbsMeasure.Model.LatticeGauge.LocalGreen
public import GibbsMeasure.Mathlib.Data.ZMod.Basic
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# The auxiliary torus of a cube

FBM1 §3.3 embeds the enlarged cube `W_□` of an `M`-cube into one periodic torus of side `6M`,
independent of the volume, with the nested blocks aligned, and builds the local inverse there.
This file sets up the geometry for the cubes `s k + [0, s)^(n+1)`, `k ∈ (ℤ/K)^(n+1)`, of the torus
`(ℤ/N)^(n+1)` with centres `z_k = s k + ⌊s/2⌋` (FBM1's `z_□`, the centres of the cutoffs
`cosCubePartition`) and blocks of side `a`. The chamber is the window of `2 J + 1` aligned blocks
around the block of the centre, `J` a parameter: FBM1's window `W_□` of side `3M` and torus of side
`6M` is `J = ⌊3 (s / a) / 2⌋` for `a ∣ s` with `s / a` odd (`chartWidth_three_mul_div_two`,
`window_of_four_mul_lt`, `window_three_mul_div_two`, `two_mul_mul_three_mul_div_two_add_one`;
FBM1's parameters: `window_hypotheses_of_pow`).

* `IsTorusBlocks a β`: the fibres of `β` are the aligned blocks of side `a` of `(ℤ/N)^ι` (those of
  `torusBlockIndex`): `a ∣ N` and `β x = β x'` iff `⌊x_ν / a⌋ = ⌊x'_ν / a⌋` for every `ν`.
  `IsTorusBlocks.exists_photonCube` gives the cubes of side `a` of
  `Model/ChamberDirac/CubePoincare`.
* `chartWidth a J = a (2 J + 1)`, `chartSide a J = 2 chartWidth a J`: the chamber of the
  auxiliary torus is an odd number of aligned blocks of side `a`; around a centre of any residue
  mod `a` it lies over the offsets `|d| < a (J + 1)` (`abs_chartOffset_lt_of_lt`), and the torus
  is twice as wide (FBM1: side `6M` around the enlarged cube of side `3M`). It does not depend on
  `N`.
* `chartOffset`, `chartSite`, `chartWindow`: a site `y` of the auxiliary torus has the integer
  offset `d(y) = y - (z_k mod a) - a J` (in the coordinates `0 ≤ y < 2 w`) and lies over the site
  `z_k + d(y)` of `(ℤ/N)^(n+1)`; the chamber is `y_ν < w` (and `y_ν < N`), on which the chart is
  injective (`injOn_chartSite`), maps the sites within `a J` of the centre onto their offsets
  (`exists_chartSite_eq_of_le`), maps unit translations of interior sites to unit translations
  (`chartSite_add_torusCast`) and, for `w < N`, reads them off the offsets
  (`chartSite_eq_add_iff`), does not increase distances (`torusDist_chartSite_le`), and maps
  aligned blocks to aligned blocks (`val_chartSite_div_eq_iff`, `mem_chartWindow_of_val_div_eq`).
* The window condition `3 s + 4 R + 3 ≤ 4 a J` (one `ℕ` inequality): the deep sites `4 |d| < 3 s`
  of the cutoff with a margin `R` lie in the interior of the chamber (`interior_of_deep`,
  `abs_chartOffset_add_le_of_deep`), and sup distances at most `R` from them agree on the two
  tori once `3 s + 4 R + 4 a (J + 1) ≤ 4 N` (`valMinAbs_sub_eq_valMinAbs_chartSite_sub`,
  `torusSupDist_le_torusSupDist_chartSite`, `torusDist_le_torusDist_chartSite`). The polymer
  objects of the cube use FBM1's window `J = ⌊3 (s / a) / 2⌋`; at the sup range `R = a` of the
  blocked operator FBM1's `M > 4 L` is the window condition (`window_of_four_mul_lt`).
* `chartFold`: the fold of the auxiliary torus onto its chamber (FBM1 §3.3), coordinatewise
  `ZMod.reflectFold`. `chartSite ∘ chartFold` sends a unit step to a unit step, a reversed unit
  step, or one site (`chartSite_chartFold_add_single`).
* `chartFoldLinkField`: the pullback `A ↦ A^W` of a link field by the fold, with the phase one on
  the links that the fold collapses. It pulls pure gauges back to pure gauges
  (`chartFoldLinkField_gaugeLinkField`), is multiplicative (`chartFoldLinkField_mul`), reads the
  link field only over the images of the fold (`chartFoldLinkField_congr`), and does not increase
  distances of `U(1)` link fields (`norm_chartFoldLinkField_sub_le`).

## References

* FBM1: *Chamber fermion locality and local integration*, §3.3,
  (local-small-gauge)–(local-left-identity).
-/

@[expose] public section

noncomputable section

open Finset Function LatticeGauge

/-! ### Aligned blocks of a torus -/

namespace ZMod

/-- **Aligned blocks and integer lifts**: for `b ∣ N` and integers `t, t'` with
`|t - t'| + b ≤ N`, the sites `t, t'` of `ℤ/N` lie in one aligned block of side `b` iff
`⌊t / b⌋ = ⌊t' / b⌋`. -/
theorem val_intCast_div_eq_iff {N b : ℕ} [NeZero N] (hb : 0 < b) (hbN : b ∣ N) {t t' : ℤ}
    (h : |t - t'| + b ≤ N) :
    (t : ZMod N).val / b = (t' : ZMod N).val / b ↔ t / b = t' / b := by
  obtain ⟨M, hM⟩ := hbN
  have hbz : (0 : ℤ) < b := by exact_mod_cast hb
  have hN0 : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  have hNM : (N : ℤ) = b * M := by exact_mod_cast hM
  have hM0 : (0 : ℤ) < M := pos_of_mul_pos_right (hNM ▸ hN0) hbz.le
  have key : ∀ x : ℤ, ((((x : ZMod N).val / b : ℕ) : ℤ) = x % N / b) ∧
      x / b = x % N / b + M * (x / N) ∧ 0 ≤ x % N / b ∧ x % N / b < M := fun x ↦ by
    refine ⟨?_, ?_, Int.ediv_nonneg (Int.emod_nonneg _ hN0.ne') hbz.le, ?_⟩
    · rw [Int.natCast_div, ZMod.val_intCast]
    · conv_lhs => rw [← Int.emod_add_mul_ediv x N]
      rw [hNM, mul_assoc, Int.add_mul_ediv_left _ _ hbz.ne']
    · refine Int.ediv_lt_of_lt_mul hbz ?_
      rw [mul_comm, ← hNM]
      exact Int.emod_lt_of_pos _ hN0
  obtain ⟨h1, h2, h3, h4⟩ := key t
  obtain ⟨h1', h2', h3', h4'⟩ := key t'
  rw [← Nat.cast_inj (R := ℤ), h1, h1', h2, h2']
  constructor
  · intro he
    have hr := Int.emod_add_mul_ediv (t % N) b
    have hr' := Int.emod_add_mul_ediv (t' % N) b
    rw [he] at hr
    have hq := Int.emod_lt_of_pos (t % N) hbz
    have hq' := Int.emod_lt_of_pos (t' % N) hbz
    have hq0 := Int.emod_nonneg (t % N) hbz.ne'
    have hq0' := Int.emod_nonneg (t' % N) hbz.ne'
    have ht := Int.emod_add_mul_ediv t N
    have ht' := Int.emod_add_mul_ediv t' N
    have habs1 := le_abs_self (t - t')
    have habs2 := neg_abs_le (t - t')
    have hj : t / N = t' / N := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h5 := mul_le_mul_of_nonneg_left (show t / N + 1 ≤ t' / N by omega) hN0.le
        rw [mul_add, mul_one] at h5
        linarith
      · have h5 := mul_le_mul_of_nonneg_left (show t' / N + 1 ≤ t / N by omega) hN0.le
        rw [mul_add, mul_one] at h5
        linarith
    rw [he, hj]
  · intro he
    have hj : t / N = t' / N := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h5 := mul_le_mul_of_nonneg_left (show t / N + 1 ≤ t' / N by omega) hM0.le
        rw [mul_add, mul_one] at h5
        linarith
      · have h5 := mul_le_mul_of_nonneg_left (show t' / N + 1 ≤ t / N by omega) hM0.le
        rw [mul_add, mul_one] at h5
        linarith
    rw [hj] at he
    linarith

end ZMod

namespace LatticeGauge

/-- The sup-norm distance of the torus is at most its `ℓ¹` distance. -/
theorem torusSupDist_le_torusDist {ι : Type*} [Fintype ι] {n : ℕ} (x y : ι → ZMod n) :
    (ZMod.torusSupDist x y : ℝ) ≤ torusDist x y := by
  have h : ZMod.torusSupDist x y ≤ ∑ ν, (x ν - y ν).valMinAbs.natAbs :=
    Finset.sup_le fun ν _ ↦ Finset.single_le_sum
      (f := fun ν ↦ (x ν - y ν).valMinAbs.natAbs) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ν)
  have h' := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h'
  exact h'

end LatticeGauge

namespace AffineSignedPerm

/-! ### Aligned blocks -/

section Blocks

variable {ι : Type*} {N : ℕ} {B : Type*}

/-- **The aligned blocks of side `a`** of the torus `(ℤ/N)^ι`: `a ∣ N`, and `β x = β x'` iff
`⌊x_ν / a⌋ = ⌊x'_ν / a⌋` for every `ν` in the coordinates `0 ≤ x_ν < N`, the fibres of
`torusBlockIndex a (N / a)` (FBM1 §3.1: the blocks `Δ_z`, `E_{z'}` of the lattice). -/
def IsTorusBlocks (a : ℕ) (β : (ι → ZMod N) → B) : Prop :=
  a ∣ N ∧ ∀ x x', β x = β x' ↔ ∀ ν, (x ν).val / a = (x' ν).val / a

/-- **Nested aligned blocks**: the blocks of side `ℓ` refine those of side `L ℓ`. -/
theorem IsTorusBlocks.nest {B₁ : Type*} {L ℓ : ℕ} {β : (ι → ZMod N) → B}
    {β₁ : (ι → ZMod N) → B₁} (hβ : IsTorusBlocks (L * ℓ) β) (hβ₁ : IsTorusBlocks ℓ β₁)
    {x x' : ι → ZMod N} (h : β₁ x = β₁ x') : β x = β x' :=
  (hβ.2 x x').2 fun ν ↦ by
    rw [mul_comm, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, (hβ₁.2 x x').1 h ν]

end Blocks

section Cubes

variable {n N : ℕ} [NeZero N] {B : Type*}
  {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}

/-- **The aligned blocks are photon cubes**: the block of `x` is the cube of side `a` at the
corner `a ⌊x / a⌋`, embedded injectively. -/
theorem IsTorusBlocks.exists_photonCube [DecidableEq B] {a : ℕ} (ha : 0 < a)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks a β) (x : Fin (n + 1) → ZMod N) :
    ∃ k₀, Injective (photonCubeSite p k₀ a) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ a := by
  obtain ⟨⟨M, hM⟩, hβ⟩ := hβ
  have hN := NeZero.pos N
  have hsite : ∀ i : Fin (n + 1) → Fin a, ∀ ν,
      (photonCubeSite p (fun ν ↦ ((a * ((x ν).val / a) : ℕ) : ZMod N)) a i ν).val =
        a * ((x ν).val / a) + i ν := fun i ν ↦ by
    have hq : (x ν).val / a < M := by
      rw [Nat.div_lt_iff_lt_mul ha, mul_comm, ← hM]
      exact (x ν).val_lt
    have hlt : a * ((x ν).val / a) + i ν < N := by
      have h1 := (i ν).2
      calc a * ((x ν).val / a) + i ν < a * ((x ν).val / a) + a := by omega
        _ = a * ((x ν).val / a + 1) := by ring
        _ ≤ a * M := Nat.mul_le_mul_left a hq
        _ = N := hM.symm
    simp only [photonCubeSite, apply_eq_intCast_of_single hp, Pi.add_apply]
    rw [show ((a * ((x ν).val / a) : ℕ) : ZMod N) + (((i ν : ℕ) : ℤ) : ZMod N) =
      ((a * ((x ν).val / a) + i ν : ℕ) : ZMod N) by push_cast; ring, ZMod.val_natCast,
      Nat.mod_eq_of_lt hlt]
  refine ⟨fun ν ↦ ((a * ((x ν).val / a) : ℕ) : ZMod N),
    fun i j hij ↦ funext fun ν ↦ Fin.ext ?_, ?_⟩
  · have := congrArg (fun z ↦ (z ν).val) hij
    simp only [hsite] at this
    omega
  · ext x'
    simp only [mem_filter, mem_univ, true_and, photonCube, mem_image, hβ]
    constructor
    · intro hx'
      refine ⟨fun ν ↦ ⟨(x' ν).val % a, Nat.mod_lt _ ha⟩, funext fun ν ↦ ZMod.val_injective _ ?_⟩
      rw [hsite, ← hx' ν]
      exact Nat.div_add_mod _ _
    · rintro ⟨i, rfl⟩ ν
      rw [hsite, Nat.mul_add_div ha, Nat.div_eq_of_lt (i ν).2, add_zero]

/-- The aligned blocks of side `a` of `(ℤ/N)^(n+1)` have `a^(n+1)` sites. -/
theorem IsTorusBlocks.card_filter [DecidableEq B] {a : ℕ} (ha : 0 < a)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {β : (Fin (n + 1) → ZMod N) → B}
    (hβ : IsTorusBlocks a β) (x : Fin (n + 1) → ZMod N) :
    #({x' | β x' = β x} : Finset _) = a ^ (n + 1) := by
  obtain ⟨k₀, hinj, he⟩ := hβ.exists_photonCube ha hp x
  rw [he, photonCube, card_image_of_injective _ hinj, card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

end Cubes

/-! ### The chart of the auxiliary torus -/

section Chart

open CubicalCell

variable {n K : ℕ}

/-- **The width of the chamber of the auxiliary torus** with `J` blocks of side `a` on each side of
the middle block: `a (2 J + 1)`, an odd number of aligned blocks. Around a centre of any residue mod
`a` it contains the offsets `|d| ≤ a J` and lies in `|d| < a (J + 1)`
(`abs_chartOffset_lt_of_mem`). FBM1 §3.3 takes the enlarged cube `W_□` of side `3M`: `J` with
`a (2 J + 1) = 3 s` (`chartWidth_three_mul_div_two`). -/
def chartWidth (a J : ℕ) : ℕ := a * (2 * J + 1)

/-- **The side of the auxiliary torus**: twice the width of its chamber, as FBM1 §3.3 folds the
torus of side `6M` onto the enlarged cube of side `3M`. It does not depend on `N`. -/
def chartSide (a J : ℕ) : ℕ := 2 * chartWidth a J

instance (a J : ℕ) [NeZero a] : NeZero (chartWidth a J) :=
  ⟨Nat.mul_ne_zero (NeZero.ne a) (by omega)⟩

instance (a J : ℕ) [NeZero a] : NeZero (chartSide a J) :=
  ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne _)⟩

/-- **The offset of a site of the auxiliary torus** from the centre `z_k = s k + ⌊s/2⌋` of the
cube `k`: `d(y) = y - (z_k mod a) - a J` in the coordinates `0 ≤ y < 2 w`, `w = chartWidth a J`.
The chamber `y < w` lies over the `2 J + 1` aligned blocks of side `a` around the block of the
centre. -/
def chartOffset (a J s : ℕ) (k : Fin (n + 1) → ZMod K)
    (y : Fin (n + 1) → ZMod (chartSide a J)) : Fin (n + 1) → ℤ :=
  fun ν ↦ ((y ν).val : ℤ) - (((s * (k ν).val + s / 2) % a : ℕ) : ℤ) - ((a * J : ℕ) : ℤ)

/-- **The chart of the auxiliary torus**: `y` lies over the site `z_k + d(y)`,
`z_k = s k + ⌊s/2⌋`. -/
def chartSite {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X) (a J s : ℕ)
    (k : Fin (n + 1) → ZMod K) (y : Fin (n + 1) → ZMod (chartSide a J)) : X :=
  p fun ν ↦ ((s * (k ν).val + s / 2 : ℕ) : ℤ) + chartOffset a J s k y ν

/-- **The chamber of the chart** (the positive chamber of the auxiliary torus): the sites
with `y_ν < w` and `y_ν < N`, on which the chart is injective (`injOn_chartSite`). -/
def chartWindow (N a J : ℕ) [NeZero a] : Finset (Fin (n + 1) → ZMod (chartSide a J)) :=
  {y | ∀ ν, (y ν).val < chartWidth a J ∧ (y ν).val < N}

/-- **The fold of the auxiliary torus onto its chamber** (FBM1 §3.3, "fold its photon coordinates
across the planes at multiples of `3M`", here of `w`): every coordinate is reflected into
`0 ≤ y_ν < w`. -/
def chartFold (a J : ℕ) (y : Fin (n + 1) → ZMod (chartSide a J)) :
    Fin (n + 1) → ZMod (chartSide a J) :=
  fun ν ↦ ZMod.reflectFold (chartWidth a J) (y ν)

theorem dvd_chartWidth {a b : ℕ} (J : ℕ) (h : b ∣ a) : b ∣ chartWidth a J :=
  h.trans (dvd_mul_right a _)

theorem dvd_chartSide {a b : ℕ} (J : ℕ) (h : b ∣ a) : b ∣ chartSide a J :=
  (dvd_chartWidth J h).mul_left 2

variable {N : ℕ} [NeZero N] {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)} {a J s : ℕ}
  [NeZero a] {k : Fin (n + 1) → ZMod K}

omit [NeZero N] [NeZero a] in
theorem chartSite_apply (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (y : Fin (n + 1) → ZMod (chartSide a J)) (ν : Fin (n + 1)) :
    chartSite p a J s k y ν =
      cubeCorner s N (k ν) + ((s / 2 : ℕ) : ZMod N) + (chartOffset a J s k y ν : ZMod N) := by
  rw [chartSite, apply_eq_intCast_of_single hp, cubeCorner]
  simp only [Int.cast_add, Int.cast_natCast, Nat.cast_add]

omit [NeZero N] [NeZero a] in
theorem val_eq_chartOffset_add (y : Fin (n + 1) → ZMod (chartSide a J)) (ν : Fin (n + 1)) :
    ((y ν).val : ℤ) = chartOffset a J s k y ν + (((s * (k ν).val + s / 2) % a : ℕ) : ℤ) +
      ((a * J : ℕ) : ℤ) := by
  simp only [chartOffset]
  ring

omit [NeZero N] [NeZero a] in
/-- **The chamber of an aligned window lies in the three cubes around the cube**: for blocks of
side `a ∣ s` with `a J ≤ s + a ⌊⌊s/2⌋/a⌋` and `a ⌊⌊s/2⌋/a⌋ + a (J + 1) ≤ 2 s` (FBM1's window:
`chartBounds_three_mul_div_two`), a chamber site lies at `-s ≤ ⌊s/2⌋ + d < 2 s` from the corner
`s k`. -/
theorem chartOffset_mem_Ico_of_dvd (hdvd : a ∣ s) (h1 : a * J ≤ s + a * (s / 2 / a))
    (h2 : a * (s / 2 / a) + a * (J + 1) ≤ 2 * s) {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : ∀ ν, (y ν).val < chartWidth a J) (ν : Fin (n + 1)) :
    -(s : ℤ) ≤ ((s / 2 : ℕ) : ℤ) + chartOffset a J s k y ν ∧
      ((s / 2 : ℕ) : ℤ) + chartOffset a J s k y ν < 2 * s := by
  have e1 : (s * (k ν).val + s / 2) % a = s / 2 % a := by
    obtain ⟨c, hc⟩ := hdvd.mul_right (k ν).val; rw [hc, Nat.mul_add_mod]
  have hH : s / 2 = a * (s / 2 / a) + s / 2 % a := (Nat.div_add_mod _ _).symm
  have i3 : ((y ν).val : ℤ) = chartOffset a J s k y ν + ((s / 2 % a : ℕ) : ℤ) +
      ((a * J : ℕ) : ℤ) := by
    rw [← e1]; exact val_eq_chartOffset_add y ν
  have iH : ((s / 2 : ℕ) : ℤ) = ((a * (s / 2 / a) : ℕ) : ℤ) + ((s / 2 % a : ℕ) : ℤ) := by
    exact_mod_cast hH
  have iy : ((y ν).val : ℤ) < 2 * ((a * J : ℕ) : ℤ) + a := by
    have : (y ν).val < 2 * (a * J) + a := (hy ν).trans_eq (by rw [chartWidth]; ring)
    exact_mod_cast this
  have iy0 : (0 : ℤ) ≤ (y ν).val := Nat.cast_nonneg _
  have i1 : ((a * J : ℕ) : ℤ) ≤ s + ((a * (s / 2 / a) : ℕ) : ℤ) := by exact_mod_cast h1
  have i2 : ((a * (s / 2 / a) : ℕ) : ℤ) + ((a * J : ℕ) : ℤ) + a ≤ 2 * s := by
    have : a * (s / 2 / a) + a * J + a ≤ 2 * s := by rw [add_assoc, ← mul_add_one]; exact h2
    exact_mod_cast this
  generalize chartOffset a J s k y ν = D at *
  generalize ((a * J : ℕ) : ℤ) = AJ at *
  generalize ((a * (s / 2 / a) : ℕ) : ℤ) = Q at *
  generalize ((s / 2 % a : ℕ) : ℤ) = R at *
  generalize ((s / 2 : ℕ) : ℤ) = H at *
  generalize ((y ν).val : ℤ) = Y at *
  omega

theorem chartSide_eq (a J : ℕ) : chartSide a J = 2 * chartWidth a J := rfl

omit [NeZero N] [NeZero a] in
/-- **The chart is a translation**: sites whose coordinates differ by `v` have offsets and images
differing by `v`. -/
theorem chartSite_eq_add_of_val {X : Type*} [AddCommGroup X] (q : (Fin (n + 1) → ℤ) →+ X)
    {y y' : Fin (n + 1) → ZMod (chartSide a J)} {v : Fin (n + 1) → ℤ}
    (h : ∀ ν, ((y' ν).val : ℤ) = (y ν).val + v ν) :
    chartOffset a J s k y' = chartOffset a J s k y + v ∧
      chartSite q a J s k y' = chartSite q a J s k y + q v := by
  have hd : chartOffset a J s k y' = chartOffset a J s k y + v := funext fun ν ↦ by
    simp only [chartOffset, Pi.add_apply, h ν]
    ring
  refine ⟨hd, ?_⟩
  rw [chartSite, chartSite, hd, ← map_add]
  congr 1
  funext ν
  simp only [Pi.add_apply]
  ring

/-- **The width of the chamber**: `w = 2 a J + a`. -/
theorem chartWidth_eq (a J : ℕ) : chartWidth a J = 2 * (a * J) + a := by
  simp only [chartWidth]; ring

/-- **The embedding condition**: the chamber and one more block have width `2 a (J + 1)`; the
chamber embeds in `ℤ/N` with offsets `|d| < a (J + 1) ≤ N / 2` once `2 a (J + 1) ≤ N`. -/
theorem chartWidth_add_eq (a J : ℕ) : chartWidth a J + a = 2 * (a * (J + 1)) := by
  simp only [chartWidth]; ring

/-- **FBM1's window** (§3.3, `W_□ = {|c - z_□|_∞ < 3M/2}`): for `a ∣ s` with `s / a` odd, the
`3 s / a` aligned blocks around the middle block, `J = ⌊3 (s / a) / 2⌋`, have width `3 s`. -/
theorem chartWidth_three_mul_div_two (hdvd : a ∣ s) (hodd : Odd (s / a)) :
    chartWidth a (3 * (s / a) / 2) = 3 * s := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [Nat.mul_div_cancel_left q (NeZero.pos a)] at hodd ⊢
  obtain ⟨t, rfl⟩ := hodd
  rw [show 3 * (2 * t + 1) / 2 = 3 * t + 1 by omega, chartWidth]
  ring

/-- **FBM1's margin gives the window condition** at FBM1's window with the sup range `a` of the
blocked operator: `M > 4 L` (FBM1 (main-locality-conditions); §3.3: the photon sites "lie within
`3M/4 + L` of `z_□`. If `M > 4L`, both lie in `W_□^-`") is `4 a < s`. -/
theorem window_of_four_mul_lt (hdvd : a ∣ s) (hodd : Odd (s / a)) (h4 : 4 * a < s) :
    3 * s + 4 * a + 3 ≤ 4 * (a * (3 * (s / a) / 2)) := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [Nat.mul_div_cancel_left q (NeZero.pos a)] at hodd ⊢
  obtain ⟨t, rfl⟩ := hodd
  rw [show 3 * (2 * t + 1) / 2 = 3 * t + 1 by omega]
  have e1 : a * (2 * t + 1) = 2 * (a * t) + a := by ring
  have e2 : a * (3 * t + 1) = 3 * (a * t) + a := by ring
  omega

/-- **FBM1's window is the three cubes around the cube**: for `a ∣ s` with `s / a` odd, the window
`J = ⌊3 (s / a) / 2⌋` meets the bounds of `chartSite_mem_cubeSites_of_dvd` with equality: around
the centre block `s k + a ⌊⌊s/2⌋/a⌋` its `2 J + 1 = 3 s / a` blocks are `[s k - s, s k + 2 s)`. -/
theorem chartBounds_three_mul_div_two (hdvd : a ∣ s) (hodd : Odd (s / a)) :
    a * (3 * (s / a) / 2) ≤ s + a * (s / 2 / a) ∧
      a * (s / 2 / a) + a * (3 * (s / a) / 2 + 1) ≤ 2 * s := by
  have ha := NeZero.pos a
  obtain ⟨q, rfl⟩ := hdvd
  rw [Nat.mul_div_cancel_left q ha] at hodd ⊢
  obtain ⟨t, rfl⟩ := hodd
  have h1 : a * (2 * t + 1) / 2 / a = t := by
    rw [show a * (2 * t + 1) = 2 * (a * t) + a by ring, Nat.mul_add_div (by norm_num : 0 < 2),
      Nat.mul_add_div ha, Nat.div_eq_of_lt (Nat.div_lt_self ha (by norm_num)), add_zero]
  rw [h1, show 3 * (2 * t + 1) / 2 = 3 * t + 1 by omega]
  exact ⟨le_of_eq (by ring), le_of_eq (by ring)⟩

/-- **FBM1's window embeds once `3 s + a ≤ N`**: for `a ∣ s` with `s / a` odd, the chamber of the
window `J = ⌊3 (s / a) / 2⌋` and one more block have width `2 a (J + 1) = 3 s + a`. -/
theorem two_mul_mul_three_mul_div_two_add_one (hdvd : a ∣ s) (hodd : Odd (s / a)) :
    2 * (a * (3 * (s / a) / 2 + 1)) = 3 * s + a := by
  rw [← chartWidth_add_eq, chartWidth_three_mul_div_two hdvd hodd]

/-- **The window condition at FBM1's window**: for `a ∣ s` with `s / a` odd, the deep sites
`4 |d| < 3 s` with a margin `R`, `4 R + 2 a + 3 ≤ 3 s`, lie in the window `J = ⌊3 (s / a) / 2⌋`:
`3 s + 4 R + 3 ≤ 4 a J`. -/
theorem window_three_mul_div_two (hdvd : a ∣ s) (hodd : Odd (s / a)) {R : ℕ}
    (h : 4 * R + 2 * a + 3 ≤ 3 * s) : 3 * s + 4 * R + 3 ≤ 4 * (a * (3 * (s / a) / 2)) := by
  have e := two_mul_mul_three_mul_div_two_add_one hdvd hodd
  rw [show a * (3 * (s / a) / 2 + 1) = a * (3 * (s / a) / 2) + a by ring] at e
  generalize a * (3 * (s / a) / 2) = X at e ⊢
  omega

omit [NeZero a] in
/-- **A torus of side `N = s K` with `3 s + a ≤ N` holds at least three cubes per axis.** -/
theorem three_le_of_three_mul_add_le {K' : ℕ} (hNK : s * K' = N) (h : 3 * s + a ≤ N) :
    3 ≤ K' := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne N (by rw [← hNK, h0, zero_mul])
  by_contra hK
  have : s * K' ≤ s * 2 := Nat.mul_le_mul_left s (by omega)
  omega

/-- **FBM1's parameters meet the window hypotheses** (witness). FBM1 fixes an odd `L ≥ 5`
(l.154), cubes of side `M ≥ L²` a power of `L`, `M = L ^ j` with `2 ≤ j` (l.253), and a torus of
side `ℓ = t L M` with `t ≥ 13` (l.254, also l.2399–2400). In lattice units of the unit blocks of
side `ℓ₁`, the blocks of side `a = L ℓ₁` divide the cubes of side `s = M ℓ₁`, `s / a = L ^ (j - 1)`
is odd (FBM1 l.1102: `3M / (L^j η_k)` is odd), `4 a < s` (FBM1 (main-locality-conditions),
l.291: `M > 4 L`), and the torus of side `N = ℓ ℓ₁` holds FBM1's window: `3 s + a ≤ N`. -/
theorem window_hypotheses_of_pow {L j t ℓ₁ : ℕ} (hL : Odd L) (hL5 : 5 ≤ L) (hj : 2 ≤ j)
    (ht : 13 ≤ t) (hℓ₁ : 0 < ℓ₁) :
    L * ℓ₁ ∣ L ^ j * ℓ₁ ∧ Odd (L ^ j * ℓ₁ / (L * ℓ₁)) ∧ 4 * (L * ℓ₁) < L ^ j * ℓ₁ ∧
      3 * (L ^ j * ℓ₁) + L * ℓ₁ ≤ t * (L * (L ^ j * ℓ₁)) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hL0 : 0 < L := by omega
  have hq : L ^ (i + 1) * ℓ₁ = L * ℓ₁ * L ^ i := by ring
  have hLi : L ≤ L ^ i := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ i := Nat.pow_le_pow_right hL0 (by omega)
  have ha : 0 < L * ℓ₁ := Nat.mul_pos hL0 hℓ₁
  rw [hq, Nat.mul_div_cancel_left _ ha]
  refine ⟨dvd_mul_right _ _, hL.pow, ?_, ?_⟩
  · generalize L * ℓ₁ = A at ha ⊢
    nlinarith
  · generalize L * ℓ₁ = A at ha ⊢
    generalize L ^ i = P at hLi ⊢
    have h4 : 4 ≤ t * L := by nlinarith
    have hP : A ≤ A * P := Nat.le_mul_of_pos_right A (by omega)
    calc 3 * (A * P) + A ≤ 4 * (A * P) := by omega
      _ ≤ t * L * (A * P) := Nat.mul_le_mul_right _ h4
      _ = t * (L * (A * P)) := by ring

omit [NeZero N] in
/-- **The chamber lies over the offsets `|d| < a (J + 1)`** on `y_ν < w`. -/
theorem abs_chartOffset_lt_of_lt {y : Fin (n + 1) → ZMod (chartSide a J)}
    {ν : Fin (n + 1)} (hy : (y ν).val < chartWidth a J) :
    |chartOffset a J s k y ν| < a * (J + 1) := by
  have hr : ((((s * (k ν).val + s / 2) % a : ℕ) : ℤ)) < a := by
    exact_mod_cast Nat.mod_lt _ (NeZero.pos a)
  have hr0 : (0 : ℤ) ≤ (((s * (k ν).val + s / 2) % a : ℕ) : ℤ) := Nat.cast_nonneg _
  have e := val_eq_chartOffset_add (s := s) (k := k) y ν
  have hy' : ((y ν).val : ℤ) < chartWidth a J := by exact_mod_cast hy
  have hy0 : (0 : ℤ) ≤ (y ν).val := Nat.cast_nonneg _
  rw [chartWidth_eq] at hy'
  rw [Nat.cast_mul] at e
  push_cast at hy' ⊢
  rw [abs_lt, mul_add, mul_one]
  constructor <;> linarith

omit [NeZero N] in
theorem abs_chartOffset_lt_of_mem {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : y ∈ chartWindow N a J) (ν : Fin (n + 1)) : |chartOffset a J s k y ν| < a * (J + 1) := by
  simp only [chartWindow, mem_filter, mem_univ, true_and] at hy
  exact abs_chartOffset_lt_of_lt (hy ν).1

omit [NeZero N] in
/-- **The chamber does not depend on the volume** once `w ≤ N`. -/
theorem mem_chartWindow_iff (hN : chartWidth a J ≤ N) (y : Fin (n + 1) → ZMod (chartSide a J)) :
    y ∈ chartWindow N a J ↔ ∀ ν, (y ν).val < chartWidth a J := by
  simp only [chartWindow, mem_filter, mem_univ, true_and]
  exact forall_congr' fun ν ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.trans_le hN⟩⟩

omit [NeZero N] in
/-- **The chart is injective on its chamber.** -/
theorem injOn_chartSite (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) :
    Set.InjOn (chartSite p a J s k) (chartWindow (n := n) N a J : Set _) := by
  intro y hy y' hy' he
  simp only [mem_coe, chartWindow, mem_filter, mem_univ, true_and] at hy hy'
  funext ν
  have h1 := congrFun he ν
  rw [chartSite_apply hp, chartSite_apply hp, add_right_inj,
    ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  apply ZMod.val_injective
  have e1 := val_eq_chartOffset_add (s := s) (k := k) y ν
  have e2 := val_eq_chartOffset_add (s := s) (k := k) y' ν
  obtain ⟨c, hc⟩ := h1
  have hlt : |chartOffset a J s k y' ν - chartOffset a J s k y ν| < N := by
    have h3 : ((y ν).val : ℤ) < N := by exact_mod_cast (hy ν).2
    have h4 : ((y' ν).val : ℤ) < N := by exact_mod_cast (hy' ν).2
    rw [abs_lt]
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (y ν).val,
      Nat.cast_nonneg (α := ℤ) (y' ν).val]
  rw [hc, abs_mul, Nat.abs_cast] at hlt
  have hc1 : |c| < 1 := lt_of_mul_lt_mul_left (by linarith) (Nat.cast_nonneg N)
  rw [Int.abs_lt_one_iff.1 hc1, mul_zero, sub_eq_zero] at hc
  have : ((y ν).val : ℤ) = (y' ν).val := by linarith
  exact_mod_cast this

omit [NeZero N] in
/-- **The chart reads unit steps off the offsets** on its chamber: for `w < N` and `|v_ν| ≤ 1`,
the site of `y'` is that of `y` translated by `v` iff `d(y') = d(y) + v`. -/
theorem chartSite_eq_add_iff (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hN : chartWidth a J < N) {y y' : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : y ∈ chartWindow N a J)
    (hy' : y' ∈ chartWindow N a J) {v : Fin (n + 1) → ℤ} (hv : ∀ ν, |v ν| ≤ 1) :
    chartSite p a J s k y' = chartSite p a J s k y + p v ↔
      chartOffset a J s k y' = chartOffset a J s k y + v := by
  simp only [chartWindow, mem_filter, mem_univ, true_and] at hy hy'
  rw [funext_iff, funext_iff]
  refine forall_congr' fun ν ↦ ?_
  rw [Pi.add_apply, chartSite_apply hp, chartSite_apply hp, apply_eq_intCast_of_single hp,
    add_assoc (cubeCorner s N (k ν) + ((s / 2 : ℕ) : ZMod N)), add_right_inj, ← Int.cast_add,
    ZMod.intCast_eq_intCast_iff_dvd_sub, Pi.add_apply]
  have e1 := val_eq_chartOffset_add (s := s) (k := k) y ν
  have e2 := val_eq_chartOffset_add (s := s) (k := k) y' ν
  have h1 : ((y ν).val : ℤ) < chartWidth a J := by exact_mod_cast (hy ν).1
  have h2 : ((y' ν).val : ℤ) < chartWidth a J := by exact_mod_cast (hy' ν).1
  have h0 : (0 : ℤ) ≤ (y ν).val := Nat.cast_nonneg _
  have h0' : (0 : ℤ) ≤ (y' ν).val := Nat.cast_nonneg _
  have h3 := abs_le.1 (hv ν)
  have hw : ((chartWidth a J : ℕ) : ℤ) < N := by exact_mod_cast hN
  constructor
  · rintro ⟨c, hc⟩
    have hlt : |(N : ℤ) * c| < N := by
      rw [← hc, abs_lt]
      constructor <;> linarith
    rw [abs_mul, Nat.abs_cast] at hlt
    have hc1 : |c| < 1 := lt_of_mul_lt_mul_left (by linarith) (Nat.cast_nonneg N)
    rw [Int.abs_lt_one_iff.1 hc1, mul_zero] at hc
    linarith
  · intro h
    exact ⟨0, by rw [h]; ring⟩

/-- **A translation without wrapping** adds to the coordinates. -/
theorem val_add_torusCast {M : ℕ} [NeZero M] {y : Fin (n + 1) → ZMod M} {v : Fin (n + 1) → ℤ}
    (h : ∀ ν, 0 ≤ ((y ν).val : ℤ) + v ν ∧ ((y ν).val : ℤ) + v ν < M) (ν : Fin (n + 1)) :
    (((y + ZMod.torusCast M v) ν).val : ℤ) = (y ν).val + v ν := by
  have e : (y + ZMod.torusCast M v) ν = ((((y ν).val : ℤ) + v ν : ℤ) : ZMod M) := by
    rw [Pi.add_apply, ZMod.torusCast_apply]
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [e, ZMod.val_intCast]
  exact Int.emod_eq_of_lt (h ν).1 (h ν).2

omit [NeZero N] in
/-- **The chart maps translations without wrapping to translations.** -/
theorem chartSite_add_torusCast_of_lt {X : Type*} [AddCommGroup X] (q : (Fin (n + 1) → ℤ) →+ X)
    {y : Fin (n + 1) → ZMod (chartSide a J)} {v : Fin (n + 1) → ℤ}
    (h : ∀ ν, 0 ≤ ((y ν).val : ℤ) + v ν ∧ ((y ν).val : ℤ) + v ν < chartSide a J) :
    chartOffset a J s k (y + ZMod.torusCast _ v) = chartOffset a J s k y + v ∧
      chartSite q a J s k (y + ZMod.torusCast _ v) = chartSite q a J s k y + q v :=
  chartSite_eq_add_of_val q (val_add_torusCast h)

omit [NeZero N] [NeZero a] in
/-- The unit translations of a site of the interior of the chamber do not wrap. -/
theorem add_le_and_lt_of_interior {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : ∀ ν, 1 ≤ (y ν).val ∧ (y ν).val + 1 < chartWidth a J) {v : Fin (n + 1) → ℤ}
    (hv : ∀ ν, |v ν| ≤ 1) (ν : Fin (n + 1)) :
    0 ≤ ((y ν).val : ℤ) + v ν ∧ ((y ν).val : ℤ) + v ν < chartWidth a J := by
  have h1 : (1 : ℤ) ≤ (y ν).val := by exact_mod_cast (hy ν).1
  have h2 : ((y ν).val : ℤ) + 1 < chartWidth a J := by exact_mod_cast (hy ν).2
  have h3 := abs_le.1 (hv ν)
  constructor <;> linarith

omit [NeZero N] in
/-- **The chart maps unit translations of interior sites to unit translations.** -/
theorem chartSite_add_torusCast {X : Type*} [AddCommGroup X] (q : (Fin (n + 1) → ℤ) →+ X)
    {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : ∀ ν, 1 ≤ (y ν).val ∧ (y ν).val + 1 < chartWidth a J) {v : Fin (n + 1) → ℤ}
    (hv : ∀ ν, |v ν| ≤ 1) :
    chartSite q a J s k (y + ZMod.torusCast _ v) = chartSite q a J s k y + q v :=
  (chartSite_add_torusCast_of_lt q fun ν ↦ by
    have := add_le_and_lt_of_interior hy hv ν
    have hw : (chartWidth a J : ℤ) ≤ chartSide a J := by
      rw [chartSide_eq]; push_cast; linarith [Nat.cast_nonneg (α := ℤ) (chartWidth a J)]
    exact ⟨this.1, this.2.trans_le hw⟩).2

omit [NeZero N] in
/-- **The unit translations of an interior site stay in the chamber.** -/
theorem add_torusCast_mem_chartWindow (hN : chartWidth a J ≤ N)
    {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : ∀ ν, 1 ≤ (y ν).val ∧ (y ν).val + 1 < chartWidth a J) {v : Fin (n + 1) → ℤ}
    (hv : ∀ ν, |v ν| ≤ 1) : y + ZMod.torusCast _ v ∈ chartWindow N a J := by
  rw [mem_chartWindow_iff hN]
  intro ν
  have h := add_le_and_lt_of_interior hy hv ν
  have hw : (chartWidth a J : ℤ) ≤ chartSide a J := by
    rw [chartSide_eq]; push_cast; linarith [Nat.cast_nonneg (α := ℤ) (chartWidth a J)]
  have e := val_add_torusCast (M := chartSide a J) (y := y) (v := v) (fun ν ↦ by
    have := add_le_and_lt_of_interior hy hv ν
    exact ⟨this.1, this.2.trans_le hw⟩) ν
  have : (((y + ZMod.torusCast (chartSide a J) v : Fin (n + 1) → ZMod (chartSide a J)) ν).val :
      ℤ) < chartWidth a J := by rw [e]; exact h.2
  exact_mod_cast this

omit [NeZero N] in
/-- **The sites with `|d| + 1 ≤ a J` lie in the interior of the chamber.** -/
theorem interior_of_abs_chartOffset_add_le {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hd : ∀ ν, |chartOffset a J s k y ν| + 1 ≤ ((a * J : ℕ) : ℤ)) (ν : Fin (n + 1)) :
    1 ≤ (y ν).val ∧ (y ν).val + 1 < chartWidth a J := by
  have hr : ((((s * (k ν).val + s / 2) % a : ℕ) : ℤ)) < a := by
    exact_mod_cast Nat.mod_lt _ (NeZero.pos a)
  have hr0 : (0 : ℤ) ≤ (((s * (k ν).val + s / 2) % a : ℕ) : ℤ) := Nat.cast_nonneg _
  have e := val_eq_chartOffset_add (s := s) (k := k) y ν
  have hw : (chartWidth a J : ℤ) = 2 * ((a * J : ℕ) : ℤ) + a := by
    rw [chartWidth_eq]; push_cast; ring
  have h5 := hd ν
  have h6 := le_abs_self (chartOffset a J s k y ν)
  have h7 := neg_abs_le (chartOffset a J s k y ν)
  constructor
  · have : (1 : ℤ) ≤ (y ν).val := by linarith
    exact_mod_cast this
  · have : ((y ν).val : ℤ) + 1 < chartWidth a J := by linarith
    exact_mod_cast this

omit [NeZero N] in
/-- **The sites with `|d| + 1 ≤ a J` lie in the chamber.** -/
theorem mem_chartWindow_of_abs_chartOffset_add_le (hN : chartWidth a J ≤ N)
    {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hd : ∀ ν, |chartOffset a J s k y ν| + 1 ≤ ((a * J : ℕ) : ℤ)) : y ∈ chartWindow N a J :=
  (mem_chartWindow_iff hN y).2 fun ν ↦ by
    have := (interior_of_abs_chartOffset_add_le hd ν).2
    omega

omit [NeZero N] [NeZero a] in
/-- **The deep sites lie at distance `R + 1` inside the window**: `4 |d| < 3 s` and the window
condition `3 s + 4 R + 3 ≤ 4 a J` give `|d| + R + 1 ≤ a J`. -/
theorem abs_chartOffset_add_le_of_deep {R : ℕ} (hwin : 3 * s + 4 * R + 3 ≤ 4 * (a * J))
    {y : Fin (n + 1) → ZMod (chartSide a J)} (hy : ∀ ν, 4 * |chartOffset a J s k y ν| < 3 * s)
    (ν : Fin (n + 1)) : |chartOffset a J s k y ν| + R + 1 ≤ ((a * J : ℕ) : ℤ) := by
  have h1 := Int.add_one_le_of_lt (hy ν)
  have h2 : ((3 * s + 4 * R + 3 : ℕ) : ℤ) ≤ ((4 * (a * J) : ℕ) : ℤ) := by exact_mod_cast hwin
  push_cast at h1 h2 ⊢
  linarith

omit [NeZero N] in
/-- **The deep sites lie in the interior of the chamber** under the window condition. -/
theorem interior_of_deep {R : ℕ} (hwin : 3 * s + 4 * R + 3 ≤ 4 * (a * J))
    {y : Fin (n + 1) → ZMod (chartSide a J)} (hy : ∀ ν, 4 * |chartOffset a J s k y ν| < 3 * s)
    (ν : Fin (n + 1)) : 1 ≤ (y ν).val ∧ (y ν).val + 1 < chartWidth a J :=
  interior_of_abs_chartOffset_add_le (fun μ ↦ by
    have := abs_chartOffset_add_le_of_deep hwin hy μ
    have : (0 : ℤ) ≤ R := Nat.cast_nonneg R
    linarith) ν

omit [NeZero N] in
/-- **A deep site lies in the chamber.** -/
theorem mem_chartWindow_of_deep {R : ℕ} (hwin : 3 * s + 4 * R + 3 ≤ 4 * (a * J))
    (hN : chartWidth a J ≤ N) {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : ∀ ν, 4 * |chartOffset a J s k y ν| < 3 * s) : y ∈ chartWindow N a J :=
  (mem_chartWindow_iff hN y).2 fun ν ↦ by
    have := (interior_of_deep hwin hy ν).2
    omega

omit [NeZero N] in
/-- **The chart maps a range of offsets onto the chamber**: every site whose offset from the
centre lies in the range of the chamber is the image of a site of the chamber. -/
theorem exists_chartSite_eq (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hN : chartWidth a J ≤ N) (x : Fin (n + 1) → ZMod N)
    (hx : ∀ ν, 0 ≤ (x ν - (cubeCorner s N (k ν) + ((s / 2 : ℕ) : ZMod N))).valMinAbs +
        (((s * (k ν).val + s / 2) % a : ℕ) : ℤ) + ((a * J : ℕ) : ℤ) ∧
      (x ν - (cubeCorner s N (k ν) + ((s / 2 : ℕ) : ZMod N))).valMinAbs +
        (((s * (k ν).val + s / 2) % a : ℕ) : ℤ) + ((a * J : ℕ) : ℤ) < chartWidth a J) :
    ∃ y ∈ chartWindow N a J, chartSite p a J s k y = x ∧
      ∀ ν, chartOffset a J s k y ν =
        (x ν - (cubeCorner s N (k ν) + ((s / 2 : ℕ) : ZMod N))).valMinAbs := by
  set d := fun ν ↦ (x ν - (cubeCorner s N (k ν) + ((s / 2 : ℕ) : ZMod N))).valMinAbs with hd
  set y : Fin (n + 1) → ZMod (chartSide a J) := fun ν ↦
    ((d ν + (((s * (k ν).val + s / 2) % a : ℕ) : ℤ) + ((a * J : ℕ) : ℤ) : ℤ) :
      ZMod (chartSide a J)) with hydef
  have hw : (chartWidth a J : ℤ) ≤ chartSide a J := by
    rw [chartSide_eq]; push_cast; linarith [Nat.cast_nonneg (α := ℤ) (chartWidth a J)]
  have hval : ∀ ν, ((y ν).val : ℤ) = d ν + (((s * (k ν).val + s / 2) % a : ℕ) : ℤ) +
      ((a * J : ℕ) : ℤ) := fun ν ↦ by
    rw [hydef, ZMod.val_intCast]
    exact Int.emod_eq_of_lt (hx ν).1 ((hx ν).2.trans_le hw)
  have hoff : ∀ ν, chartOffset a J s k y ν = d ν := fun ν ↦ by
    have := val_eq_chartOffset_add (s := s) (k := k) y ν
    linarith [hval ν]
  refine ⟨y, (mem_chartWindow_iff hN y).2 fun ν ↦ ?_, funext fun ν ↦ ?_, hoff⟩
  · have : ((y ν).val : ℤ) < chartWidth a J := by rw [hval ν]; exact (hx ν).2
    exact_mod_cast this
  · rw [chartSite_apply hp, hoff, hd, ZMod.coe_valMinAbs, add_sub_cancel]

omit [NeZero N] in
/-- **Every site within `s - 2 a` of the centre is the image of an interior site of the
chamber.** -/
theorem exists_chartSite_eq_of_le (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (hN : chartWidth a J ≤ N) (x : Fin (n + 1) → ZMod N)
    (hx : ∀ ν, circleDist (x ν - (cubeCorner s N (k ν) + ((s / 2 : ℕ) : ZMod N))) ≤ a * J) :
    ∃ y ∈ chartWindow N a J, chartSite p a J s k y = x ∧
      ∀ ν, chartOffset a J s k y ν =
        (x ν - (cubeCorner s N (k ν) + ((s / 2 : ℕ) : ZMod N))).valMinAbs := by
  refine exists_chartSite_eq hp hN x fun ν ↦ ?_
  have hr : ((((s * (k ν).val + s / 2) % a : ℕ) : ℤ)) < a := by
    exact_mod_cast Nat.mod_lt _ (NeZero.pos a)
  have hr0 : (0 : ℤ) ≤ (((s * (k ν).val + s / 2) % a : ℕ) : ℤ) := Nat.cast_nonneg _
  have h4 : ((circleDist (x ν - (cubeCorner s N (k ν) + ((s / 2 : ℕ) : ZMod N))) : ℕ) : ℤ) ≤
      ((a * J : ℕ) : ℤ) := by exact_mod_cast hx ν
  rw [circleDist, Int.natCast_natAbs] at h4
  have hw : (chartWidth a J : ℤ) = 2 * ((a * J : ℕ) : ℤ) + a := by
    rw [chartWidth_eq]; push_cast; ring
  have h5 := le_abs_self (x ν - (cubeCorner s N (k ν) + ((s / 2 : ℕ) : ZMod N))).valMinAbs
  have h6 := neg_abs_le (x ν - (cubeCorner s N (k ν) + ((s / 2 : ℕ) : ZMod N))).valMinAbs
  constructor <;> linarith

/-- **The natural absolute value of the centred lift is at most that of any lift.** -/
theorem _root_.ZMod.natAbs_valMinAbs_intCast_le {M : ℕ} [NeZero M] (z : ℤ) :
    ((z : ZMod M).valMinAbs).natAbs ≤ z.natAbs :=
  ZMod.natAbs_min_of_le_div_two M _ _ (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)

omit [NeZero N] in
/-- The coordinate differences on the chamber are the offset differences. -/
theorem valMinAbs_sub_eq_chartOffset_sub {y y' : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : y ∈ chartWindow N a J) (hy' : y' ∈ chartWindow N a J) (ν : Fin (n + 1)) :
    (y ν - y' ν).valMinAbs = chartOffset a J s k y ν - chartOffset a J s k y' ν := by
  simp only [chartWindow, mem_filter, mem_univ, true_and] at hy hy'
  have h3 : ((y ν).val : ℤ) < chartWidth a J := by exact_mod_cast (hy ν).1
  have h4 : ((y' ν).val : ℤ) < chartWidth a J := by exact_mod_cast (hy' ν).1
  have h0 : (0 : ℤ) ≤ (y ν).val := Nat.cast_nonneg _
  have h0' : (0 : ℤ) ≤ (y' ν).val := Nat.cast_nonneg _
  have hT : ((chartSide a J : ℕ) : ℤ) = 2 * chartWidth a J := by rw [chartSide_eq]; push_cast; ring
  have e1 := val_eq_chartOffset_add (s := s) (k := k) y ν
  have e2 := val_eq_chartOffset_add (s := s) (k := k) y' ν
  have : chartOffset a J s k y ν - chartOffset a J s k y' ν = ((y ν).val : ℤ) - (y' ν).val := by
    linarith
  rw [ZMod.valMinAbs_spec]
  refine ⟨?_, ⟨by linarith, by linarith⟩⟩
  rw [this]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- **The chart does not increase distances** on its chamber. -/
theorem torusDist_chartSite_le (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {y y' : Fin (n + 1) → ZMod (chartSide a J)} (hy : y ∈ chartWindow N a J)
    (hy' : y' ∈ chartWindow N a J) :
    torusDist (chartSite p a J s k y) (chartSite p a J s k y') ≤ torusDist y y' := by
  refine sum_le_sum fun ν _ ↦ ?_
  rw [valMinAbs_sub_eq_chartOffset_sub hy hy', chartSite_apply hp, chartSite_apply hp,
    add_sub_add_left_eq_sub, ← Int.cast_sub]
  exact_mod_cast ZMod.natAbs_valMinAbs_intCast_le _

omit [NeZero a] in
/-- **The chart maps aligned blocks to aligned blocks**: for `b ∣ a`, `b ∣ N` and offsets closer
than `N - b`, two sites of the auxiliary torus lie in one aligned block of side `b` iff their
images do. -/
theorem val_chartSite_div_eq_iff (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {b : ℕ}
    (hb : 0 < b) (hba : b ∣ a) (hbN : b ∣ N) {y y' : Fin (n + 1) → ZMod (chartSide a J)}
    (h : ∀ ν, |chartOffset a J s k y ν - chartOffset a J s k y' ν| + b ≤ N) :
    (∀ ν, (chartSite p a J s k y ν).val / b = (chartSite p a J s k y' ν).val / b) ↔
      ∀ ν, (y ν).val / b = (y' ν).val / b := by
  refine forall_congr' fun ν ↦ ?_
  have hbz : (b : ℤ) ≠ 0 := by exact_mod_cast hb.ne'
  have hsite : ∀ z : Fin (n + 1) → ZMod (chartSide a J), chartSite p a J s k z ν =
      ((((s * (k ν).val + s / 2 : ℕ) : ℤ) + chartOffset a J s k z ν : ℤ) : ZMod N) := fun z ↦ by
    rw [chartSite, apply_eq_intCast_of_single hp]
  obtain ⟨c, hc⟩ := hba
  set T : ℕ := s * (k ν).val + s / 2 with hT
  set m : ℤ := c * (((T / a : ℕ) : ℤ) - (J : ℤ)) with hm
  have hlift : ∀ z : Fin (n + 1) → ZMod (chartSide a J),
      (T : ℤ) + chartOffset a J s k z ν = (z ν).val + b * m := fun z ↦ by
    have e := Nat.div_add_mod T a
    have e'' : (a : ℤ) * ((T : ℤ) / a) + (T : ℤ) % a = T := by exact_mod_cast e
    have hc' : (a : ℤ) = b * c := by exact_mod_cast hc
    simp only [chartOffset, hm, ← hT]
    push_cast
    linear_combination (-1 : ℤ) * e'' + ((T : ℤ) / a - (J : ℤ)) * hc'
  rw [hsite, hsite, ZMod.val_intCast_div_eq_iff hb hbN (by
    rw [show ∀ u v w : ℤ, u + v - (u + w) = v - w from fun _ _ _ ↦ by ring]; exact h ν),
    hlift, hlift, Int.add_mul_ediv_left _ _ hbz, Int.add_mul_ediv_left _ _ hbz, add_left_inj,
    ← Int.natCast_div, ← Int.natCast_div, Nat.cast_inj]

omit [NeZero N] [NeZero a] in
theorem abs_chartOffset_sub_lt_of_val_div_eq {b : ℕ} (hb : 0 < b)
    {y y' : Fin (n + 1) → ZMod (chartSide a J)} {ν : Fin (n + 1)}
    (h : (y' ν).val / b = (y ν).val / b) :
    |chartOffset a J s k y' ν - chartOffset a J s k y ν| < b := by
  have e1 := Nat.div_add_mod (y ν).val b
  have e2 := Nat.div_add_mod (y' ν).val b
  have r1 := Nat.mod_lt (y ν).val hb
  have r2 := Nat.mod_lt (y' ν).val hb
  rw [h] at e2
  have : chartOffset a J s k y' ν - chartOffset a J s k y ν = ((y' ν).val : ℤ) - (y ν).val := by
    simp only [chartOffset]
    ring
  rw [this, abs_lt]
  constructor <;> omega

omit [NeZero N] in
/-- **The chamber is a union of aligned blocks**: the aligned block of side `b ∣ a`, `b ∣ N`, of a
site of the chamber lies in the chamber. -/
theorem mem_chartWindow_of_val_div_eq {b : ℕ} (hba : b ∣ a) (hbN : b ∣ N)
    {y y' : Fin (n + 1) → ZMod (chartSide a J)} (hy : y ∈ chartWindow N a J)
    (h : ∀ ν, (y' ν).val / b = (y ν).val / b) : y' ∈ chartWindow N a J := by
  simp only [chartWindow, mem_filter, mem_univ, true_and] at hy ⊢
  intro ν
  have hbw : b ∣ chartWidth a J := hba.trans (dvd_mul_right a _)
  have key : ∀ {M : ℕ}, b ∣ M → (y ν).val < M → (y' ν).val < M := fun {M} hM hyM ↦ by
    have h1 : (y ν).val / b < M / b := Nat.div_lt_div_of_lt_of_dvd hM hyM
    by_contra hc
    have h2 := Nat.div_le_div_right (c := b) (not_lt.1 hc)
    rw [h ν] at h2
    omega
  exact ⟨key hbw (hy ν).1, key hbN (hy ν).2⟩

omit [NeZero N] in
/-- **The sites near a site of the chamber lie at their offsets**: if `|d(y)| + R ≤ a J` and
`|x - y|_∞ ≤ R` on the auxiliary torus, then `|d(x) - d(y)| ≤ |x - y|_∞` coordinatewise. -/
theorem abs_chartOffset_sub_le_of_torusSupDist_le {y x : Fin (n + 1) → ZMod (chartSide a J)}
    {R : ℕ} (hy : ∀ ν, |chartOffset a J s k y ν| + R ≤ ((a * J : ℕ) : ℤ))
    (hxy : ZMod.torusSupDist x y ≤ R) (ν : Fin (n + 1)) :
    |chartOffset a J s k x ν - chartOffset a J s k y ν| ≤ ZMod.torusSupDist x y := by
  set v : Fin (n + 1) → ℤ := fun μ ↦ (x μ - y μ).valMinAbs with hvdef
  have hvle : ∀ μ, |v μ| ≤ ZMod.torusSupDist x y := fun μ ↦ by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast ZMod.natAbs_valMinAbs_le_torusSupDist x y μ
  have hx : x = y + ZMod.torusCast _ v := by
    funext μ
    rw [Pi.add_apply, ZMod.torusCast_apply, hvdef, ZMod.coe_valMinAbs, add_sub_cancel]
  have hT : ((chartSide a J : ℕ) : ℤ) = 2 * chartWidth a J := by rw [chartSide_eq]; push_cast; ring
  have hw : (chartWidth a J : ℤ) = 2 * ((a * J : ℕ) : ℤ) + a := by
    rw [chartWidth_eq]; push_cast; ring
  have hR : (ZMod.torusSupDist x y : ℤ) ≤ R := by exact_mod_cast hxy
  have hv : ∀ μ, 0 ≤ ((y μ).val : ℤ) + v μ ∧ ((y μ).val : ℤ) + v μ < chartSide a J := fun μ ↦ by
    have hr : ((((s * (k μ).val + s / 2) % a : ℕ) : ℤ)) < a := by
      exact_mod_cast Nat.mod_lt _ (NeZero.pos a)
    have hr0 : (0 : ℤ) ≤ (((s * (k μ).val + s / 2) % a : ℕ) : ℤ) := Nat.cast_nonneg _
    have e := val_eq_chartOffset_add (s := s) (k := k) y μ
    have h5 := hy μ
    have h5' := hvle μ
    have h6 := le_abs_self (chartOffset a J s k y μ)
    have h7 := neg_abs_le (chartOffset a J s k y μ)
    have h8 := le_abs_self (v μ)
    have h9 := neg_abs_le (v μ)
    constructor <;> linarith
  conv_lhs => rw [hx, (chartSite_add_torusCast_of_lt (k := k) (ZMod.torusCast (chartSide a J))
    hv).1,
    Pi.add_apply, add_sub_cancel_left]
  exact hvle ν

omit [NeZero N] in
/-- **Short distances from a deep site are the same on the two tori**, coordinatewise: if
`4 |d(y)| < 3 s`, `y'` lies in the chamber and the images are within sup distance `R`, then under
the window condition `3 s + 3 ≤ 4 a J`, `w ≤ N` and `3 s + 4 R + 4 a (J + 1) ≤ 4 N` (the offsets
of the two sites and the range stay below `N`) the coordinate differences agree. -/
theorem valMinAbs_sub_eq_valMinAbs_chartSite_sub (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {R : ℕ} (hwin : 3 * s + 3 ≤ 4 * (a * J)) (hN : chartWidth a J ≤ N)
    (hR : 3 * s + 4 * R + 4 * (a * (J + 1)) ≤ 4 * N)
    {y y' : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : ∀ ν, 4 * |chartOffset a J s k y ν| < 3 * s) (hy' : y' ∈ chartWindow N a J)
    (hd : ZMod.torusSupDist (chartSite p a J s k y) (chartSite p a J s k y') ≤ R)
    (ν : Fin (n + 1)) :
    (y ν - y' ν).valMinAbs = (chartSite p a J s k y ν - chartSite p a J s k y' ν).valMinAbs := by
  have hyW := mem_chartWindow_of_deep (R := 0) (by omega) hN hy
  rw [valMinAbs_sub_eq_chartOffset_sub hyW hy', chartSite_apply hp, chartSite_apply hp,
    add_sub_add_left_eq_sub, ← Int.cast_sub]
  set t := chartOffset a J s k y ν - chartOffset a J s k y' ν with ht
  have hcoord : (t : ZMod N).valMinAbs.natAbs ≤ R := by
    refine le_trans (le_of_eq ?_) ((ZMod.natAbs_valMinAbs_le_torusSupDist _ _ ν).trans hd)
    rw [chartSite_apply hp, chartSite_apply hp, add_sub_add_left_eq_sub, ← Int.cast_sub]
  obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (t : ZMod N).valMinAbs t N).1
    (ZMod.coe_valMinAbs _)
  have h1 : |(t : ZMod N).valMinAbs| ≤ (R : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hcoord
  have h2 := hy ν
  have h3 := abs_chartOffset_lt_of_mem (s := s) (k := k) hy' ν
  have h4 : ((3 * s + 4 * R + 4 * (a * (J + 1)) : ℕ) : ℤ) ≤ ((4 * N : ℕ) : ℤ) := by
    exact_mod_cast hR
  push_cast at h3 h4
  have e1 := le_abs_self (chartOffset a J s k y ν)
  have e2 := neg_abs_le (chartOffset a J s k y ν)
  have e3 := le_abs_self (chartOffset a J s k y' ν)
  have e4 := neg_abs_le (chartOffset a J s k y' ν)
  have e5 := le_abs_self (t : ZMod N).valMinAbs
  have e6 := neg_abs_le (t : ZMod N).valMinAbs
  have hlt : |(N : ℤ) * c| < N := by
    rw [← hc, abs_lt, ht]
    constructor <;> linarith
  rw [abs_mul, Nat.abs_cast] at hlt
  have hc1 : |c| < 1 := lt_of_mul_lt_mul_left (by linarith) (Nat.cast_nonneg N)
  rw [Int.abs_lt_one_iff.1 hc1, mul_zero, sub_eq_zero] at hc
  exact hc

omit [NeZero N] in
/-- **Short distances from a deep site are the same on the two tori** (`ℓ¹` form of
`valMinAbs_sub_eq_valMinAbs_chartSite_sub`). -/
theorem torusDist_le_torusDist_chartSite (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {R : ℕ} (hwin : 3 * s + 3 ≤ 4 * (a * J)) (hN : chartWidth a J ≤ N)
    (hR : 3 * s + 4 * R + 4 * (a * (J + 1)) ≤ 4 * N)
    {y y' : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : ∀ ν, 4 * |chartOffset a J s k y ν| < 3 * s) (hy' : y' ∈ chartWindow N a J)
    (hd : ZMod.torusSupDist (chartSite p a J s k y) (chartSite p a J s k y') ≤ R) :
    torusDist y y' ≤ torusDist (chartSite p a J s k y) (chartSite p a J s k y') :=
  sum_le_sum fun ν _ ↦ by
    rw [valMinAbs_sub_eq_valMinAbs_chartSite_sub hp hwin hN hR hy hy' hd ν]

omit [NeZero N] in
/-- **Short sup distances from a deep site are the same on the two tori** (sup form of
`valMinAbs_sub_eq_valMinAbs_chartSite_sub`). -/
theorem torusSupDist_le_torusSupDist_chartSite (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    {R : ℕ} (hwin : 3 * s + 3 ≤ 4 * (a * J)) (hN : chartWidth a J ≤ N)
    (hR : 3 * s + 4 * R + 4 * (a * (J + 1)) ≤ 4 * N)
    {y y' : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : ∀ ν, 4 * |chartOffset a J s k y ν| < 3 * s) (hy' : y' ∈ chartWindow N a J)
    (hd : ZMod.torusSupDist (chartSite p a J s k y) (chartSite p a J s k y') ≤ R) :
    ZMod.torusSupDist y y' ≤ ZMod.torusSupDist (chartSite p a J s k y) (chartSite p a J s k y') :=
  ZMod.torusSupDist_le_iff.2 fun ν ↦ by
    rw [valMinAbs_sub_eq_valMinAbs_chartSite_sub hp hwin hN hR hy hy' hd ν]
    exact ZMod.natAbs_valMinAbs_le_torusSupDist _ _ ν

/-! ### The fold of the auxiliary torus -/

omit [NeZero N] in
theorem val_chartFold_lt (y : Fin (n + 1) → ZMod (chartSide a J)) (ν : Fin (n + 1)) :
    (chartFold a J y ν).val < chartWidth a J :=
  ZMod.val_reflectFold_lt (chartSide_eq a J) (y ν)

omit [NeZero N] in
/-- **The fold maps the auxiliary torus onto its chamber.** -/
theorem chartFold_mem_chartWindow (hN : chartWidth a J ≤ N)
    (y : Fin (n + 1) → ZMod (chartSide a J)) : chartFold a J y ∈ chartWindow N a J :=
  (mem_chartWindow_iff hN _).2 fun ν ↦ val_chartFold_lt y ν

omit [NeZero N] [NeZero a] in
/-- **The fold is the identity on its chamber.** -/
theorem chartFold_of_lt {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hy : ∀ ν, (y ν).val < chartWidth a J) : chartFold a J y = y :=
  funext fun ν ↦ ZMod.reflectFold_of_lt (hy ν)

omit [NeZero N] in
theorem chartFold_of_mem {y : Fin (n + 1) → ZMod (chartSide a J)} (hy : y ∈ chartWindow N a J) :
    chartFold a J y = y :=
  chartFold_of_lt fun ν ↦ by
    simp only [chartWindow, mem_filter, mem_univ, true_and] at hy
    exact (hy ν).1

omit [NeZero N] in
/-- **The fold maps aligned blocks to aligned blocks**: two sites of one aligned block of side
`b ∣ a` fold into one aligned block. -/
theorem val_chartFold_div_eq {b : ℕ} (hb : 0 < b) (hba : b ∣ a)
    {y y' : Fin (n + 1) → ZMod (chartSide a J)} {ν : Fin (n + 1)}
    (h : (y' ν).val / b = (y ν).val / b) :
    (chartFold a J y' ν).val / b = (chartFold a J y ν).val / b := by
  obtain ⟨c, hc⟩ := dvd_chartWidth J hba
  have key : (y' ν).val < chartWidth a J ↔ (y ν).val < chartWidth a J := by
    rw [hc, mul_comm, ← Nat.div_lt_iff_lt_mul hb, ← Nat.div_lt_iff_lt_mul hb, h]
  simp only [chartFold, ZMod.val_reflectFold_div (chartSide_eq a J) hb (dvd_chartWidth J hba),
    key, h]

omit [NeZero a] in
theorem add_torusCast_single_apply {M : ℕ} (y : Fin (n + 1) → ZMod M) (μ ν : Fin (n + 1)) :
    (y + ZMod.torusCast M (Pi.single μ 1)) ν = if ν = μ then y ν + 1 else y ν := by
  rw [Pi.add_apply, ZMod.torusCast_single]
  by_cases h : ν = μ
  · subst h; simp
  · simp [h]

omit [NeZero N] in
/-- **The fold of a unit step**, in its direction `μ`, is a unit step inside the chamber, a
reversed unit step outside it, and one site across the planes of the fold. -/
theorem chartSite_chartFold_add_single {X : Type*} [AddCommGroup X] (q : (Fin (n + 1) → ℤ) →+ X)
    (y : Fin (n + 1) → ZMod (chartSide a J)) (μ : Fin (n + 1)) :
    ((y μ).val + 1 < chartWidth a J →
      chartSite q a J s k (chartFold a J (y + ZMod.torusCast _ (Pi.single μ 1))) =
        chartSite q a J s k (chartFold a J y) + q (Pi.single μ 1)) ∧
    (chartWidth a J ≤ (y μ).val → (y μ).val + 1 < chartSide a J →
      chartSite q a J s k (chartFold a J y) =
        chartSite q a J s k (chartFold a J (y + ZMod.torusCast _ (Pi.single μ 1))) +
          q (Pi.single μ 1)) ∧
    ((y μ).val + 1 = chartWidth a J ∨ (y μ).val + 1 = chartSide a J →
      chartSite q a J s k (chartFold a J (y + ZMod.torusCast _ (Pi.single μ 1))) =
        chartSite q a J s k (chartFold a J y)) := by
  have hT := chartSide_eq a J
  have hoff : ∀ ν, ν ≠ μ → chartFold a J (y + ZMod.torusCast _ (Pi.single μ 1)) ν =
      chartFold a J y ν := fun ν h ↦ by
    simp only [chartFold, add_torusCast_single_apply, h, ite_false]
  have hat : chartFold a J (y + ZMod.torusCast _ (Pi.single μ 1)) μ =
      ZMod.reflectFold (chartWidth a J) (y μ + 1) := by
    simp only [chartFold, add_torusCast_single_apply, ite_true]
  refine ⟨fun h ↦ (chartSite_eq_add_of_val q fun ν ↦ ?_).2,
    fun h1 h2 ↦ (chartSite_eq_add_of_val q fun ν ↦ ?_).2, fun h ↦ ?_⟩
  · by_cases hν : ν = μ
    · subst hν
      rw [hat, ZMod.val_reflectFold_add_one_of_lt hT h]
      simp [chartFold]
    · rw [hoff ν hν]; simp [hν]
  · by_cases hν : ν = μ
    · subst hν
      rw [hat, chartFold, ZMod.val_reflectFold_add_one_of_le hT h1 h2]
      simp
    · rw [hoff ν hν]; simp [hν]
  · congr 1
    funext ν
    by_cases hν : ν = μ
    · subst hν
      rw [hat, ZMod.reflectFold_add_one_of_eq hT h]
      rfl
    · exact hoff ν hν

/-- **The pullback of a link field by the fold** (FBM1 §3.3, `A ↦ A^W`): with
`F = chartSite ∘ chartFold`, the link `y → y + e_μ` of the auxiliary torus reads `u` on the link
`F y → F y + e_μ` inside the chamber, the inverse of `u` on the reversed link
`F (y + e_μ) → F y` outside it, and the phase one on the links that the fold collapses
(`chartSite_chartFold_add_single`). -/
def chartFoldLinkField {G : Type*} [One G] [Inv G] {X : Type*} [AddCommGroup X]
    (q : (Fin (n + 1) → ℤ) →+ X) (a J s : ℕ) (k : Fin (n + 1) → ZMod K)
    (u : CubicalCell X (Fin (n + 1)) 1 → G) :
    CubicalCell (Fin (n + 1) → ZMod (chartSide a J)) (Fin (n + 1)) 1 → G :=
  fun b ↦ if ((linkEquiv.symm b).1 (linkEquiv.symm b).2).val + 1 < chartWidth a J then
      u (linkEquiv (chartSite q a J s k (chartFold a J (linkEquiv.symm b).1), (linkEquiv.symm b).2))
    else if chartWidth a J ≤ ((linkEquiv.symm b).1 (linkEquiv.symm b).2).val ∧
        ((linkEquiv.symm b).1 (linkEquiv.symm b).2).val + 1 < chartSide a J then
      (u (linkEquiv (chartSite q a J s k (chartFold a J ((linkEquiv.symm b).1 +
        ZMod.torusCast _ (Pi.single (linkEquiv.symm b).2 1))), (linkEquiv.symm b).2)))⁻¹
    else 1

omit [NeZero N] [NeZero a] in
theorem chartFoldLinkField_linkEquiv {G : Type*} [One G] [Inv G] {X : Type*} [AddCommGroup X]
    (q : (Fin (n + 1) → ℤ) →+ X) (u : CubicalCell X (Fin (n + 1)) 1 → G)
    (y : Fin (n + 1) → ZMod (chartSide a J)) (μ : Fin (n + 1)) :
    chartFoldLinkField q a J s k u (linkEquiv (y, μ)) =
      if (y μ).val + 1 < chartWidth a J then
        u (linkEquiv (chartSite q a J s k (chartFold a J y), μ))
      else if chartWidth a J ≤ (y μ).val ∧ (y μ).val + 1 < chartSide a J then
        (u (linkEquiv (chartSite q a J s k (chartFold a J (y + ZMod.torusCast _ (Pi.single μ 1))),
          μ)))⁻¹
      else 1 := by
  simp only [chartFoldLinkField, Equiv.symm_apply_apply]

omit [NeZero N] [NeZero a] in
/-- **The pulled-back link field reads the link field inside the chamber.** -/
theorem chartFoldLinkField_linkEquiv_of_lt {G : Type*} [One G] [Inv G] {X : Type*}
    [AddCommGroup X] (q : (Fin (n + 1) → ℤ) →+ X) (u : CubicalCell X (Fin (n + 1)) 1 → G)
    {y : Fin (n + 1) → ZMod (chartSide a J)} (hy : ∀ ν, (y ν).val < chartWidth a J)
    {μ : Fin (n + 1)} (hμ : (y μ).val + 1 < chartWidth a J) :
    chartFoldLinkField q a J s k u (linkEquiv (y, μ)) =
      u (linkEquiv (chartSite q a J s k y, μ)) := by
  rw [chartFoldLinkField_linkEquiv, ite_eq_left_of_eq_true _ _ (eq_true hμ), chartFold_of_lt hy]

omit [NeZero N] in
/-- **The pullback of a pure gauge is the pure gauge of the pulled-back gauge** (FBM1 §3.3,
`(dλ)^W = d(λ^W)`). -/
theorem chartFoldLinkField_gaugeLinkField {X : Type*} [AddCommGroup X]
    (q : (Fin (n + 1) → ℤ) →+ X) (g : X → Circle) :
    chartFoldLinkField q a J s k (gaugeLinkField q g) =
      gaugeLinkField (ZMod.torusCast (chartSide a J))
        (fun y ↦ g (chartSite q a J s k (chartFold a J y))) := by
  funext b
  obtain ⟨⟨y, μ⟩, rfl⟩ := linkEquiv.surjective b
  obtain ⟨h1, h2, h3⟩ := chartSite_chartFold_add_single (k := k) q y μ
  have hlt := (y μ).val_lt
  rw [chartFoldLinkField_linkEquiv]
  simp only [gaugeLinkField_linkEquiv]
  split_ifs with ha hb
  · rw [h1 ha]
  · rw [h2 hb.1 hb.2, mul_inv_rev, inv_inv]
  · rw [h3 (by push Not at ha hb; omega), inv_mul_cancel]

omit [NeZero N] [NeZero a] in
/-- **The pullback is multiplicative.** -/
theorem chartFoldLinkField_mul {G : Type*} [DivisionCommMonoid G] {X : Type*} [AddCommGroup X]
    (q : (Fin (n + 1) → ℤ) →+ X) (u v : CubicalCell X (Fin (n + 1)) 1 → G) :
    chartFoldLinkField q a J s k (u * v) =
      chartFoldLinkField q a J s k u * chartFoldLinkField q a J s k v := by
  funext b
  simp only [chartFoldLinkField, Pi.mul_apply]
  split_ifs
  · rfl
  · exact mul_inv _ _
  · exact (mul_one 1).symm

omit [NeZero N] [NeZero a] in
/-- **The pullback reads the link field only over the images of the fold**: link fields agreeing
on the links based at the images of the fold have the same pullback. -/
theorem chartFoldLinkField_congr {G : Type*} [One G] [Inv G] {X X' : Type*} [AddCommGroup X]
    [AddCommGroup X'] {q : (Fin (n + 1) → ℤ) →+ X} {q' : (Fin (n + 1) → ℤ) →+ X'}
    {K' : ℕ} {k' : Fin (n + 1) → ZMod K'} {u : CubicalCell X (Fin (n + 1)) 1 → G}
    {u' : CubicalCell X' (Fin (n + 1)) 1 → G}
    (h : ∀ y μ, u (linkEquiv (chartSite q a J s k (chartFold a J y), μ)) =
      u' (linkEquiv (chartSite q' a J s k' (chartFold a J y), μ))) :
    chartFoldLinkField q a J s k u = chartFoldLinkField q' a J s k' u' := by
  funext b
  simp only [chartFoldLinkField, h]

omit [NeZero N] [NeZero a] in
/-- **The pullback does not increase distances of `U(1)` link fields.** -/
theorem norm_chartFoldLinkField_sub_le {X : Type*} [AddCommGroup X]
    (q : (Fin (n + 1) → ℤ) →+ X) {u v : CubicalCell X (Fin (n + 1)) 1 → Circle} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (h : ∀ y μ, ‖(u (linkEquiv (chartSite q a J s k (chartFold a J y), μ)) : ℂ) -
      v (linkEquiv (chartSite q a J s k (chartFold a J y), μ))‖ ≤ δ)
    (b : CubicalCell (Fin (n + 1) → ZMod (chartSide a J)) (Fin (n + 1)) 1) :
    ‖((chartFoldLinkField q a J s k u b : Circle) : ℂ) -
      (chartFoldLinkField q a J s k v b : Circle)‖ ≤ δ := by
  simp only [chartFoldLinkField]
  split_ifs
  · exact h _ _
  · rw [Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj, ← map_sub, RCLike.norm_conj]
    exact h _ _
  · simpa using hδ

end Chart

end AffineSignedPerm
