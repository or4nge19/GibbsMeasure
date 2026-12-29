/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Group.ForwardDiff
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusDiameter
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.ClusterExpansion.TorusFreeLogarithm
public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockAverage
public import GibbsMeasure.Model.LatticeGauge.Block
public import GibbsMeasure.Model.LatticeGauge.CubePartition
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerGeometry

/-!
# The lifted cube of the probe gain

ONE DIFFERENCE from the print, said first: the print extends the linear function by zero outside
the lifted cube; here `λ(c) = ∑_ν b_ν valMinAbs(c_ν - c̃_ν)` on the whole torus (the periodic
absolute value is the coordinate of the lift). It has the same gradient on every bond based in
`X`, and the gauge identity
(`exists_chargeCeiling_chamberDeterminantTerm_smul_restrict_sub_gradient`) holds for every real
`λ`. TWO POINTS STRONGER than printed: the sites of the links based in `X` are within
`s (d + 2) - 1` of `c̃` per coordinate (the print: `M(d + 2) + 1`), and the lift condition
`2 s (d + 2) ≤ n` suffices (the print: `2 s_X < ℓ_j`, from which the printed form is derived).

The proof of eq:interacting-P-probe-gain (QED3.tex 31a47c5 l.18264–18283): for a polymer `X`
with `d = d_M(X)` and `s_X = M(d + 3)`, if `2 s_X < ℓ_j`, all bonds meeting `X` lie in a
coordinate cube around a chosen site `c̃` of `X` that lifts to the lattice; the real function
`λ(c) = ∑_ν B_{j,ν}(c̃)(c - c̃)_ν` there has gradient `B_j(c̃)` on the bonds meeting `X`, and
`B_X = [B_j - dλ]_X` obeys `|B_X|_∞ ≤ 3 s_X |∂B_j|_∞`, by integrating first differences along
coordinate paths inside the lifted cube.

Units: the torus `(ℤ/n)³` of fine sites, cubes of side `s` (`s = L^j M` at level `j`), `N` cubes
per direction, `n = s N`; `B` is the real link variable and `G` bounds its lattice first
differences, so the print's `|∂B_j|_∞` is `L^{2j} G`, its sup norm `L^j |·|`, `s_X = s(d + 3)` in
sites and `ℓ_j = n` sites; the bound `|B_X| ≤ 3 s(d + 3) G` is the print's after the factor `L^j`.

* `LatticeGauge.natAbs_valMinAbs_sub_le_mul_cubeIndex`: sites differ by at most `s` times their
  cube difference plus `s - 1`.
* `LatticeGauge.Abelian.gradient_sum_mul_valMinAbs_sub`: the gradient of the periodic linear
  function is the constant `b_μ` on a link that does not cross the antipode of `c̃`.
* `AbelianGauge.Polymer.abs_valMinAbs_sub_le_of_cubeIndex_mem`: the sites of a wall-connected
  polymer are within `s (d_M(X) + 2) - 1` of each other per coordinate.
* `AbelianGauge.abs_restrict_sub_gradient_liftedCube_le`: `|[B - dλ]_X|_∞ ≤ 3 (s(d + 2) - 1) G`.
* `AbelianGauge.liftedCube_gradient_and_abs_restrict_sub_le`: the printed statement under the
  printed condition `2 s_X < ℓ_j`.
* `AbelianGauge.exists_liftedCube_data`: the hypotheses at a nonzero probe.

The search (2026-11-16, `git grep -n -E` with `(theorem|lemma|def|abbrev|instance|structure|class)
+[^ ]*<fragment>`, tested on the qualified `IsWeightedImage.isUnit`): the torus path bound is the
carrier's `norm_sub_le_sum_natAbs_valMinAbs_mul`; the cube-to-site distance at `n = s N` is
`natAbs_valMinAbs_sub_le_mul_torusBlockIndex`; no statement for the gradient of the periodic
linear function (fragments `gradient[^ ]*valMinAbs`, `valMinAbs[^ ]*gradient`: 0 hits).
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace

namespace LatticeGauge

/-- **Sites of two cubes are within the cube distance** on `(ℤ/n)^ι`, `n = s N`:
`d_n(x, y) ≤ s d_N(⌊x/s⌋, ⌊y/s⌋) + s - 1` per coordinate (periodic absolute values). -/
theorem natAbs_valMinAbs_sub_le_mul_cubeIndex {ι : Type*} {s N n : ℕ} [NeZero s] [NeZero N]
    (hn : s * N = n) (x y : ι → ZMod n) (μ : ι) :
    (x μ - y μ).valMinAbs.natAbs ≤
      s * (cubeIndex s N x μ - cubeIndex s N y μ).valMinAbs.natAbs + (s - 1) := by
  subst hn
  exact natAbs_valMinAbs_sub_le_mul_torusBlockIndex x y μ

namespace Abelian

/-- **The gradient of the periodic linear function** (QED3.tex 31a47c5 l.18273–18276): for
`λ(c) = ∑_ν b_ν valMinAbs(c_ν - c̃_ν)` on `(ℤ/n)^ι`, the gradient on the link `x → x + e_μ` is
`b_μ` when `2 valMinAbs(x_μ - c̃_μ) + 2 ≤ n` (the link does not cross the antipode of `c̃`). -/
theorem gradient_sum_mul_valMinAbs_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    [NeZero n] (b : ι → ℝ) (c₀ x : ι → ZMod n) (μ : ι)
    (hx : 2 * (x μ - c₀ μ).valMinAbs + 2 ≤ n) :
    gradient (Pi.single · 1) (fun c ↦ ∑ ν, b ν * ((c ν - c₀ ν).valMinAbs : ℝ)) ⟨x, μ⟩ =
      b μ := by
  have h2 := ZMod.valMinAbs_mem_Ioc (x μ - c₀ μ)
  have hmem : ((x μ - c₀ μ).valMinAbs + 1) * 2 ∈ Set.Ioc (-(n : ℤ)) n :=
    ⟨by linarith [h2.1], by linarith⟩
  have hcast : x μ + 1 - c₀ μ = (((x μ - c₀ μ).valMinAbs + 1 : ℤ) : ZMod n) := by
    rw [Int.cast_add, Int.cast_one, ZMod.coe_valMinAbs]
    ring
  have h := (ZMod.valMinAbs_spec (x μ + 1 - c₀ μ) ((x μ - c₀ μ).valMinAbs + 1)).2 ⟨hcast, hmem⟩
  have hμ : ((x μ + 1 - c₀ μ).valMinAbs : ℝ) = (x μ - c₀ μ).valMinAbs + 1 := by
    rw [h, Int.cast_add, Int.cast_one]
  simp only [gradient_apply, LatticeLink.target_mk]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single μ (fun ν _ hν ↦ by
      simp [hν]) (fun h ↦ absurd (Finset.mem_univ μ) h)]
  simp only [Pi.add_apply, Pi.single_eq_same]
  rw [hμ]
  ring

end Abelian

end LatticeGauge

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian

namespace Polymer

/-- The free-net size of a wall-connected polymer is its size `d_M(X)`, as an extended real. -/
theorem torusFreeTreeLength_le_ofReal_size {N : ℕ} {X : Finset (Fin 3 → ZMod N)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected) :
    torusFreeTreeLength N X ≤ ENNReal.ofReal (size N X) := by
  rw [size, ENNReal.ofReal_toReal (torusFreeTreeLength_ne_top hX)]

/-- **The sites of a polymer are near each other** (QED3.tex 31a47c5 l.18267–18269, "all bonds
meeting `X` lie in a coordinate cube of radius `M(d + 2) + 1` around a chosen site `c̃`"): for a
wall-connected set `X` of cubes of side `s` of `(ℤ/n)³`, `n = s N`, two sites in cubes of `X`
differ in each coordinate by at most `s (d_M(X) + 2) - 1` (periodic absolute value). -/
theorem abs_valMinAbs_sub_le_of_cubeIndex_mem {s N n : ℕ} [NeZero s] [NeZero N]
    (hn : s * N = n) {X : Finset (Fin 3 → ZMod N)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    {x c₀ : Fin 3 → ZMod n} (hx : cubeIndex s N x ∈ X) (hc₀ : cubeIndex s N c₀ ∈ X)
    (μ : Fin 3) : |((x μ - c₀ μ).valMinAbs : ℝ)| ≤ s * (size N X + 2) - 1 := by
  have h1 := natAbs_valMinAbs_sub_le_mul_cubeIndex hn x c₀ μ
  have h2 := abs_valMinAbs_sub_le_of_torusFreeTreeLength_le (size_nonneg X)
    (torusFreeTreeLength_le_ofReal_size hX) hx hc₀ μ
  have hs : 1 ≤ s := NeZero.one_le
  have h1' : (((x μ - c₀ μ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      s * (((cubeIndex s N x μ - cubeIndex s N c₀ μ).valMinAbs.natAbs : ℕ) : ℝ) +
        ((s : ℝ) - 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 h1
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hs, Nat.cast_one] at h
    exact h
  simp only [Nat.cast_natAbs, Int.cast_abs] at h1'
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) s)
  linarith

end Polymer

/-- **The gradient of the lifted linear function on the bonds of `X`** (QED3.tex 31a47c5
l.18273–18276). DIFFERENCE from the print, first: `λ` is the periodic linear function on the
whole torus, not the zero extension outside the lifted cube (the same gradient on the bonds based
in `X`); STRONGER: the lift condition `2 s (d_M(X) + 2) ≤ n` replaces `2 s_X < ℓ_j`. The print:
"on bonds meeting `X`, its gradient is the constant value `B_j(c̃)`". If
`2 s (d_M(X) + 2) ≤ n`, the periodic linear function `λ(c) = ∑_ν b_ν valMinAbs(c_ν - c̃_ν)`
around a site `c̃` of the wall-connected polymer `X` has gradient `b_μ` on every link `x → x + e_μ`
based in a cube of `X`. -/
theorem gradient_liftedCube_of_cubeIndex_mem {s N n : ℕ} [NeZero s] [NeZero N] [NeZero n]
    (hn : s * N = n) {X : Finset (Fin 3 → ZMod N)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    {c₀ : Fin 3 → ZMod n} (hc₀ : cubeIndex s N c₀ ∈ X)
    (hlift : 2 * ((s : ℝ) * (Polymer.size N X + 2)) ≤ n) (b : Fin 3 → ℝ)
    {l : LatticeLink (Fin 3 → ZMod n) (Fin 3)} (hl : cubeIndex s N l.site ∈ X) :
    gradient (Pi.single · 1) (fun c ↦ ∑ ν, b ν * ((c ν - c₀ ν).valMinAbs : ℝ)) l = b l.dir := by
  have h := Polymer.abs_valMinAbs_sub_le_of_cubeIndex_mem hn hX hl hc₀ l.dir
  have h' : ((2 * (l.site l.dir - c₀ l.dir).valMinAbs + 2 : ℤ) : ℝ) ≤ n := by
    push_cast
    linarith [le_abs_self ((l.site l.dir - c₀ l.dir).valMinAbs : ℝ)]
  have hle : 2 * (l.site l.dir - c₀ l.dir).valMinAbs + 2 ≤ n := by exact_mod_cast h'
  exact gradient_sum_mul_valMinAbs_sub b c₀ l.site l.dir hle

/-- **The lifted cube bound** (QED3.tex 31a47c5 l.18276–18283), in the form proved.
DIFFERENCE from the print, first: `λ` is the periodic linear function on the whole torus, not the
zero extension outside the lifted cube (the same gradient on the bonds based in `X`); STRONGER:
the radius `s (d_M(X) + 2) - 1` (the print: `M(d + 2) + 1`) and the lift condition
`2 s (d_M(X) + 2) ≤ n` (the print: `2 s_X < ℓ_j`). With
`λ(c) = ∑_ν B(c̃, ν) valMinAbs(c_ν - c̃_ν)` around a site `c̃` of the wall-connected polymer `X`,
`2 s (d_M(X) + 2) ≤ n`, and lattice first differences `|B(x + e_ν, μ) - B(x, μ)| ≤ G`, the
restriction to the links based in `X` obeys `|[B - dλ]_X|_∞ ≤ 3 (s (d_M(X) + 2) - 1) G`: on such a
link `B - dλ = B(x, μ) - B(c̃, μ)`, integrated along coordinate paths
(`norm_sub_le_sum_natAbs_valMinAbs_mul`). -/
theorem abs_restrict_sub_gradient_liftedCube_le {s N n : ℕ} [NeZero s] [NeZero N] [NeZero n]
    (hn : s * N = n) {X : Finset (Fin 3 → ZMod N)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    {c₀ : Fin 3 → ZMod n} (hc₀ : cubeIndex s N c₀ ∈ X)
    (hlift : 2 * ((s : ℝ) * (Polymer.size N X + 2)) ≤ n)
    {B : LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ} {G : ℝ}
    (hG : ∀ (μ ν : Fin 3) (x : Fin 3 → ZMod n), |B ⟨x + Pi.single ν 1, μ⟩ - B ⟨x, μ⟩| ≤ G)
    (l : LatticeLink (Fin 3 → ZMod n) (Fin 3)) :
    |(if cubeIndex s N l.site ∈ X then B l - gradient (Pi.single · 1)
        (fun c ↦ ∑ ν, B ⟨c₀, ν⟩ * ((c ν - c₀ ν).valMinAbs : ℝ)) l else 0)| ≤
      3 * ((s : ℝ) * (Polymer.size N X + 2) - 1) * G := by
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 0 0)
  have hs : (1 : ℝ) ≤ s := by exact_mod_cast (NeZero.one_le : 1 ≤ s)
  have hd := Polymer.size_nonneg X
  have hR : 0 ≤ (s : ℝ) * (Polymer.size N X + 2) - 1 := by nlinarith
  split_ifs with hl
  · have hgr : gradient (Pi.single · 1)
        (fun c ↦ ∑ ν, B ⟨c₀, ν⟩ * ((c ν - c₀ ν).valMinAbs : ℝ)) l = B ⟨c₀, l.dir⟩ :=
      gradient_liftedCube_of_cubeIndex_mem hn hX hc₀ hlift (fun ν ↦ B ⟨c₀, ν⟩) hl
    rw [hgr]
    have hpath := norm_sub_le_sum_natAbs_valMinAbs_mul (f := fun y ↦ B ⟨y, l.dir⟩) (K := G)
      (fun ν y ↦ by simpa only [fwdDiff, Real.norm_eq_abs] using hG l.dir ν y) c₀ l.site
    simp only [Real.norm_eq_abs, Fin.sum_univ_three, Pi.sub_apply, Nat.cast_add,
      Nat.cast_natAbs, Int.cast_abs] at hpath
    have h0 := Polymer.abs_valMinAbs_sub_le_of_cubeIndex_mem hn hX hl hc₀ 0
    have h1 := Polymer.abs_valMinAbs_sub_le_of_cubeIndex_mem hn hX hl hc₀ 1
    have h2 := Polymer.abs_valMinAbs_sub_le_of_cubeIndex_mem hn hX hl hc₀ 2
    have h3 := mul_le_mul_of_nonneg_right (add_le_add (add_le_add h0 h1) h2) hG0
    calc |B l - B ⟨c₀, l.dir⟩| = |B ⟨l.site, l.dir⟩ - B ⟨c₀, l.dir⟩| := rfl
      _ ≤ _ := hpath
      _ ≤ 3 * ((s : ℝ) * (Polymer.size N X + 2) - 1) * G := by linarith
  · rw [abs_zero]
    positivity

/-- **The lifted cube of eq:interacting-P-probe-gain** (QED3.tex 31a47c5 l.18264–18283).
DIFFERENCE from the print, first: `λ` is the periodic linear function on the whole torus, not the
zero extension outside the lifted cube (the same gradient on the bonds based in `X`); it is
derived from the STRONGER `abs_restrict_sub_gradient_liftedCube_le` (radius `s (d_M(X) + 2) - 1`,
lift condition `2 s (d_M(X) + 2) ≤ n`). Under the printed condition `2 s_X < ℓ_j`
(`s_X = s (d_M(X) + 3)` and `ℓ_j = n` in sites), for
`λ(c) = ∑_ν B(c̃, ν) valMinAbs(c_ν - c̃_ν)` around a site `c̃` of the wall-connected polymer `X`,
(i) its gradient is `B(c̃, μ)` on every link `x → x + e_μ`
based in `X`, and (ii) `|[B - dλ]_X|_∞ ≤ 3 s_X G` with `G` the lattice first-difference bound. -/
theorem liftedCube_gradient_and_abs_restrict_sub_le {s N n : ℕ} [NeZero s] [NeZero N]
    [NeZero n] (hn : s * N = n) {X : Finset (Fin 3 → ZMod N)}
    (hX : ((cubeWallGraph (Fin 3) (ZMod N)).induce (X : Set (Fin 3 → ZMod N))).Connected)
    {c₀ : Fin 3 → ZMod n} (hc₀ : cubeIndex s N c₀ ∈ X)
    (hlift : 2 * ((s : ℝ) * (Polymer.size N X + 3)) < n)
    {B : LatticeLink (Fin 3 → ZMod n) (Fin 3) → ℝ} {G : ℝ}
    (hG : ∀ (μ ν : Fin 3) (x : Fin 3 → ZMod n), |B ⟨x + Pi.single ν 1, μ⟩ - B ⟨x, μ⟩| ≤ G) :
    (∀ l : LatticeLink (Fin 3 → ZMod n) (Fin 3), cubeIndex s N l.site ∈ X →
      gradient (Pi.single · 1) (fun c ↦ ∑ ν, B ⟨c₀, ν⟩ * ((c ν - c₀ ν).valMinAbs : ℝ)) l =
        B ⟨c₀, l.dir⟩) ∧
    ∀ l : LatticeLink (Fin 3 → ZMod n) (Fin 3),
      |(if cubeIndex s N l.site ∈ X then B l - gradient (Pi.single · 1)
        (fun c ↦ ∑ ν, B ⟨c₀, ν⟩ * ((c ν - c₀ ν).valMinAbs : ℝ)) l else 0)| ≤
      3 * ((s : ℝ) * (Polymer.size N X + 3)) * G := by
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 0 0)
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hlift' : 2 * ((s : ℝ) * (Polymer.size N X + 2)) ≤ n := by linarith
  refine ⟨fun l hl ↦ gradient_liftedCube_of_cubeIndex_mem hn hX hc₀ hlift' (fun ν ↦ B ⟨c₀, ν⟩) hl,
    fun l ↦ (abs_restrict_sub_gradient_liftedCube_le hn hX hc₀ hlift' hG l).trans ?_⟩
  have h1 : (s : ℝ) * (Polymer.size N X + 2) - 1 ≤ s * (Polymer.size N X + 3) := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hG0

/-- **The hypotheses of the lifted cube hold at a nonzero probe**: on `(ℤ/8)³` with cubes of side
one, the single cube `X = {0}` is wall-connected with `2 s_X = 6 < 8`, and the indicator of the
links at the origin is nonzero with lattice first differences at most one. -/
theorem exists_liftedCube_data :
    ∃ (X : Finset (Fin 3 → ZMod 8)) (c₀ : Fin 3 → ZMod 8)
      (B : LatticeLink (Fin 3 → ZMod 8) (Fin 3) → ℝ),
      ((cubeWallGraph (Fin 3) (ZMod 8)).induce (X : Set (Fin 3 → ZMod 8))).Connected ∧
      cubeIndex 1 8 c₀ ∈ X ∧ 2 * (((1 : ℕ) : ℝ) * (Polymer.size 8 X + 3)) < ((8 : ℕ) : ℝ) ∧
      (∀ (μ ν : Fin 3) (x : Fin 3 → ZMod 8), |B ⟨x + Pi.single ν 1, μ⟩ - B ⟨x, μ⟩| ≤ 1) ∧
      B ≠ 0 := by
  have hX : ((cubeWallGraph (Fin 3) (ZMod 8)).induce
      (({0} : Finset (Fin 3 → ZMod 8)) : Set (Fin 3 → ZMod 8))).Connected := by
    rw [Finset.coe_singleton, SimpleGraph.induce_singleton_eq_top]
    exact SimpleGraph.connected_top
  have hsize : Polymer.size 8 ({0} : Finset (Fin 3 → ZMod 8)) = 0 :=
    le_antisymm (by simpa using Polymer.size_le_card_sub_one hX) (Polymer.size_nonneg _)
  refine ⟨{0}, 0, fun l ↦ if l.site = 0 then 1 else 0, hX,
    Finset.mem_singleton.2 (funext fun i ↦ by simp [cubeIndex]), ?_, fun μ ν x ↦ ?_, ?_⟩
  · rw [hsize]
    norm_num
  · dsimp only
    split_ifs <;> norm_num
  · intro h
    have h0 := congrFun h ⟨0, 0⟩
    simp at h0

end AbelianGauge
