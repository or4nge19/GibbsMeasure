/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedKernelGaugeBound
public import GibbsMeasure.Model.LatticeGauge.Abelian.IterContourLocality
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCutoff
public import GibbsMeasure.Model.LatticeGauge.MultiscaleProfile
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainSequence

/-!
# The gauge function of the multi-level kernel transfer at the scale of the layers

The q-norm of a field `u` on the links of the finest torus,
`q(u) = max(sup ℓ(x) |u(x, ν)|, sup ℓ(x)² |u(x + e_μ, ν) - u(x, ν)|)`, weights each link by the
scale `ℓ(x) = L^{j(x)}` of the layer of its base point (`Multiscale.layerScale`, the weights of
`LargeField.FlatGreenWeightedMass`). For the gauge function `χ = retainedKernelGauge` of the
multi-level kernel transfer (odd `L ≥ 3`, a domain sequence) and a field with
`|X(x, ν)| ≤ B ℓ(x)⁻¹`:

* `retainedKernelGauge_eq_of_near`, `retainedKernelGauge_eq_zero_of_near`: at every site whose
  coordinates are those of `x` or one step from them, `χ` is the term of the level of the block of
  `x` (or `0`): the `C¹` profile vanishes on the faces, so a site one step from a point where it
  does not vanish lies in the same block (`Abelian.torusBlockIndex_eq_of_centreBump_ne_zero`), and
  the blocks of the `Λ` are disjoint across the levels.
* `abs_iterContourPotential_le_layerScale`: on `Λ_{K-i}`,
  `|P_i X| ≤ 2 d (L^{K-i} - 1) B L^{-(K-i)}`: the potential reads only the links inside its block
  (`Abelian.abs_iterContourPotential_le_of_block`), whose sites all have layer `K - i`. Only the
  field inside the block enters (the local form).
* `abs_retainedKernelGauge_add_single_sub_le_layerScale`: `|χ(x + e_ν) - χ(x)| ≤ 9 d B ℓ(x)⁻¹`;
  `abs_retainedKernelGauge_second_sub_le_layerScale`: the pure second difference centred at `y` is
  at most `162 d B ℓ(y)⁻²`; `abs_retainedKernelGauge_mixed_sub_le_layerScale`: the mixed second
  difference at `x` is at most `61 d B ℓ(x)⁻²` - from the `C¹` profile's `9 / (4h)`, `27 / (2h²)`,
  `(9 / (4h))²` (`Abelian.abs_centreBumpInterp_add_single_sub_le`, `_second_sub_le`,
  `_mixed_sub_le`).
* stepping back, adjacent sites differ by at most one layer (`ϱ ≥ 1`: the case `torusDist ≤ 1` of
  `Multiscale.layer_le_add_one_of_torusDist_le`), so `ℓ(x) ≤ L ℓ(x + e_ν)`
  (`Multiscale.layerScale_le_mul`); hence
  `abs_retainedKernelGauge_second_add_single_le_layerScale`: at the base point of the link,
  `|χ(x + 2 e_ν) - 2 χ(x + e_ν) + χ(x)| ≤ 162 d L² B ℓ(x)⁻²`.
* `abs_add_gradient_retainedKernelGauge_le_layerScale` (**the q-norm assembly**): if `q(X) ≤ B`,
  then `Y = X + ∇χ` has `|Y(x, ν)| ≤ (1 + 9 d) B ℓ(x)⁻¹` and
  `|Y(x + e_μ, ν) - Y(x, ν)| ≤ (1 + 162 d L²) B ℓ(x)⁻²`.

Quantifiers: the numerical constants `9`, `61`, `162` are fixed first; every bound holds for all odd
`L ≥ 3`, `N`, `K`, `M`, `ϱ` (`ϱ ≥ 1` where stated), domain sequences `Ω`, fields `X` and `B ≥ 0`,
with a constant depending on `d` and, for the pure second differences at the base point only, on `L`
through `L²`: the base point may lie in a block `L` times coarser than the block in which the second
difference is centred, where the profile one step inside the face is of order `h⁻²` (it vanishes
from the face on, not before).

NOT SHOWN: the q-norm of the leaf's colour-vector fields (`euclideanField`), the Landau
re-projection
after the transfer, and any curved background.
-/

@[expose] public section

open Finset

namespace LatticeGauge

namespace Abelian

variable {ι : Type*} [Fintype ι] {n N : ℕ}

/-! ### The `C¹` profile is read in one block near its support -/

section Near

variable [NeZero n] [NeZero N]

/-- **Near a site where the `C¹` profile does not vanish, every site is in its block** (odd
`n > 1`): if `β(w) ≠ 0` and every coordinate of `v` is that of `w` or one step from it, then `v`
and `w` lie in the same block of side `n`. -/
theorem torusBlockIndex_eq_of_centreBump_ne_zero (hno : Odd n) (hn : 1 < n)
    {v w : ι → ZMod (n * N)} (hw : centreBump n N w ≠ 0)
    (hvw : ∀ κ, v κ = w κ ∨ v κ = w κ + 1 ∨ v κ + 1 = w κ) :
    torusBlockIndex n N v = torusBlockIndex n N w := by
  have hoff : ∀ κ, -((n / 2 : ℕ) : ℤ) < torusBlockOffset n N w κ ∧
      torusBlockOffset n N w κ < (n / 2 : ℕ) := fun κ ↦ by
    have hne : centreBumpFactor n (torusBlockOffset n N w κ) ≠ 0 := fun h0 ↦
      hw (prod_eq_zero (mem_univ κ) h0)
    have hlt : |((torusBlockOffset n N w κ : ℤ) : ℝ)| < ((n / 2 : ℕ) : ℝ) :=
      lt_of_not_ge fun hge ↦ hne (centreBumpFactor_eq_zero hn hge)
    rw [abs_lt] at hlt
    have h1 : (((-((n / 2 : ℕ) : ℤ)) : ℤ) : ℝ) < ((torusBlockOffset n N w κ : ℤ) : ℝ) := by
      rw [Int.cast_neg, Int.cast_natCast]
      exact hlt.1
    have h2 : ((torusBlockOffset n N w κ : ℤ) : ℝ) < ((((n / 2 : ℕ) : ℤ)) : ℝ) := by
      rw [Int.cast_natCast]
      exact hlt.2
    exact ⟨Int.cast_lt.1 h1, Int.cast_lt.1 h2⟩
  have hd : ∀ κ, ∃ d : ℤ, -1 ≤ d ∧ d ≤ 1 ∧ v κ = w κ + (d : ZMod (n * N)) := fun κ ↦ by
    rcases hvw κ with h | h | h
    · exact ⟨0, by norm_num, by norm_num, by rw [h, Int.cast_zero, add_zero]⟩
    · exact ⟨1, by norm_num, by norm_num, by rw [h, Int.cast_one]⟩
    · exact ⟨-1, by norm_num, by norm_num, by rw [← h, Int.cast_neg, Int.cast_one,
        add_neg_cancel_right]⟩
  choose d hd₁ hd₂ hdv using hd
  have hv : v = torusBlockCenter n N (torusBlockIndex n N w) +
      fun κ ↦ ((torusBlockOffset n N w κ + d κ : ℤ) : ZMod (n * N)) := by
    funext κ
    have h0 := congrFun
      (torusBlockCenter_torusBlockIndex_add_torusBlockOffset (L := n) (N := N) w) κ
    simp only [Pi.add_apply] at h0 ⊢
    rw [hdv κ, Int.cast_add, ← add_assoc, h0]
  rw [hv]
  refine (torusBlockIndex_torusBlockOffset_torusBlockCenter_add _ fun κ ↦ ?_).1
  have h1 := hoff κ
  have h2 := hd₁ κ
  have h3 := hd₂ κ
  have ho := Nat.odd_iff.1 hno
  constructor <;> omega

/-- info:
'LatticeGauge.Abelian.torusBlockIndex_eq_of_centreBump_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms torusBlockIndex_eq_of_centreBump_ne_zero

end Near

section Cast

omit [Fintype ι]

theorem siteCast_sub_single [DecidableEq ι] {M M' : ℕ} (h : M = M') (x : ι → ZMod M) (α : ι) :
    siteCast h (x - Pi.single α 1) = siteCast h x - Pi.single α 1 := by
  subst h
  rw [siteCast_rfl, siteCast_rfl]

/-- info:
'LatticeGauge.Abelian.siteCast_sub_single'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms siteCast_sub_single

/-- Reading two sites in `(ℤ/M')^ι` keeps every coordinate equal or one step apart. -/
theorem siteCast_near {M M' : ℕ} (h : M = M') {v w : ι → ZMod M}
    (hvw : ∀ κ, v κ = w κ ∨ v κ = w κ + 1 ∨ v κ + 1 = w κ) :
    ∀ κ, siteCast h v κ = siteCast h w κ ∨ siteCast h v κ = siteCast h w κ + 1 ∨
      siteCast h v κ + 1 = siteCast h w κ := by
  subst h
  simpa only [siteCast_rfl] using hvw

/-- info:
'LatticeGauge.Abelian.siteCast_near'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms siteCast_near

end Cast

end Abelian

/-! ### One level of the gauge function near a site -/

section Level

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

open Abelian

omit [Fintype ι] [LinearOrder ι] in
/-- The block of side `L^{K-i}` of a fine site, read on `(ℤ/L^{K-i} n_i)^ι`, is its site of
level `i`. -/
theorem torusBlockIndex_siteCast_eq_towerIndex {i : ℕ} (hi : i ≤ K)
    (x : ι → ZMod (towerSize L N K)) :
    torusBlockIndex (L ^ (K - i)) (towerSize L N i)
      (siteCast (towerSize_eq_pow_mul (L := L) (N := N) hi) x) = towerIndex L N K i x := by
  funext ν
  apply ZMod.val_injective
  rw [val_torusBlockIndex, val_siteCast, val_towerIndex hi]

/-- info:
'LatticeGauge.torusBlockIndex_siteCast_eq_towerIndex'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms torusBlockIndex_siteCast_eq_towerIndex

/-- At the finest level the contour potential (of `0` steps) vanishes. -/
theorem iterContourPotential_linkTransport_eq_zero_of_eq {i : ℕ} (hi : i ≤ K) (hiK : i = K)
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) (z : ι → ZMod (towerSize L N i)) :
    iterContourPotential L (towerSize L N i) (K - i)
      (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) z = 0 := by
  rw [iterContourPotential_linkTransport_congr (show K - i = 0 by omega)
    (towerSize_eq_towerSize_towerSize_sub L N hi)
    ((towerSize_eq_towerSize_towerSize_sub L N hi).trans (by rw [show K - i = 0 by omega]))]
  rfl

/-- info:
'LatticeGauge.iterContourPotential_linkTransport_eq_zero_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterContourPotential_linkTransport_eq_zero_of_eq

omit [LinearOrder ι] in
/-- **A level vanishes near a site outside its `Λ`** (odd `L > 1`, a level `i < K`): if `φ`
vanishes off `Λ_{K-i}` and the site of level `i` of `x` is not in `Λ_{K-i}`, the `C¹` centre
interpolation of `φ` vanishes at every `w` whose coordinates are those of `x` or one step from
them: where it does not vanish its block contains `w` and `x` (one step from a site inside the
support of the profile stays in its block). -/
theorem centreBumpInterp_siteCast_eq_zero_of_towerIndex_notMem (hLo : Odd L) (hL : 1 < L)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {i : ℕ} (hi : i < K)
    {φ : (ι → ZMod (towerSize L N i)) → ℝ} (hφ : ∀ z, z ∉ levelSites L N K Ω i → φ z = 0)
    {x w : ι → ZMod (towerSize L N K)} (hxw : ∀ κ, x κ = w κ ∨ x κ = w κ + 1 ∨ x κ + 1 = w κ)
    (hx : towerIndex L N K i x ∉ levelSites L N K Ω i) :
    centreBumpInterp (L ^ (K - i)) (towerSize L N i) φ
      (siteCast (towerSize_eq_pow_mul (L := L) (N := N) hi.le) w) = 0 := by
  by_contra hne
  rw [centreBumpInterp_apply] at hne
  have hb := right_ne_zero_of_mul hne
  have hφw := left_ne_zero_of_mul hne
  have hidx := Abelian.torusBlockIndex_eq_of_centreBump_ne_zero hLo.pow
    (Nat.one_lt_pow (by omega) hL) hb (Abelian.siteCast_near _ hxw)
  rw [torusBlockIndex_siteCast_eq_towerIndex hi.le, torusBlockIndex_siteCast_eq_towerIndex hi.le]
    at hidx
  rw [torusBlockIndex_siteCast_eq_towerIndex hi.le] at hφw
  refine hx ?_
  rw [hidx]
  by_contra hw
  exact hφw (hφ _ hw)

/-- info:
'LatticeGauge.centreBumpInterp_siteCast_eq_zero_of_towerIndex_notMem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms centreBumpInterp_siteCast_eq_zero_of_towerIndex_notMem

/-- **Near a site of a block of `Λ_{K-i}` the gauge function is the term of the level `i`** (odd
`L > 1`, a domain sequence): at every `w` whose coordinates are those of `x` or one step from
them, `χ(w)` is the `C¹` centre interpolation of side `L^{K-i}` of the contour potential on
`Λ_{K-i}`, read on `(ℤ/L^{K-i} n_i)^ι`; the terms of the other levels vanish there
(`centreBumpInterp_siteCast_eq_zero_of_towerIndex_notMem`, the blocks of the `Λ` are disjoint). -/
theorem retainedKernelGauge_eq_of_near (hLo : Odd L) (hL : 1 < L) {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) {x w : ι → ZMod (towerSize L N K)}
    (hxw : ∀ κ, x κ = w κ ∨ x κ = w κ + 1 ∨ x κ + 1 = w κ) {i : ℕ} (hi : i ≤ K)
    (hxi : towerIndex L N K i x ∈ levelSites L N K Ω i) :
    retainedKernelGauge L N K Ω X w = centreBumpInterp (L ^ (K - i)) (towerSize L N i)
      (fun z ↦ if z ∈ levelSites L N K Ω i then
        iterContourPotential L (towerSize L N i) (K - i)
          (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) z else 0)
      (siteCast (towerSize_eq_pow_mul (L := L) (N := N) hi) w) := by
  rw [retainedKernelGauge]
  refine (sum_eq_single (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (K + 1)) (fun j _ hj ↦ ?_)
    (fun h ↦ absurd (mem_univ _) h)).trans rfl
  have hjK : (j : ℕ) ≤ K := Nat.le_of_lt_succ j.2
  rcases Nat.lt_or_ge (j : ℕ) K with hj' | hj'
  · refine centreBumpInterp_siteCast_eq_zero_of_towerIndex_notMem hLo hL hj'
      (fun z hz ↦ ite_eq_right hz) hxw fun hmem ↦ ?_
    exact hj (Fin.ext (eq_of_towerIndex_mem_levelSites hΩ hjK hi hmem hxi))
  · have h0 : ∀ z, (if z ∈ levelSites L N K Ω j then
        iterContourPotential L (towerSize L N j) (K - j)
          (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hjK) X) z else 0) = 0 :=
      fun z ↦ by
        split_ifs
        · exact iterContourPotential_linkTransport_eq_zero_of_eq hjK (by omega) X z
        · rfl
    simp only [centreBumpInterp_apply, h0, zero_mul]

/-- info:
'LatticeGauge.retainedKernelGauge_eq_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedKernelGauge_eq_of_near

/-- **Near a site outside every block of the `Λ` the gauge function vanishes** (odd `L > 1`). -/
theorem retainedKernelGauge_eq_zero_of_near (hLo : Odd L) (hL : 1 < L)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) {x w : ι → ZMod (towerSize L N K)}
    (hxw : ∀ κ, x κ = w κ ∨ x κ = w κ + 1 ∨ x κ + 1 = w κ)
    (hx : ∀ i ≤ K, towerIndex L N K i x ∉ levelSites L N K Ω i) :
    retainedKernelGauge L N K Ω X w = 0 := by
  rw [retainedKernelGauge]
  refine sum_eq_zero fun j _ ↦ ?_
  have hjK : (j : ℕ) ≤ K := Nat.le_of_lt_succ j.2
  rcases Nat.lt_or_ge (j : ℕ) K with hj' | hj'
  · exact centreBumpInterp_siteCast_eq_zero_of_towerIndex_notMem hLo hL hj'
      (fun z hz ↦ ite_eq_right hz) hxw (hx j hjK)
  · have h0 : ∀ z, (if z ∈ levelSites L N K Ω j then
        iterContourPotential L (towerSize L N j) (K - j)
          (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hjK) X) z else 0) = 0 :=
      fun z ↦ by
        split_ifs
        · exact iterContourPotential_linkTransport_eq_zero_of_eq hjK (by omega) X z
        · rfl
    simp only [centreBumpInterp_apply, h0, zero_mul]

/-- info:
'LatticeGauge.retainedKernelGauge_eq_zero_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedKernelGauge_eq_zero_of_near

/-- **The contour potential on `Λ_{K-i}` at the scale of its layer** (odd `L ≥ 3`, a domain
sequence): if `|X(x, ν)| ≤ B ℓ(x)⁻¹`, `ℓ = layerScale` the scale `L^{j(x)}` of the layer of `x`,
then on a site `z` of `Λ_{K-i}`, `|P_i X (z)| ≤ 2 d (L^{K-i} - 1) B L^{-(K-i)}`: the potential reads
only the links inside the block of `z` (`Abelian.abs_iterContourPotential_le_of_block`), whose
sites all have layer `K - i` (`mem_levelSites_towerIndex_iff`). -/
theorem abs_iterContourPotential_le_layerScale (hLo : Odd L) (hL : 3 ≤ L) {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      |X l| ≤ B * (Multiscale.layerScale L K Ω l.site)⁻¹)
    {i : ℕ} (hi : i ≤ K) {z : ι → ZMod (towerSize L N i)} (hz : z ∈ levelSites L N K Ω i) :
    |iterContourPotential L (towerSize L N i) (K - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) z| ≤
      2 * Fintype.card ι * ((L : ℝ) ^ (K - i) - 1) * (B * ((L : ℝ) ^ (K - i))⁻¹) := by
  have key : ∀ (y : ι → ZMod (towerSize L N K)) (ν : ι), towerIndex L N K i y = z →
      |X ⟨y, ν⟩| ≤ B * ((L : ℝ) ^ (K - i))⁻¹ := fun y ν hy ↦ by
    have hyz : towerIndex L N K i y ∈ levelSites L N K Ω i := by
      rw [hy]
      exact hz
    have hlay := ((mem_levelSites_towerIndex_iff hΩ hi y).1 hyz).2
    refine (hX ⟨y, ν⟩).trans (le_of_eq ?_)
    change B * ((L : ℝ) ^ Multiscale.layer K Ω y)⁻¹ = _
    rw [hlay]
  refine Abelian.abs_iterContourPotential_le_of_block hLo hL (K - i) _ (by positivity) z
    fun l h1 _ ↦ ?_
  rw [show l = ⟨l.site, l.dir⟩ from rfl, linkTransport_apply]
  refine key _ l.dir ?_
  funext ν
  apply ZMod.val_injective
  rw [val_towerIndex hi, ZMod.ringEquivCongr_val]
  exact h1 ν

/-- info:
'LatticeGauge.abs_iterContourPotential_le_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_iterContourPotential_le_layerScale

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem near_self (x : ι → ZMod (towerSize L N K)) :
    ∀ κ, x κ = x κ ∨ x κ = x κ + 1 ∨ x κ + 1 = x κ :=
  fun _ ↦ Or.inl rfl

/-- info:
'LatticeGauge.near_self'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms near_self

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem near_add_single (x : ι → ZMod (towerSize L N K)) (ν : ι) :
    ∀ κ, x κ = (x + Pi.single ν 1 : ι → ZMod (towerSize L N K)) κ ∨
      x κ = (x + Pi.single ν 1 : ι → ZMod (towerSize L N K)) κ + 1 ∨
      x κ + 1 = (x + Pi.single ν 1 : ι → ZMod (towerSize L N K)) κ := fun κ ↦ by
  by_cases h : κ = ν
  · subst h
    refine Or.inr (Or.inr ?_)
    rw [Pi.add_apply, Pi.single_eq_same]
  · refine Or.inl ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

/-- info:
'LatticeGauge.near_add_single'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms near_add_single

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem near_sub_single (x : ι → ZMod (towerSize L N K)) (ν : ι) :
    ∀ κ, x κ = (x - Pi.single ν 1 : ι → ZMod (towerSize L N K)) κ ∨
      x κ = (x - Pi.single ν 1 : ι → ZMod (towerSize L N K)) κ + 1 ∨
      x κ + 1 = (x - Pi.single ν 1 : ι → ZMod (towerSize L N K)) κ := fun κ ↦ by
  by_cases h : κ = ν
  · subst h
    refine Or.inr (Or.inl ?_)
    rw [Pi.sub_apply, Pi.single_eq_same, sub_add_cancel]
  · refine Or.inl ?_
    rw [Pi.sub_apply, Pi.single_eq_of_ne h, sub_zero]

/-- info:
'LatticeGauge.near_sub_single'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms near_sub_single

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem near_add_single_add_single (x : ι → ZMod (towerSize L N K)) {μ ν : ι} (hμν : μ ≠ ν) :
    ∀ κ, x κ = (x + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod (towerSize L N K)) κ ∨
      x κ = (x + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod (towerSize L N K)) κ + 1 ∨
      x κ + 1 = (x + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod (towerSize L N K)) κ := fun κ ↦ by
  by_cases hμ : κ = μ
  · subst hμ
    refine Or.inr (Or.inr ?_)
    rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hμν, add_zero]
  · by_cases hν : κ = ν
    · subst hν
      refine Or.inr (Or.inr ?_)
      rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hμ, Pi.single_eq_same, add_zero]
    · refine Or.inl ?_
      rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hμ, Pi.single_eq_of_ne hν, add_zero,
        add_zero]

/-- info:
'LatticeGauge.near_add_single_add_single'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms near_add_single_add_single

/-- `27 / (2 h²) · 2 d (n - 1) B n⁻¹ ≤ 162 d B n⁻²` for odd `n > 1`, `h = ⌊n/2⌋`. -/
theorem div_mul_two_mul_sub_one_mul_inv_le {n : ℕ} (hno : Odd n) (hn : 1 < n) {d B : ℝ}
    (hd : 0 ≤ d) (hB : 0 ≤ B) :
    27 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2) * (2 * d * ((n : ℝ) - 1) * (B * (n : ℝ)⁻¹)) ≤
      162 * d * B * ((n : ℝ) ^ 2)⁻¹ := by
  have h2 : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    have h := Nat.odd_iff.1 hno
    exact_mod_cast (by omega : n = 2 * (n / 2) + 1)
  have hh : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
    have : 1 ≤ n / 2 := by
      have h := Nat.odd_iff.1 hno
      omega
    exact_mod_cast this
  rw [h2]
  set h : ℝ := ((n / 2 : ℕ) : ℝ)
  have hh0 : h ≠ 0 := by positivity
  have hh1 : 2 * h + 1 ≠ 0 := by positivity
  have e : 162 * d * B * ((2 * h + 1) ^ 2)⁻¹ -
      27 / (2 * h ^ 2) * (2 * d * (2 * h + 1 - 1) * (B * (2 * h + 1)⁻¹)) =
      54 * (d * B) * (h - 1) / (h * (2 * h + 1) ^ 2) := by
    field_simp
    ring
  have hc : 0 ≤ 54 * (d * B) * (h - 1) / (h * (2 * h + 1) ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hd hB)) (by linarith))
      (by positivity)
  rw [← e] at hc
  exact sub_nonneg.1 hc

/-- info:
'LatticeGauge.div_mul_two_mul_sub_one_mul_inv_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms div_mul_two_mul_sub_one_mul_inv_le

/-- `(9 / (4 h))² · 2 d (n - 1) B n⁻¹ ≤ 61 d B n⁻²` for odd `n > 1`, `h = ⌊n/2⌋`. -/
theorem sq_div_mul_two_mul_sub_one_mul_inv_le {n : ℕ} (hno : Odd n) (hn : 1 < n) {d B : ℝ}
    (hd : 0 ≤ d) (hB : 0 ≤ B) :
    (9 / (4 * ((n / 2 : ℕ) : ℝ))) ^ 2 * (2 * d * ((n : ℝ) - 1) * (B * (n : ℝ)⁻¹)) ≤
      61 * d * B * ((n : ℝ) ^ 2)⁻¹ := by
  have h2 : (n : ℝ) = 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    have h := Nat.odd_iff.1 hno
    exact_mod_cast (by omega : n = 2 * (n / 2) + 1)
  have hh : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
    have : 1 ≤ n / 2 := by
      have h := Nat.odd_iff.1 hno
      omega
    exact_mod_cast this
  rw [h2]
  set h : ℝ := ((n / 2 : ℕ) : ℝ)
  have hh0 : h ≠ 0 := by positivity
  have hh1 : 2 * h + 1 ≠ 0 := by positivity
  have e : 61 * d * B * ((2 * h + 1) ^ 2)⁻¹ -
      (9 / (4 * h)) ^ 2 * (2 * d * (2 * h + 1 - 1) * (B * (2 * h + 1)⁻¹)) =
      (d * B) * (82 * h - 81) / (4 * h * (2 * h + 1) ^ 2) := by
    field_simp
    ring
  have hc : 0 ≤ (d * B) * (82 * h - 81) / (4 * h * (2 * h + 1) ^ 2) :=
    div_nonneg (mul_nonneg (mul_nonneg hd hB) (by linarith)) (by positivity)
  rw [← e] at hc
  exact sub_nonneg.1 hc

/-- info:
'LatticeGauge.sq_div_mul_two_mul_sub_one_mul_inv_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sq_div_mul_two_mul_sub_one_mul_inv_le

/-- **The term of one level at the scale of its layer**: `|1_{Λ_{K-i}} P_i X| ≤ 2 d (L^{K-i} - 1)
B L^{-(K-i)}` everywhere, for `|X(x, ν)| ≤ B ℓ(x)⁻¹` (odd `L ≥ 3`, a domain sequence). -/
theorem abs_ite_iterContourPotential_le_layerScale (hLo : Odd L) (hL : 3 ≤ L) {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      |X l| ≤ B * (Multiscale.layerScale L K Ω l.site)⁻¹)
    {i : ℕ} (hi : i ≤ K) (z : ι → ZMod (towerSize L N i)) :
    |(if z ∈ levelSites L N K Ω i then iterContourPotential L (towerSize L N i) (K - i)
        (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) z else 0)| ≤
      2 * Fintype.card ι * ((L : ℝ) ^ (K - i) - 1) * (B * ((L : ℝ) ^ (K - i))⁻¹) := by
  split_ifs with hz
  · exact abs_iterContourPotential_le_layerScale hLo hL hΩ X hB hX hi hz
  · rw [abs_zero]
    have h1 : (1 : ℝ) ≤ (L : ℝ) ^ (K - i) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

/-- info:
'LatticeGauge.abs_ite_iterContourPotential_le_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_ite_iterContourPotential_le_layerScale

/-- **The first differences of the gauge function at the scale of the layers** (odd `L ≥ 3`, a
domain sequence): if `|X(x, ν)| ≤ B ℓ(x)⁻¹` (`ℓ = layerScale`, `L` to the layer of `x`), then
`|χ(x + e_ν) - χ(x)| ≤ 9 d B ℓ(x)⁻¹`. The constant `9 d` depends on `d` only: it is fixed before
`L`, `N`, `K`, `M`, `ϱ`, `Ω`, `X` and `B`. Near `x` only the level of the block of `x` contributes
(`retainedKernelGauge_eq_of_near`), whose potential reads only its own block. -/
theorem abs_retainedKernelGauge_add_single_sub_le_layerScale (hLo : Odd L) (hL : 3 ≤ L)
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      |X l| ≤ B * (Multiscale.layerScale L K Ω l.site)⁻¹)
    (x : ι → ZMod (towerSize L N K)) (ν : ι) :
    |retainedKernelGauge L N K Ω X (x + Pi.single ν 1) - retainedKernelGauge L N K Ω X x| ≤
      9 * Fintype.card ι * B * (Multiscale.layerScale L K Ω x)⁻¹ := by
  have hs : 0 < Multiscale.layerScale L K Ω x := Multiscale.layerScale_pos (by omega) x
  by_cases hx : ∃ i ≤ K, towerIndex L N K i x ∈ levelSites L N K Ω i
  · obtain ⟨i, hi, hxi⟩ := hx
    rw [retainedKernelGauge_eq_of_near hLo (by omega) hΩ X (near_add_single x ν) hi hxi,
      retainedKernelGauge_eq_of_near hLo (by omega) hΩ X (near_self x) hi hxi,
      siteCast_add_single]
    have hlay : Multiscale.layerScale L K Ω x = (L : ℝ) ^ (K - i) := by
      change (L : ℝ) ^ Multiscale.layer K Ω x = _
      rw [((mem_levelSites_towerIndex_iff hΩ hi x).1 hxi).2]
    rw [hlay]
    rcases Nat.eq_or_lt_of_le hi with hiK | hiK
    · have h0 : ∀ z, (if z ∈ levelSites L N K Ω i then
          iterContourPotential L (towerSize L N i) (K - i)
            (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) z else 0) = 0 :=
        fun z ↦ by
          split_ifs
          · exact iterContourPotential_linkTransport_eq_zero_of_eq hi hiK X z
          · rfl
      simp only [centreBumpInterp_apply, h0, zero_mul, sub_self, abs_zero]
      positivity
    · have hpow : 1 < L ^ (K - i) := Nat.one_lt_pow (by omega) (by omega)
      refine (Abelian.abs_centreBumpInterp_add_single_sub_le hLo.pow hpow _ _ ν).trans
        ((mul_le_mul_of_nonneg_left (abs_ite_iterContourPotential_le_layerScale hLo hL hΩ X hB hX
          hi _) (by positivity)).trans (le_of_eq ?_))
      have e := div_mul_two_mul_sub_one_mul_eq hLo.pow hpow (Fintype.card ι)
        (B * ((L : ℝ) ^ (K - i))⁻¹)
      rw [Nat.cast_pow] at e
      rw [e]
      ring
  · have hx' : ∀ i ≤ K, towerIndex L N K i x ∉ levelSites L N K Ω i := fun i hi h ↦ hx ⟨i, hi, h⟩
    rw [retainedKernelGauge_eq_zero_of_near hLo (by omega) X (near_add_single x ν) hx',
      retainedKernelGauge_eq_zero_of_near hLo (by omega) X (near_self x) hx', sub_self, abs_zero]
    positivity

/-- info:
'LatticeGauge.abs_retainedKernelGauge_add_single_sub_le_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_retainedKernelGauge_add_single_sub_le_layerScale

/-- **The pure second differences of the gauge function at the scale of the layers**, centred at
`y` (odd `L ≥ 3`, a domain sequence, `|X(x, ν)| ≤ B ℓ(x)⁻¹`):
`|χ(y + e_ν) - 2 χ(y) + χ(y - e_ν)| ≤ 162 d B ℓ(y)⁻²`; per level `27 / (2 h²)` of the `C¹` profile
(`Abelian.abs_centreBumpInterp_second_sub_le`, `h = ⌊L^{K-i}/2⌋`) times the potential. The constant
`162 d` is fixed before `L`, `N`, `K`, `M`, `ϱ`, `Ω`, `X` and `B`. -/
theorem abs_retainedKernelGauge_second_sub_le_layerScale (hLo : Odd L) (hL : 3 ≤ L)
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      |X l| ≤ B * (Multiscale.layerScale L K Ω l.site)⁻¹)
    (y : ι → ZMod (towerSize L N K)) (ν : ι) :
    |retainedKernelGauge L N K Ω X (y + Pi.single ν 1) - retainedKernelGauge L N K Ω X y -
        (retainedKernelGauge L N K Ω X y - retainedKernelGauge L N K Ω X (y - Pi.single ν 1))| ≤
      162 * Fintype.card ι * B * (Multiscale.layerScale L K Ω y ^ 2)⁻¹ := by
  have hs : 0 < Multiscale.layerScale L K Ω y := Multiscale.layerScale_pos (by omega) y
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  by_cases hy : ∃ i ≤ K, towerIndex L N K i y ∈ levelSites L N K Ω i
  · obtain ⟨i, hi, hyi⟩ := hy
    rw [retainedKernelGauge_eq_of_near hLo (by omega) hΩ X (near_add_single y ν) hi hyi,
      retainedKernelGauge_eq_of_near hLo (by omega) hΩ X (near_self y) hi hyi,
      retainedKernelGauge_eq_of_near hLo (by omega) hΩ X (near_sub_single y ν) hi hyi,
      siteCast_add_single, Abelian.siteCast_sub_single]
    have hlay : Multiscale.layerScale L K Ω y = (L : ℝ) ^ (K - i) := by
      change (L : ℝ) ^ Multiscale.layer K Ω y = _
      rw [((mem_levelSites_towerIndex_iff hΩ hi y).1 hyi).2]
    rw [hlay]
    rcases Nat.eq_or_lt_of_le hi with hiK | hiK
    · have h0 : ∀ z, (if z ∈ levelSites L N K Ω i then
          iterContourPotential L (towerSize L N i) (K - i)
            (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) z else 0) = 0 :=
        fun z ↦ by
          split_ifs
          · exact iterContourPotential_linkTransport_eq_zero_of_eq hi hiK X z
          · rfl
      simp only [centreBumpInterp_apply, h0, zero_mul, sub_self, abs_zero]
      positivity
    · have hpow : 1 < L ^ (K - i) := Nat.one_lt_pow (by omega) (by omega)
      have e := div_mul_two_mul_sub_one_mul_inv_le hLo.pow hpow hd hB
      rw [Nat.cast_pow] at e
      exact (Abelian.abs_centreBumpInterp_second_sub_le hLo.pow hpow _ _ ν).trans
        ((mul_le_mul_of_nonneg_left (abs_ite_iterContourPotential_le_layerScale hLo hL hΩ X hB hX
          hi _) (by positivity)).trans e)
  · have hy' : ∀ i ≤ K, towerIndex L N K i y ∉ levelSites L N K Ω i := fun i hi h ↦ hy ⟨i, hi, h⟩
    rw [retainedKernelGauge_eq_zero_of_near hLo (by omega) X (near_add_single y ν) hy',
      retainedKernelGauge_eq_zero_of_near hLo (by omega) X (near_self y) hy',
      retainedKernelGauge_eq_zero_of_near hLo (by omega) X (near_sub_single y ν) hy']
    simp only [sub_self, abs_zero]
    positivity

/-- info:
'LatticeGauge.abs_retainedKernelGauge_second_sub_le_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_retainedKernelGauge_second_sub_le_layerScale

/-- **The mixed second differences of the gauge function at the scale of the layers** (odd
`L ≥ 3`, a domain sequence, `|X(x, ν)| ≤ B ℓ(x)⁻¹`, `μ ≠ ν`):
`|χ(x + e_μ + e_ν) - χ(x + e_μ) - χ(x + e_ν) + χ(x)| ≤ 61 d B ℓ(x)⁻²`; per level `(9 / (4 h))²`
(`Abelian.abs_centreBumpInterp_mixed_sub_le`). The constant `61 d` is fixed before `L`, `N`, `K`,
`M`, `ϱ`, `Ω`, `X` and `B`. -/
theorem abs_retainedKernelGauge_mixed_sub_le_layerScale (hLo : Odd L) (hL : 3 ≤ L)
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      |X l| ≤ B * (Multiscale.layerScale L K Ω l.site)⁻¹)
    (x : ι → ZMod (towerSize L N K)) {μ ν : ι} (hμν : μ ≠ ν) :
    |retainedKernelGauge L N K Ω X (x + Pi.single μ 1 + Pi.single ν 1) -
        retainedKernelGauge L N K Ω X (x + Pi.single μ 1) -
        (retainedKernelGauge L N K Ω X (x + Pi.single ν 1) - retainedKernelGauge L N K Ω X x)| ≤
      61 * Fintype.card ι * B * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ := by
  have hs : 0 < Multiscale.layerScale L K Ω x := Multiscale.layerScale_pos (by omega) x
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  by_cases hx : ∃ i ≤ K, towerIndex L N K i x ∈ levelSites L N K Ω i
  · obtain ⟨i, hi, hxi⟩ := hx
    rw [retainedKernelGauge_eq_of_near hLo (by omega) hΩ X (near_add_single_add_single x hμν) hi
        hxi,
      retainedKernelGauge_eq_of_near hLo (by omega) hΩ X (near_add_single x μ) hi hxi,
      retainedKernelGauge_eq_of_near hLo (by omega) hΩ X (near_add_single x ν) hi hxi,
      retainedKernelGauge_eq_of_near hLo (by omega) hΩ X (near_self x) hi hxi]
    simp only [siteCast_add_single]
    have hlay : Multiscale.layerScale L K Ω x = (L : ℝ) ^ (K - i) := by
      change (L : ℝ) ^ Multiscale.layer K Ω x = _
      rw [((mem_levelSites_towerIndex_iff hΩ hi x).1 hxi).2]
    rw [hlay]
    rcases Nat.eq_or_lt_of_le hi with hiK | hiK
    · have h0 : ∀ z, (if z ∈ levelSites L N K Ω i then
          iterContourPotential L (towerSize L N i) (K - i)
            (linkTransport (towerSize_eq_towerSize_towerSize_sub L N hi) X) z else 0) = 0 :=
        fun z ↦ by
          split_ifs
          · exact iterContourPotential_linkTransport_eq_zero_of_eq hi hiK X z
          · rfl
      simp only [centreBumpInterp_apply, h0, zero_mul, sub_self, abs_zero]
      positivity
    · have hpow : 1 < L ^ (K - i) := Nat.one_lt_pow (by omega) (by omega)
      have e := sq_div_mul_two_mul_sub_one_mul_inv_le hLo.pow hpow hd hB
      rw [Nat.cast_pow] at e
      exact (Abelian.abs_centreBumpInterp_mixed_sub_le hLo.pow hpow _ _ hμν).trans
        ((mul_le_mul_of_nonneg_left (abs_ite_iterContourPotential_le_layerScale hLo hL hΩ X hB hX
          hi _) (by positivity)).trans e)
  · have hx' : ∀ i ≤ K, towerIndex L N K i x ∉ levelSites L N K Ω i := fun i hi h ↦ hx ⟨i, hi, h⟩
    rw [retainedKernelGauge_eq_zero_of_near hLo (by omega) X (near_add_single_add_single x hμν) hx',
      retainedKernelGauge_eq_zero_of_near hLo (by omega) X (near_add_single x μ) hx',
      retainedKernelGauge_eq_zero_of_near hLo (by omega) X (near_add_single x ν) hx',
      retainedKernelGauge_eq_zero_of_near hLo (by omega) X (near_self x) hx']
    simp only [sub_self, abs_zero]
    positivity

/-- info:
'LatticeGauge.abs_retainedKernelGauge_mixed_sub_le_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_retainedKernelGauge_mixed_sub_le_layerScale

/-- **The pure second differences of the gauge function at the scale of the base point** (odd
`L ≥ 3`, a domain sequence with `ϱ ≥ 1`, `|X(x, ν)| ≤ B ℓ(x)⁻¹`): the gradient of `u = ∇χ` along
`ν` at the link `(x, ν)`, `χ(x + 2 e_ν) - 2 χ(x + e_ν) + χ(x)`, is at most `162 d L² B ℓ(x)⁻²`.
The factor `L²` is the change of the scale across an interface of layers: the base point `x` may be
`L` times coarser than `x + e_ν`, where the second difference is centred. -/
theorem abs_retainedKernelGauge_second_add_single_le_layerScale (hLo : Odd L) (hL : 3 ≤ L)
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 1 ≤ ϱ)
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      |X l| ≤ B * (Multiscale.layerScale L K Ω l.site)⁻¹)
    (x : ι → ZMod (towerSize L N K)) (ν : ι) :
    |retainedKernelGauge L N K Ω X (x + Pi.single ν 1 + Pi.single ν 1) -
        retainedKernelGauge L N K Ω X (x + Pi.single ν 1) -
        (retainedKernelGauge L N K Ω X (x + Pi.single ν 1) - retainedKernelGauge L N K Ω X x)| ≤
      162 * Fintype.card ι * (L : ℝ) ^ 2 * B * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ := by
  have h := abs_retainedKernelGauge_second_sub_le_layerScale hLo hL hΩ X hB hX
    (x + Pi.single ν 1) ν
  rw [add_sub_cancel_right] at h
  refine h.trans ?_
  have ha : 0 < Multiscale.layerScale L K Ω x := Multiscale.layerScale_pos (by omega) x
  have hb : 0 < Multiscale.layerScale L K Ω (x + Pi.single ν 1) :=
    Multiscale.layerScale_pos (by omega) _
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hd : torusDist (x + Pi.single ν 1) x ≤
      ϱ * (L : ℝ) ^ (Multiscale.layer K Ω (x + Pi.single ν 1) + 1) :=
    ((torusDist_comm _ _).trans_le (torusDist_add_single_le x ν)).trans
      (one_le_mul_of_one_le_of_one_le hϱ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))))
  have hab := Multiscale.layerScale_le_mul (k := K) (Ω := Ω) (by omega : 1 ≤ L)
    (Multiscale.layer_le_add_one_of_torusDist_le hΩ.isMultiscaleGeometry.nested
      hΩ.separated_of_one_le hd)
  have hsq : Multiscale.layerScale L K Ω x ^ 2 ≤
      ((L : ℝ) * Multiscale.layerScale L K Ω (x + Pi.single ν 1)) ^ 2 :=
    pow_le_pow_left₀ ha.le hab 2
  have hinv : (Multiscale.layerScale L K Ω (x + Pi.single ν 1) ^ 2)⁻¹ =
      (L : ℝ) ^ 2 * (((L : ℝ) * Multiscale.layerScale L K Ω (x + Pi.single ν 1)) ^ 2)⁻¹ := by
    field_simp
  have hle : (Multiscale.layerScale L K Ω (x + Pi.single ν 1) ^ 2)⁻¹ ≤
      (L : ℝ) ^ 2 * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ := by
    rw [hinv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) (by positivity)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc 162 * (Fintype.card ι : ℝ) * B * (Multiscale.layerScale L K Ω (x + Pi.single ν 1) ^ 2)⁻¹
      ≤ 162 * (Fintype.card ι : ℝ) * B * ((L : ℝ) ^ 2 * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 162 * Fintype.card ι * (L : ℝ) ^ 2 * B * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ := by ring

/-- info:
'LatticeGauge.abs_retainedKernelGauge_second_add_single_le_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_retainedKernelGauge_second_add_single_le_layerScale

/-- **The q-norm of the transferred field** (odd `L ≥ 3`, a domain sequence with `ϱ ≥ 1`): if
`|X(x, ν)| ≤ B ℓ(x)⁻¹` and `|X(x + e_μ, ν) - X(x, ν)| ≤ B ℓ(x)⁻²` (the two parts of
`q(X) = max(|X|_{(-1)}, |∇X|_{(-2)})` at most `B`, `ℓ = layerScale` at the base point of the link),
then `Y = X + ∇χ`, `χ = retainedKernelGauge`, has `|Y(x, ν)| ≤ (1 + 9 d) B ℓ(x)⁻¹` and
`|Y(x + e_μ, ν) - Y(x, ν)| ≤ (1 + 162 d L²) B ℓ(x)⁻²`. Quantifiers: the numerical constants
`1 + 9 d` and `1 + 162 d L²` are fixed by `d` and `L` before `N`, `K`, `M`, `ϱ`, `Ω`, `X` and `B`;
the first is independent of `L`, and `L²` enters only through the pure second differences at an
interface of layers (`abs_retainedKernelGauge_second_add_single_le_layerScale`). -/
theorem abs_add_gradient_retainedKernelGauge_le_layerScale (hLo : Odd L) (hL : 3 ≤ L)
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 1 ≤ ϱ)
    (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hX : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      |X l| ≤ B * (Multiscale.layerScale L K Ω l.site)⁻¹)
    (hX' : ∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
      |X ⟨x + Pi.single μ 1, ν⟩ - X ⟨x, ν⟩| ≤ B * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) :
    (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      |(X + gradient (Pi.single · 1) (retainedKernelGauge L N K Ω X)) ⟨x, ν⟩| ≤
        (1 + 9 * Fintype.card ι) * B * (Multiscale.layerScale L K Ω x)⁻¹) ∧
      ∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
        |(X + gradient (Pi.single · 1) (retainedKernelGauge L N K Ω X)) ⟨x + Pi.single μ 1, ν⟩ -
          (X + gradient (Pi.single · 1) (retainedKernelGauge L N K Ω X)) ⟨x, ν⟩| ≤
        (1 + 162 * Fintype.card ι * (L : ℝ) ^ 2) * B * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ := by
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  refine ⟨fun x ν ↦ ?_, fun x μ ν ↦ ?_⟩
  · change |X ⟨x, ν⟩ + (retainedKernelGauge L N K Ω X (x + Pi.single ν 1) -
      retainedKernelGauge L N K Ω X x)| ≤ _
    refine (abs_add_le _ _).trans ((add_le_add (hX ⟨x, ν⟩)
      (abs_retainedKernelGauge_add_single_sub_le_layerScale hLo hL hΩ X hB hX x ν)).trans
        (le_of_eq ?_))
    change B * (Multiscale.layerScale L K Ω x)⁻¹ + _ = _
    ring
  · have hs : 0 < Multiscale.layerScale L K Ω x := Multiscale.layerScale_pos (by omega) x
    have hsplit : (X + gradient (Pi.single · 1) (retainedKernelGauge L N K Ω X))
          ⟨x + Pi.single μ 1, ν⟩ -
        (X + gradient (Pi.single · 1) (retainedKernelGauge L N K Ω X)) ⟨x, ν⟩ =
        (X ⟨x + Pi.single μ 1, ν⟩ - X ⟨x, ν⟩) +
          (retainedKernelGauge L N K Ω X (x + Pi.single μ 1 + Pi.single ν 1) -
            retainedKernelGauge L N K Ω X (x + Pi.single μ 1) -
            (retainedKernelGauge L N K Ω X (x + Pi.single ν 1) -
              retainedKernelGauge L N K Ω X x)) := by
      change X ⟨x + Pi.single μ 1, ν⟩ +
          (retainedKernelGauge L N K Ω X (x + Pi.single μ 1 + Pi.single ν 1) -
            retainedKernelGauge L N K Ω X (x + Pi.single μ 1)) -
        (X ⟨x, ν⟩ + (retainedKernelGauge L N K Ω X (x + Pi.single ν 1) -
          retainedKernelGauge L N K Ω X x)) = _
      ring
    have hχ : |retainedKernelGauge L N K Ω X (x + Pi.single μ 1 + Pi.single ν 1) -
          retainedKernelGauge L N K Ω X (x + Pi.single μ 1) -
          (retainedKernelGauge L N K Ω X (x + Pi.single ν 1) - retainedKernelGauge L N K Ω X x)| ≤
        162 * Fintype.card ι * (L : ℝ) ^ 2 * B * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ := by
      by_cases hμν : μ = ν
      · subst hμν
        exact abs_retainedKernelGauge_second_add_single_le_layerScale hLo hL hΩ hϱ X hB hX x μ
      · refine (abs_retainedKernelGauge_mixed_sub_le_layerScale hLo hL hΩ X hB hX x hμν).trans ?_
        have hc : (61 : ℝ) * Fintype.card ι ≤ 162 * Fintype.card ι * (L : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hB) (by positivity)
    rw [hsplit]
    refine (abs_add_le _ _).trans ((add_le_add (hX' x μ ν) hχ).trans (le_of_eq ?_))
    ring

/-- info:
'LatticeGauge.abs_add_gradient_retainedKernelGauge_le_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_add_gradient_retainedKernelGauge_le_layerScale

end Level

end LatticeGauge
