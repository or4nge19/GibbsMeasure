/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerGeometry
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusDiameter
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLocalGauge
public import GibbsMeasure.Model.LatticeGauge.Abelian.PolymerSites
public import GibbsMeasure.Model.LatticeGauge.RegularClass

/-!
# The geometry of a small polymer around a centre

[RN1, App. B] (the diameter and lifting estimates): the lattice sites of the cubes of a small
polymer lie in a box around a centre which does not reach the seam of the torus. This file gives
the premise `hgeom` of the contraction of a small polymer
(`weightedCoeffNorm_map_le_of_smallPolymer_scaled`,
`activityNorm_reblockFamily_adjustFamily_remainderFamily_le`).

* `natAbs_valMinAbs_sub_le_torusCoarse`: two sites in blocks of side `s` (`torusCoarse s K`) at
  block offset `d` are at offset at most `s |d| + s - 1`.
* `abs_torusOffset_le_of_torusFreeTreeLength_le`: for a polymer `X` of blocks with free-net size
  at most `L`, every site over `X` is within `s (L + 1) + s - 1` of a site `c` over `X` in each
  direction (`EuclideanSpace.abs_valMinAbs_sub_le_of_torusFreeTreeLength_le`).
* `exists_centre_near_legs`: if the bonds read near `X` and the photon sites of the legs of `X`
  are within one step of a site over `X` (the bonds within distance one of `X`; the ordinary legs
  over `X` and the pairs admissible for `X`, whose first photon site is in `X` or one bond of type
  `3` away), then around that centre `|offset| + 1 ≤ s (L + 2) + 1` on the bonds and
  `∑ |offset| ≤ #ι s (L + 2)` on the legs.
* `exists_centre_hgeom`: with `s = n M`, `L ≥ 3` and `#ι = 3` these are the bounds
  `n (2 L M)` and `n (9 L M)` of `hgeom`; `torusFreeTreeLength_le_ofReal_of_size_le` converts the
  smallness `d_M(X) ≤ L` of a wall-connected polymer.
* `natAbs_valMinAbs_sub_le_cubeIndex`: the `M`-cubes `cubeIndex s K` of a torus `(ℤ/m)^ι` with
  `s K = m` are blocks with the offset bound; `exists_centre_hgeom_cubeIndex`: `hgeom` at the
  `M`-cubes of the contraction from the smallness `d_M(X) ≤ L`.
* `abs_torusOffset_site_le_of_endpoint`: a bond with an endpoint within `ρ` steps of a site over
  `X` has its site within `s (L + 2) + ρ` of any site over `X` (the bonds of [RN1,
  eq:rg-small-polymer-gauge-identity]).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), App. B (eq:polymer-diameter) and §5 (the small polymer representatives).
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian EuclideanSpace

namespace AbelianGauge.Extraction

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- `|s d + (r - r')| ≤ s |d| + s - 1` for `r, r' < s`. -/
theorem natAbs_mul_add_sub_le {s r r' : ℕ} (hr : r < s) (hr' : r' < s) (d : ℤ) :
    ((((s : ℤ) * d + ((r : ℤ) - r')).natAbs : ℕ) : ℝ) ≤ s * ((d.natAbs : ℕ) : ℝ) + (s - 1) := by
  rw [Nat.cast_natAbs, Nat.cast_natAbs]
  push_cast
  have h1 : (r : ℝ) + 1 ≤ s := by exact_mod_cast hr
  have h2 : (r' : ℝ) + 1 ≤ s := by exact_mod_cast hr'
  have h3 : |(r : ℝ) - r'| ≤ s - 1 := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) r']
  calc |(s : ℝ) * d + ((r : ℝ) - r')| ≤ |(s : ℝ) * d| + |(r : ℝ) - r'| := abs_add_le _ _
    _ ≤ s * |(d : ℝ)| + (s - 1) := by
        rw [abs_mul, Nat.abs_cast]
        linarith

omit [Fintype ι] in
/-- **Sites in blocks at block offset `d` are at offset at most `s |d| + s - 1`.** -/
theorem natAbs_valMinAbs_sub_le_torusCoarse {s K : ℕ} [NeZero s] [NeZero K]
    (y y' : ι → ZMod (s * K)) (σ : ι) :
    (((y σ - y' σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      s * ((Int.natAbs (ZMod.valMinAbs (EuclideanSpace.torusCoarse s K y σ -
        EuclideanSpace.torusCoarse s K y' σ)) : ℕ) : ℝ) + (s - 1) := by
  set a := (y σ).val with ha
  set a' := (y' σ).val with ha'
  set d := (EuclideanSpace.torusCoarse s K y σ - EuclideanSpace.torusCoarse s K y' σ).valMinAbs
    with hd
  have hs0 : 0 < s := NeZero.pos s
  have hdK : ((d : ℤ) : ZMod K) = ((((a / s : ℕ) : ℤ) - ((a' / s : ℕ) : ℤ) : ℤ) : ZMod K) := by
    rw [hd, ZMod.coe_valMinAbs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    rfl
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ K).1 hdK
  have hy : y σ - y' σ =
      ((((s : ℤ) * d + (((a % s : ℕ) : ℤ) - ((a' % s : ℕ) : ℤ))) : ℤ) : ZMod (s * K)) := by
    have h1 : y σ = (((a : ℕ) : ℤ) : ZMod (s * K)) := by simp [ha]
    have h2 : y' σ = (((a' : ℕ) : ℤ) : ZMod (s * K)) := by simp [ha']
    rw [h1, h2, ← Int.cast_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨-t, ?_⟩
    have e1 := Nat.div_add_mod a s
    have e2 := Nat.div_add_mod a' s
    have e1' : ((a : ℕ) : ℤ) = s * ((a / s : ℕ) : ℤ) + ((a % s : ℕ) : ℤ) := by
      exact_mod_cast e1.symm
    have e2' : ((a' : ℕ) : ℤ) = s * ((a' / s : ℕ) : ℤ) + ((a' % s : ℕ) : ℤ) := by
      exact_mod_cast e2.symm
    rw [Nat.cast_mul]
    linear_combination (-(s : ℤ)) * ht - e1' + e2'
  have hle := ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hy.symm
  exact (by exact_mod_cast hle : (((y σ - y' σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
    ((((s : ℤ) * d + (((a % s : ℕ) : ℤ) - ((a' % s : ℕ) : ℤ))).natAbs : ℕ) : ℝ)).trans
    (natAbs_mul_add_sub_le (Nat.mod_lt a hs0) (Nat.mod_lt a' hs0) d)

/-- **The sites over a polymer of small size lie in a box** ([RN1, eq:polymer-diameter]):
for a block map `cb` with the offset bound `hcb` (blocks of side `s`) and a polymer `X` of blocks
of free-net size at most `L ≥ 0`, every site over `X` is within `s (L + 1) + s - 1` of the
site `c` in each direction, for any site `c` over `X`. -/
theorem abs_torusOffset_le_of_torusFreeTreeLength_le {T K : ℕ} [NeZero K]
    (cb : (ι → ZMod T) → ι → ZMod K) {s : ℕ}
    (hcb : ∀ y y' σ, (((y σ - y' σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      s * (((cb y σ - cb y' σ).valMinAbs.natAbs : ℕ) : ℝ) + (s - 1))
    {X : Finset (ι → ZMod K)} {L : ℝ} (hL : 0 ≤ L)
    (hX : torusFreeTreeLength K X ≤ ENNReal.ofReal L) {c y : ι → ZMod T} (hc : cb c ∈ X)
    (hy : cb y ∈ X) (σ : ι) :
    |((torusOffset c y σ : ℤ) : ℝ)| ≤ s * (L + 1) + (s - 1) := by
  have h := abs_valMinAbs_sub_le_of_torusFreeTreeLength_le hL hX hy hc σ
  rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
  have h2 := hcb y c σ
  rw [torusOffset, ← Int.cast_abs, ← Nat.cast_natAbs]
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  nlinarith

/-- **A centre for the bonds and legs of a small polymer** ([RN1, App. B, §5]): if the base
points of the bonds read near `X` lie within `ρ` steps, and the photon sites of the legs of `X`
within one step (in every direction), of a site over `X`, there is a centre `c` with
`|offset| + 1 ≤ s (L + 2) + ρ` on the bonds and `∑ |offset| ≤ #ι s (L + 2)` on the legs. -/
theorem exists_centre_near_legs {T K : ℕ} [NeZero T] [NeZero K]
    (cb : (ι → ZMod T) → ι → ZMod K) {s : ℕ}
    (hcb : ∀ y y' σ, (((y σ - y' σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      s * (((cb y σ - cb y' σ).valMinAbs.natAbs : ℕ) : ℝ) + (s - 1))
    (hsurj : Function.Surjective cb) {G : Type*}
    {near : Finset (ι → ZMod K) → Set (LatticeLink (ι → ZMod T) ι)}
    {legs : Finset (ι → ZMod K) → Set G} {site : G → ι → ZMod T} {X : Finset (ι → ZMod K)}
    (hXne : X.Nonempty) {L : ℝ} (hL : 0 ≤ L) (hX : torusFreeTreeLength K X ≤ ENNReal.ofReal L)
    {ρ : ℝ}
    (hnear : ∀ l ∈ near X, ∃ y, cb y ∈ X ∧ ∀ σ, |(((l.site σ - y σ).valMinAbs : ℤ) : ℝ)| ≤ ρ)
    (hlegs : ∀ g ∈ legs X, ∃ y, cb y ∈ X ∧ ∀ σ, |(((site g σ - y σ).valMinAbs : ℤ) : ℝ)| ≤ 1) :
    ∃ c : ι → ZMod T,
      (∀ l ∈ near X, ∀ σ, |((torusOffset c l.site σ : ℤ) : ℝ)| + 1 ≤ s * (L + 2) + ρ) ∧
        ∀ g ∈ legs X, ∑ σ, |((torusOffset c (site g) σ : ℤ) : ℝ)| ≤
          Fintype.card ι * (s * (L + 2)) := by
  obtain ⟨x₀, hx₀⟩ := hXne
  obtain ⟨c, hc⟩ := hsurj x₀
  have hc' : cb c ∈ X := hc ▸ hx₀
  -- `t` steps from a site over `X`
  have hstep : ∀ (t : ℝ) z y, cb y ∈ X → (∀ σ, |(((z σ - y σ).valMinAbs : ℤ) : ℝ)| ≤ t) →
      ∀ σ, |((torusOffset c z σ : ℤ) : ℝ)| ≤ s * (L + 2) - 1 + t := by
    intro t z y hy hzy σ
    have h1 := abs_torusOffset_le_of_torusFreeTreeLength_le cb hcb hL hX hc' hy σ
    have htri : ((z σ - c σ).valMinAbs.natAbs : ℝ) ≤
        ((z σ - y σ).valMinAbs.natAbs : ℝ) + ((y σ - c σ).valMinAbs.natAbs : ℝ) := by
      have h := ZMod.natAbs_valMinAbs_add_le (z σ - y σ) (y σ - c σ)
      rw [sub_add_sub_cancel] at h
      exact_mod_cast h.trans (Int.natAbs_add_le _ _)
    have h2 := hzy σ
    rw [torusOffset] at h1 ⊢
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h1 h2 ⊢
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  refine ⟨c, fun l hl σ ↦ ?_, fun g hg ↦ ?_⟩
  · obtain ⟨y, hy, hly⟩ := hnear l hl
    linarith [hstep ρ _ y hy hly σ]
  · obtain ⟨y, hy, hgy⟩ := hlegs g hg
    calc ∑ σ, |((torusOffset c (site g) σ : ℤ) : ℝ)| ≤ ∑ _σ : ι, (s * (L + 2) : ℝ) :=
          sum_le_sum fun σ _ ↦ by linarith [hstep 1 _ y hy hgy σ]
      _ = Fintype.card ι * (s * (L + 2)) := by rw [sum_const, card_univ, nsmul_eq_mul]

omit [Fintype ι] in
/-- **The blocks of side `s` satisfy the offset bound** of `exists_centre_near_legs`. -/
theorem torusCoarse_offset_bound {s K : ℕ} [NeZero s] [NeZero K] (y y' : ι → ZMod (s * K))
    (σ : ι) :
    (((y σ - y' σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      s * ((Int.natAbs (ZMod.valMinAbs (EuclideanSpace.torusCoarse s K y σ -
        EuclideanSpace.torusCoarse s K y' σ)) : ℕ) : ℝ) + (s - 1) :=
  natAbs_valMinAbs_sub_le_torusCoarse y y' σ

omit [Fintype ι] in
/-- **Every block has a site**: `torusCoarse` is surjective. -/
theorem torusCoarse_surjective {s K : ℕ} [NeZero s] [NeZero K] :
    Function.Surjective (EuclideanSpace.torusCoarse (ι := ι) s K) := by
  intro k
  refine ⟨fun i ↦ (((s * (k i).val : ℕ)) : ZMod (s * K)), funext fun i ↦ ?_⟩
  have hs0 : 0 < s := NeZero.pos s
  have hlt : s * (k i).val < s * K := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (k i)) hs0
  simp only [EuclideanSpace.torusCoarse]
  rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ hs0, ZMod.natCast_zmod_val]

/-- **The smallness of a wall-connected polymer** as a free-net bound: `d_M(X) ≤ L` is
`torusFreeTreeLength N X ≤ L`. -/
theorem torusFreeTreeLength_le_ofReal_of_size_le {N : ℕ} [NeZero N]
    {X : Finset (Fin 3 → ZMod N)}
    (hX : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod N)).induce
      (X : Set (Fin 3 → ZMod N))).Connected) {L : ℝ} (h : Polymer.size N X ≤ L) :
    torusFreeTreeLength N X ≤ ENNReal.ofReal L :=
  (ENNReal.le_ofReal_iff_toReal_le (torusFreeTreeLength_ne_top hX)
    ((Polymer.size_nonneg X).trans h)).2 h

/-- **`hgeom`** of `activityNorm_reblockFamily_adjustFamily_remainderFamily_le` ([RN1, App. B]):
in three dimensions, with blocks of `s = n M` sites (the `M`-cubes at mesh `1/n`), a small
wall-connected polymer (`d_M(X) ≤ L`, `L ≥ 4`) whose bonds read near `X` have base points within
`n + 1` steps of a site over `X` (the bonds with an end point at distance at most one,
`nearLinks n`) and whose leg sites lie within one step of a site over `X` has a centre with
`|offset| + 1 ≤ n (2 L M)` on the bonds and `∑ |offset| ≤ n (9 L M)` on the legs ([RN1,
RNM1.tex:1390–1392]: `M (L + 2) + 2 ≤ 2 L M`). -/
theorem exists_centre_hgeom (hι : Fintype.card ι = 3) {T K n M L : ℕ} [NeZero T] [NeZero K]
    (cb : (ι → ZMod T) → ι → ZMod K)
    (hcb : ∀ y y' σ, (((y σ - y' σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      (n * M : ℕ) * (((cb y σ - cb y' σ).valMinAbs.natAbs : ℕ) : ℝ) + ((n * M : ℕ) - 1))
    (hsurj : Function.Surjective cb) (hnM : 1 ≤ n * M) (hL : 4 ≤ L) {G : Type*}
    {near : Finset (ι → ZMod K) → Set (LatticeLink (ι → ZMod T) ι)}
    {legs : Finset (ι → ZMod K) → Set G} {site : G → ι → ZMod T} {X : Finset (ι → ZMod K)}
    (hXne : X.Nonempty) (hX : torusFreeTreeLength K X ≤ ENNReal.ofReal L)
    (hnear : ∀ l ∈ near X, ∃ y, cb y ∈ X ∧
      ∀ σ, |(((l.site σ - y σ).valMinAbs : ℤ) : ℝ)| ≤ n + 1)
    (hlegs : ∀ g ∈ legs X, ∃ y, cb y ∈ X ∧ ∀ σ, |(((site g σ - y σ).valMinAbs : ℤ) : ℝ)| ≤ 1) :
    ∃ c : ι → ZMod T,
      (∀ l ∈ near X, ∀ σ, |((torusOffset c l.site σ : ℤ) : ℝ)| + 1 ≤ n * (2 * L * M)) ∧
        ∀ g ∈ legs X, ∑ σ, |((torusOffset c (site g) σ : ℤ) : ℝ)| ≤ n * (9 * L * M) := by
  obtain ⟨c, hc1, hc2⟩ := exists_centre_near_legs cb hcb hsurj hXne (Nat.cast_nonneg L) hX hnear
    hlegs
  have hs : (1 : ℝ) ≤ (n * M : ℕ) := by exact_mod_cast hnM
  have hL' : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (left_ne_zero_of_mul (Nat.one_le_iff_ne_zero.1 hnM))
  have hM1 : (1 : ℝ) ≤ M := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (right_ne_zero_of_mul (Nat.one_le_iff_ne_zero.1 hnM))
  refine ⟨c, fun l hl σ ↦ (hc1 l hl σ).trans ?_, fun g hg ↦ (hc2 g hg).trans ?_⟩
  · push_cast at hs ⊢
    have hnM' : (n : ℝ) ≤ n * M := le_mul_of_one_le_right (by linarith) hM1
    nlinarith
  · rw [hι]
    push_cast at hs ⊢
    nlinarith

omit [Fintype ι] in
/-- **The cubes of side `s` of `(ℤ/m)^ι`, `s K = m`, satisfy the offset bound** of
`exists_centre_near_legs` (`natAbs_valMinAbs_sub_le_torusCoarse`). -/
theorem natAbs_valMinAbs_sub_le_cubeIndex {s K m : ℕ} [NeZero s] [NeZero K] (h : s * K = m)
    (y y' : ι → ZMod m) (σ : ι) :
    (((y σ - y' σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      s * (((cubeIndex s K y σ - cubeIndex s K y' σ).valMinAbs.natAbs : ℕ) : ℝ) + (s - 1) := by
  subst h
  exact natAbs_valMinAbs_sub_le_torusCoarse y y' σ

omit [Fintype ι] in
/-- **The far endpoint of a bond is one step from its site**:
`|(l.site - (l.site + e_{l.dir}))_σ| ≤ 1`. -/
theorem abs_torusOffset_target_site_le {T : ℕ} [DecidableEq ι] (l : LatticeLink (ι → ZMod T) ι)
    (σ : ι) :
    |torusOffset (l.target (Pi.single · 1)) l.site σ| ≤ 1 := by
  simp only [torusOffset, LatticeLink.target, Pi.add_apply, sub_add_cancel_left]
  rw [Int.abs_eq_natAbs, ZMod.natAbs_valMinAbs_neg]
  have h : ((Pi.single l.dir (1 : ZMod T) : ι → ZMod T) σ).valMinAbs.natAbs ≤ 1 := by
    by_cases hσ : σ = l.dir
    · subst hσ
      rw [Pi.single_eq_same]
      rcases Nat.eq_zero_or_pos T with hT | hT
      · subst hT
        simp [ZMod.valMinAbs]
      · have : NeZero T := ⟨hT.ne'⟩
        rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_one_eq_one_mod]
        exact (min_le_left _ _).trans (Nat.mod_le 1 T)
    · rw [Pi.single_eq_of_ne hσ, ZMod.valMinAbs_zero]
      simp
  exact_mod_cast h

/-- **The bonds with an endpoint near a polymer** ([RN1, eq:rg-small-polymer-gauge-identity]):
for a block map `cb` with the offset bound `hcb` (blocks of side `s`), a polymer `X` of free-net
size at most `L ≥ 0` and a site `c` over `X`, a bond with an endpoint (`l.site` or
`l.target`) within `ρ` steps of a site over `X` has `|l.site - c|_∞ ≤ s (L + 2) + ρ`. -/
theorem abs_torusOffset_site_le_of_endpoint [DecidableEq ι] {T K : ℕ} [NeZero T] [NeZero K]
    (cb : (ι → ZMod T) → ι → ZMod K) {s : ℕ}
    (hcb : ∀ y y' σ, (((y σ - y' σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      s * (((cb y σ - cb y' σ).valMinAbs.natAbs : ℕ) : ℝ) + (s - 1))
    {X : Finset (ι → ZMod K)} {L : ℝ} (hL : 0 ≤ L)
    (hX : torusFreeTreeLength K X ≤ ENNReal.ofReal L) {c : ι → ZMod T} (hc : cb c ∈ X)
    {l : LatticeLink (ι → ZMod T) ι} {ρ : ℤ}
    (hl : ∃ x, (x = l.site ∨ x = l.target (Pi.single · 1)) ∧
      ∃ y, cb y ∈ X ∧ ∀ σ, |torusOffset y x σ| ≤ ρ) (σ : ι) :
    |((torusOffset c l.site σ : ℤ) : ℝ)| ≤ s * (L + 2) + ρ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hl
  have h1 := abs_torusOffset_le_of_torusFreeTreeLength_le cb hcb hL hX hc hy σ
  have h2 : |((torusOffset y x σ : ℤ) : ℝ)| ≤ ρ := by exact_mod_cast hxy σ
  have h3 : |((torusOffset x l.site σ : ℤ) : ℝ)| ≤ 1 := by
    rcases hx with rfl | rfl
    · simp [torusOffset]
    · exact_mod_cast abs_torusOffset_target_site_le l σ
  have h4 : |((torusOffset c l.site σ : ℤ) : ℝ)| ≤ |((torusOffset c y σ : ℤ) : ℝ)| +
      |((torusOffset y x σ : ℤ) : ℝ)| + |((torusOffset x l.site σ : ℤ) : ℝ)| := by
    have t1 := abs_torusOffset_le_add c y l.site σ
    have t2 := abs_torusOffset_le_add y x l.site σ
    have : |torusOffset c l.site σ| ≤ |torusOffset c y σ| + |torusOffset y x σ| +
        |torusOffset x l.site σ| := by linarith
    exact_mod_cast this
  linarith

/-- **`hgeom` at the `M`-cubes of the contraction** ([RN1, App. B]): on the sites
`(ℤ/n (L N_u))³` with the `M`-cubes `cubeIndex (n M) (L N_c)`, `M N_c = N_u`, a small
wall-connected polymer (`d_M(X) ≤ L`, `L ≥ 4`) whose bonds read near `X` have base points within
`n + 1` steps, and whose leg sites lie within one step, of a site over `X` has the centre of the
premise `hgeom` of `activityNorm_reblockFamily_adjustFamily_remainderFamily_le`. -/
theorem exists_centre_hgeom_cubeIndex {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero Nu]
    [NeZero Nc] (hMN : M * Nc = Nu) (hM : 0 < M) (hL : 4 ≤ L) {G : Type*}
    {near : Finset (Fin 3 → ZMod (L * Nc)) →
      Set (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3))}
    {legs : Finset (Fin 3 → ZMod (L * Nc)) → Set G} {site : G → Fin 3 → ZMod (n * (L * Nu))}
    {X : Finset (Fin 3 → ZMod (L * Nc))}
    (hXc : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Nc))).induce
      (X : Set (Fin 3 → ZMod (L * Nc)))).Connected) (hXs : Polymer.size (L * Nc) X ≤ L)
    (hnear : ∀ l ∈ near X, ∃ y, cubeIndex (n * M) (L * Nc) y ∈ X ∧
      ∀ σ, |(((l.site σ - y σ).valMinAbs : ℤ) : ℝ)| ≤ n + 1)
    (hlegs : ∀ g ∈ legs X, ∃ y, cubeIndex (n * M) (L * Nc) y ∈ X ∧
      ∀ σ, |(((site g σ - y σ).valMinAbs : ℤ) : ℝ)| ≤ 1) :
    ∃ c : Fin 3 → ZMod (n * (L * Nu)),
      (∀ l ∈ near X, ∀ σ, |((torusOffset c l.site σ : ℤ) : ℝ)| + 1 ≤ n * (2 * L * M)) ∧
        ∀ g ∈ legs X, ∑ σ, |((torusOffset c (site g) σ : ℤ) : ℝ)| ≤ n * (9 * L * M) := by
  have : NeZero M := ⟨hM.ne'⟩
  have hm : n * M * (L * Nc) = n * (L * Nu) := by rw [← hMN]; ring
  have hsurj : ∀ m (h : n * M * (L * Nc) = m), Function.Surjective
      (cubeIndex (ι := Fin 3) (n := m) (n * M) (L * Nc)) := fun m h ↦ by
    subst h
    exact torusCoarse_surjective
  obtain ⟨⟨x₀, hx₀⟩⟩ := hXc.nonempty
  exact exists_centre_hgeom (Fintype.card_fin 3) _ (natAbs_valMinAbs_sub_le_cubeIndex hm)
    (hsurj _ hm) (Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne n) hM.ne')) hL ⟨x₀, hx₀⟩
    (torusFreeTreeLength_le_ofReal_of_size_le hXc hXs) hnear hlegs

end AbelianGauge.Extraction
