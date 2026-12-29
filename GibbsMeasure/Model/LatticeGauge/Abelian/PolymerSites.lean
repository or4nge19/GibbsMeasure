/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusDiameter
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLocalGauge

/-!
# The sites of a small polymer

The geometry of [RN1, App. B] on the native torus. The photon sites form `(ℤ/n M Nc)^ι` at scale
`n` (`n` lattice steps per unit); the unit blocks of side `n` are grouped into the `M`-cubes, and
the cube of a site is `torusBlockIndex M Nc (torusBlockIndex n (M Nc) y)`. Polymers are sets of
cubes in `(ℤ/Nc)^ι` with their torus tree length `d_M`.

* `abs_torusOffset_le_torusBlockIndex`: the periodic offset of two sites is at most `b` times
  that of their blocks of side `b`, plus `b - 1`.
* `abs_torusOffset_le_add`: the triangle inequality for periodic offsets.
* `abs_torusOffset_le_of_mem_polymer` (the diameter estimate): if `d_M(X) ≤ L`, two sites over
  `X` are at most `n M (L + 2) - 1` apart in each coordinate, so `X ⊆ K(c_*, M (L + 2))`
  (`EuclideanSpace.abs_valMinAbs_sub_le_of_torusTreeLength_le`).
* `abs_torusOffset_add_one_le_of_near`: for `L ≥ 3`, every bond within physical distance `1` of
  `X` lies in `K(c_*, 2 L M)`, which is the hypothesis `hnear` of
  `AbelianGauge.Extraction.exists_smallPolymerRepresentative_premises`.
* `sum_abs_torusOffset_le_of_leg`: in three dimensions, every leg site within one lattice step of
  `X` has `|c(a) - c_*|₁ ≤ 9 L M`, which is the hypothesis `hlegs`.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), App. B (the diameter estimate) and the proofs of Propositions 5.1 and 5.2.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

variable {ι : Type*}

/-! ### Sites and blocks -/

section Blocks

variable {b K : ℕ} [NeZero b] [NeZero K]

/-- **Offsets of sites and of their blocks**: on `(ℤ/b K)^ι`, the periodic offset of two sites is
at most `b` times the periodic offset of their blocks of side `b`, plus `b - 1`. -/
theorem abs_torusOffset_le_torusBlockIndex (c s : ι → ZMod (b * K)) (σ : ι) :
    |torusOffset c s σ| ≤
      b * |(torusBlockIndex b K s σ - torusBlockIndex b K c σ).valMinAbs| + (b - 1) := by
  set Δ := (torusBlockIndex b K s σ - torusBlockIndex b K c σ).valMinAbs with hΔ
  have hb : (0 : ℤ) < b := by exact_mod_cast NeZero.pos b
  have hΔc : ((Δ : ℤ) : ZMod K) =
      (((((s σ).val / b : ℕ) : ℤ) - (((c σ).val / b : ℕ) : ℤ) : ℤ) : ZMod K) := by
    rw [hΔ, ZMod.coe_valMinAbs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    rfl
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hΔc
  have ea : ((s σ).val : ℤ) = b * (((s σ).val / b : ℕ) : ℤ) + (((s σ).val % b : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod (s σ).val b).symm
  have ea₀ : ((c σ).val : ℤ) = b * (((c σ).val / b : ℕ) : ℤ) + (((c σ).val % b : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod (c σ).val b).symm
  have hr : |(((s σ).val % b : ℕ) : ℤ) - (((c σ).val % b : ℕ) : ℤ)| ≤ b - 1 := by
    have h1 : (((s σ).val % b : ℕ) : ℤ) < b := by exact_mod_cast Nat.mod_lt _ (NeZero.pos b)
    have h2 : (((c σ).val % b : ℕ) : ℤ) < b := by exact_mod_cast Nat.mod_lt _ (NeZero.pos b)
    rw [abs_le]
    constructor <;> omega
  generalize (((s σ).val / b : ℕ) : ℤ) = qa at ea ht
  generalize (((c σ).val / b : ℕ) : ℤ) = qa₀ at ea₀ ht
  generalize (((s σ).val % b : ℕ) : ℤ) = ra at ea hr
  generalize (((c σ).val % b : ℕ) : ℤ) = ra₀ at ea₀ hr
  have hrep : (((b : ℤ) * Δ + (ra - ra₀) : ℤ) : ZMod (b * K)) = s σ - c σ := by
    have hs : (((s σ).val : ℤ) : ZMod (b * K)) = s σ := by simp
    have hc : (((c σ).val : ℤ) : ZMod (b * K)) = c σ := by simp
    rw [← hs, ← hc, ← Int.cast_sub, ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨t, ?_⟩
    rw [ea, ea₀]
    push_cast
    linear_combination (b : ℤ) * ht
  have h1 := ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hrep
  have h3 : |torusOffset c s σ| ≤ |(b : ℤ) * Δ + (ra - ra₀)| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast h1
  calc |torusOffset c s σ| ≤ |(b : ℤ) * Δ + (ra - ra₀)| := h3
    _ ≤ |(b : ℤ) * Δ| + |ra - ra₀| := abs_add_le _ _
    _ ≤ b * |Δ| + (b - 1) := by
        rw [abs_mul, abs_of_pos hb]
        exact add_le_add le_rfl hr

/-- **The triangle inequality for periodic offsets.** -/
theorem abs_torusOffset_le_add {m : ℕ} [NeZero m] (c s y : ι → ZMod m) (σ : ι) :
    |torusOffset c y σ| ≤ |torusOffset c s σ| + |torusOffset s y σ| := by
  have hrep : ((torusOffset c s σ + torusOffset s y σ : ℤ) : ZMod m) = y σ - c σ := by
    simp only [torusOffset, Int.cast_add, ZMod.coe_valMinAbs]
    ring
  have h1 := ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hrep
  have h2 : |torusOffset c y σ| ≤ |torusOffset c s σ + torusOffset s y σ| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast h1
  exact h2.trans (abs_add_le _ _)

end Blocks

/-! ### The sites of a small polymer -/

section Polymer

variable [Fintype ι] {n M Nc : ℕ} [NeZero n] [NeZero M] [NeZero Nc]

/-- **The diameter estimate on sites** ([RN1, App. B]): on `(ℤ/n M Nc)^ι`, with cubes of side `M`
made of unit blocks of side `n`, two sites over cubes of a polymer of torus tree length at most
`L ≥ 0` have periodic offset at most `n M (L + 2) - 1` in each coordinate: the polymer lies in
`K(c_*, M (L + 2))` around any of its photon sites. -/
theorem abs_torusOffset_le_of_mem_polymer {L : ℝ} (hL : 0 ≤ L) {X : Finset (ι → ZMod Nc)}
    (hX : EuclideanSpace.torusTreeLength Nc X ≤ ENNReal.ofReal L)
    {c s : ι → ZMod (n * (M * Nc))}
    (hc : torusBlockIndex M Nc (torusBlockIndex n (M * Nc) c) ∈ X)
    (hs : torusBlockIndex M Nc (torusBlockIndex n (M * Nc) s) ∈ X) (σ : ι) :
    |((torusOffset c s σ : ℤ) : ℝ)| ≤ n * M * (L + 2) - 1 := by
  have h1 := abs_torusOffset_le_torusBlockIndex c s σ
  have h2 := abs_torusOffset_le_torusBlockIndex (torusBlockIndex n (M * Nc) c)
    (torusBlockIndex n (M * Nc) s) σ
  have h3 := EuclideanSpace.abs_valMinAbs_sub_le_of_torusTreeLength_le hL hX hs hc σ
  have h1' : |((torusOffset c s σ : ℤ) : ℝ)| ≤ n * |((torusBlockIndex n (M * Nc) s σ -
      torusBlockIndex n (M * Nc) c σ).valMinAbs : ℝ)| + (n - 1) := by exact_mod_cast h1
  have h2' : |((torusBlockIndex n (M * Nc) s σ - torusBlockIndex n (M * Nc) c σ).valMinAbs : ℝ)|
      ≤ M * |((torusBlockIndex M Nc (torusBlockIndex n (M * Nc) s) σ -
        torusBlockIndex M Nc (torusBlockIndex n (M * Nc) c) σ).valMinAbs : ℝ)| + (M - 1) := by
    have := h2
    simp only [torusOffset] at this
    exact_mod_cast this
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h4 : |((torusBlockIndex n (M * Nc) s σ - torusBlockIndex n (M * Nc) c σ).valMinAbs : ℝ)|
      ≤ M * (L + 1) + (M - 1) := by nlinarith
  calc |((torusOffset c s σ : ℤ) : ℝ)|
      ≤ n * |((torusBlockIndex n (M * Nc) s σ - torusBlockIndex n (M * Nc) c σ).valMinAbs : ℝ)|
          + (n - 1) := h1'
    _ ≤ n * (M * (L + 1) + (M - 1)) + (n - 1) := by nlinarith
    _ = n * M * (L + 2) - 1 := by ring

/-- **The bonds near a small polymer** ([RN1, proof of prop:rg-small-polymer-representatives]):
for a polymer with `d_M(X) ≤ L`, `L ≥ 3`, every bond whose site lies within physical distance `1`
(`n` lattice steps) of a site over `X` has `|l - c_*|_∞ + 1 ≤ n · 2 L M` (`M (L + 2) + 2 ≤ 2 L M`),
the hypothesis `hnear` of `exists_smallPolymerRepresentative_premises`. -/
theorem abs_torusOffset_add_one_le_of_near {L : ℕ} (hL : 3 ≤ L) {X : Finset (ι → ZMod Nc)}
    (hX : EuclideanSpace.torusTreeLength Nc X ≤ L) {c y : ι → ZMod (n * (M * Nc))}
    (hc : torusBlockIndex M Nc (torusBlockIndex n (M * Nc) c) ∈ X)
    (hy : ∃ s, torusBlockIndex M Nc (torusBlockIndex n (M * Nc) s) ∈ X ∧
      ∀ σ, |torusOffset s y σ| ≤ n) (σ : ι) :
    |((torusOffset c y σ : ℤ) : ℝ)| + 1 ≤ n * (2 * L * M) := by
  obtain ⟨s, hs, hsy⟩ := hy
  have hX' : EuclideanSpace.torusTreeLength Nc X ≤ ENNReal.ofReal L := by
    rwa [ENNReal.ofReal_natCast]
  have h1 := abs_torusOffset_le_of_mem_polymer (Nat.cast_nonneg L) hX' hc hs σ
  have h2 : |((torusOffset s y σ : ℤ) : ℝ)| ≤ n := by exact_mod_cast hsy σ
  have h3 : |((torusOffset c y σ : ℤ) : ℝ)| ≤
      |((torusOffset c s σ : ℤ) : ℝ)| + |((torusOffset s y σ : ℤ) : ℝ)| := by
    exact_mod_cast abs_torusOffset_le_add c s y σ
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hkey : (M : ℝ) * (L + 2) + 1 ≤ 2 * L * M := by nlinarith
  nlinarith

/-- **The legs of a small polymer** ([RN1, proof of prop:rg-small-polymer-kernel-comparison]): in
three dimensions, for a polymer with `d_M(X) ≤ L`, `L ≥ 1`, every leg site within one lattice step
of a site over `X` has `|c(a) - c_*|₁ ≤ n · 9 L M` (`3 (M (L + 2) + 1) ≤ 9 L M` in physical
units), the hypothesis `hlegs` of `exists_smallPolymerRepresentative_premises`. -/
theorem sum_abs_torusOffset_le_of_leg (hι : Fintype.card ι = 3) {L : ℕ} (hL : 1 ≤ L)
    {X : Finset (ι → ZMod Nc)} (hX : EuclideanSpace.torusTreeLength Nc X ≤ L)
    {c y : ι → ZMod (n * (M * Nc))}
    (hc : torusBlockIndex M Nc (torusBlockIndex n (M * Nc) c) ∈ X)
    (hy : ∃ s, torusBlockIndex M Nc (torusBlockIndex n (M * Nc) s) ∈ X ∧
      ∀ σ, |torusOffset s y σ| ≤ 1) :
    ∑ σ, |((torusOffset c y σ : ℤ) : ℝ)| ≤ n * (9 * L * M) := by
  obtain ⟨s, hs, hsy⟩ := hy
  have hX' : EuclideanSpace.torusTreeLength Nc X ≤ ENNReal.ofReal L := by
    rwa [ENNReal.ofReal_natCast]
  have hσ (σ : ι) : |((torusOffset c y σ : ℤ) : ℝ)| ≤ n * M * (L + 2) := by
    have h1 := abs_torusOffset_le_of_mem_polymer (Nat.cast_nonneg L) hX' hc hs σ
    have h2 : |((torusOffset s y σ : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast hsy σ
    have h3 : |((torusOffset c y σ : ℤ) : ℝ)| ≤
        |((torusOffset c s σ : ℤ) : ℝ)| + |((torusOffset s y σ : ℤ) : ℝ)| := by
      exact_mod_cast abs_torusOffset_le_add c s y σ
    linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  calc ∑ σ, |((torusOffset c y σ : ℤ) : ℝ)| ≤ ∑ _σ : ι, (n : ℝ) * M * (L + 2) :=
        sum_le_sum fun σ _ ↦ hσ σ
    _ = 3 * ((n : ℝ) * M * (L + 2)) := by rw [sum_const, card_univ, hι, nsmul_eq_mul]; norm_num
    _ ≤ n * (9 * L * M) := by nlinarith [mul_nonneg hn hM]

end Polymer

end LatticeGauge.Abelian
