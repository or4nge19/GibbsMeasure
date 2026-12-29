/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineAverage
public import GibbsMeasure.Model.LatticeGauge.SmallField
public import GibbsMeasure.Model.LatticeGauge.AxialEstimate

/-!
# The intertwining defect of the line average

The line sums of a gradient telescope for every field `U`
(`levelLineSum_torusDiffMatrix_mulVec`): `Q_j(D_U w)(y, μ) = ∑_{x ∈ B_j(y)} T_j(x) P_{L^j}(x)
w(x + L^j e μ) - (Q'_j w)(y)`. The first sum is the block sum `(Q'_j w)(y + L^j e μ)` transported
by the straight coarse link `V(y, μ) = P_{L^j}(y)` up to the transports of two paths from `y` to
`x + L^j e μ`: axially to `x` then straight, or straight to `y + L^j e μ` then axially. The two
words are rearrangements of each other, so by the discrete Stokes bound
(`norm_pathHolonomy_sub_le_of_perm`) the transports differ by at most `((d + 1) L^j)² δ` if every
plaquette is within `δ` of `1` (`norm_blockTransport_mul_lineTransport_sub_le`). With
`δ = ε₀ L^{-2j}` this is `(d + 1)² ε₀`: the curvature defect of CMP 98 (1985), Sect. C,
(60)–(63), in the bound `hQX` of `Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect`.

The plaquette bound here is on every plaquette; the bound local to the two blocks, needed when the
plaquettes are small only near `S` (`IsSmallAt`), is owed.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*}
  [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The intertwining defect** for a field with every plaquette within `δ` of `1`: for `x` in the
`j`-block of `y = blockCorner L j x`, the two transports from `y` to `x + L^j e μ` (axially to `x`,
then straight; straight to `y + L^j e μ`, then axially) differ by at most `((d + 1) L^j)² δ`
(the discrete Stokes bound `norm_pathHolonomy_sub_le_of_perm`, the words being rearrangements). -/
theorem norm_blockTransport_mul_lineTransport_sub_le {L j : ℕ} (hL : 0 < L) (hLn : L ^ j ∣ n)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {δ : ℝ}
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ δ)
    (hδ : 0 ≤ δ) (x : ι → ZMod n) (μ : ι) :
    ‖((blockTransport o L j U x * lineTransport U x μ (L ^ j) : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) -
      ((lineTransport U (blockCorner L j x) μ (L ^ j) *
        blockTransport o L j U (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)‖ ≤
      (((Fintype.card ι + 1) * L ^ j : ℕ) : ℝ) ^ 2 * δ := by
  set a : ι → ℤ := fun ν ↦ (((x ν - blockCorner L j x ν).val : ℕ) : ℤ) with ha
  set y := blockCorner L j x
  have hy' : blockCorner L j (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
      y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) := blockCorner_add_pow_smul_single hL hLn x μ
  have ha' : (fun ν ↦ ((((x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) ν -
      (y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) ν).val : ℕ) : ℤ)) = a := by
    funext ν
    simp only [Pi.add_apply, add_sub_add_right_eq_sub, ha, y]
  have hb : 0 < L ^ j := pow_pos hL j
  have hval : ∀ ν, x ν - y ν = (((x ν).val % L ^ j : ℕ) : ZMod n) := by
    intro ν
    have h := Nat.mod_add_div (x ν).val (L ^ j)
    simp only [y, blockCorner]
    rw [sub_eq_iff_eq_add, ← Nat.cast_add, mul_comm ((x ν).val / L ^ j), h,
      ZMod.natCast_zmod_val]
  have hlt : ∀ ν, (x ν).val % L ^ j < n := fun ν ↦
    (Nat.mod_lt _ hb).trans_le (Nat.le_of_dvd (NeZero.pos n) hLn)
  have ha_eq : ∀ ν, a ν = (((x ν).val % L ^ j : ℕ) : ℤ) := by
    intro ν
    simp only [ha, hval ν, ZMod.val_natCast_of_lt (hlt ν)]
  have hend : pathEnd (Pi.single · 1) y (axialWord o a) = x := by
    rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
    funext ν
    simp only [Pi.add_apply, ha_eq ν, Int.cast_natCast, ← hval ν, add_sub_cancel]
  have h1 : blockTransport o L j U x * lineTransport U x μ (L ^ j) =
      pathHolonomy (Pi.single · 1) U y (axialWord o a ++ List.replicate (L ^ j) (μ, true)) := by
    rw [pathHolonomy_append, hend]
    rfl
  have h2 : lineTransport U y μ (L ^ j) *
      blockTransport o L j U (x + (L ^ j) • (Pi.single μ 1 : ι → ZMod n)) =
      pathHolonomy (Pi.single · 1) U y (List.replicate (L ^ j) (μ, true) ++ axialWord o a) := by
    rw [pathHolonomy_append, pathEnd_replicate, blockTransport, hy', ha']
    rfl
  rw [h1, h2]
  refine (norm_pathHolonomy_sub_le_of_perm hU hδ List.perm_append_comm y).trans ?_
  have hoff : ∀ ν, (a ν).natAbs ≤ L ^ j := fun ν ↦ by
    rw [ha_eq ν, Int.natAbs_natCast]
    exact (Nat.mod_lt _ hb).le
  have hlen : (axialWord o a ++ List.replicate (L ^ j) (μ, true)).length ≤
      (Fintype.card ι + 1) * L ^ j := by
    rw [List.length_append, List.length_replicate, add_mul, one_mul]
    exact Nat.add_le_add_right (length_axialWord_le ho hoff) _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (by exact_mod_cast hlen) 2) hδ


end LatticeGauge.Multiscale
