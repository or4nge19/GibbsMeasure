/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.IterContourRecursion
public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanGreen
public import GibbsMeasure.Model.LatticeGauge.AxialEstimate

/-!
# From the kernel of the straight-line averages to the kernel of the root averages, on a level

The root average of `k` steps (`iterBlockAverage`, the double-contour average of T. Bałaban,
CMP 109 (1987), (0.4), iterated) of a gauge transform `X + ∇χ` of a field is its straight-line
average plus the gradient of `χ ∘ c - P X`, `c` the iterated centres and `P` the contour
potential (`iterBlockAverage_add_gradient_apply`):

  `Q_W (X + ∇χ) (b) = Q_line X (b) + (χ (c b₊) - P X (b₊)) - (χ (c b₋) - P X (b₋))`.

So on a coarse link `b` with `Q_line X (b) = 0`, the gauge transform is in the kernel of `Q_W` at
`b` as soon as `χ` takes the values `P X` at the centres of the two end blocks
(`iterBlockAverage_add_gradient_apply_eq_zero`). At an end block `z` whose sub-blocks all carry
the line constraint of the next finer level, that value need not be prescribed at `z`: it is
the value at the centre of the central sub-block, by the consistency on one block
(`iterContourPotential_succ_apply_eq_of_block`), and the two centres coincide
(`siteCast_iterCentre_succ`) - `apply_iterCentre_succ_eq_of_block`. Together
(`iterBlockAverage_succ_add_gradient_apply_eq_zero`): **on one level, the kernel transfer holds
when every end block is prescribed at its own level or is an entering block, prescribed at the
next finer level, inside which the finer line constraint holds**.

`iterBlockAverage_succ_add_gradient_apply_eq_zero_witness` covers the entering branch (`k = 1`,
`L ≥ 3`, `N ≥ 2`; class (i)+(iii): the root average `-1 ≠ 0` is a conjunct): a pure gauge
`X = ∇ψ` with every line average `0` and root average `-1` on the coarse link, transferred into
the kernel by `χ = -δ` at one iterated centre, prescribed only at the next finer level.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-! ### One level -/

/-- **The root average of a gauge transform**: `Q_W (X + ∇χ) (b) = Q_line X (b) + ψ (b₊) - ψ (b₋)`,
`ψ = χ ∘ c - P X`, `c` the iterated centres and `P` the contour potential of `k` steps. -/
theorem iterBlockAverage_add_gradient_apply (k : ℕ)
    (X : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) (χ : (ι → ZMod (towerSize L N k)) → ℝ)
    (c : LatticeLink (ι → ZMod N) ι) :
    iterBlockAverage L N k (X + gradient (Pi.single · 1) χ) c =
      iterLineAverage L N k X c +
        ((χ (iterCentre L N k (c.target (Pi.single · 1))) -
            iterContourPotential L N k X (c.target (Pi.single · 1))) -
          (χ (iterCentre L N k c.site) - iterContourPotential L N k X c.site)) := by
  rw [map_add, iterBlockAverage_eq_iterLineAverage_sub_gradient, iterBlockAverage_gradient,
    Pi.add_apply, Pi.sub_apply, gradient_apply, gradient_apply, comp_apply, comp_apply]
  ring

/-- info:
'LatticeGauge.Abelian.iterBlockAverage_add_gradient_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterBlockAverage_add_gradient_apply

/-- **The kernel transfer on one coarse link**: if the straight-line average of `X` vanishes at
`b` and `χ` takes the values of the contour potential at the centres of the two end blocks, the
root average of `X + ∇χ` vanishes at `b`. -/
theorem iterBlockAverage_add_gradient_apply_eq_zero (k : ℕ)
    (X : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) (χ : (ι → ZMod (towerSize L N k)) → ℝ)
    (c : LatticeLink (ι → ZMod N) ι) (hline : iterLineAverage L N k X c = 0)
    (hs : χ (iterCentre L N k c.site) = iterContourPotential L N k X c.site)
    (ht : χ (iterCentre L N k (c.target (Pi.single · 1))) =
      iterContourPotential L N k X (c.target (Pi.single · 1))) :
    iterBlockAverage L N k (X + gradient (Pi.single · 1) χ) c = 0 := by
  rw [iterBlockAverage_add_gradient_apply, hline, hs, ht]
  simp

/-- info:
'LatticeGauge.Abelian.iterBlockAverage_add_gradient_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterBlockAverage_add_gradient_apply_eq_zero

/-- **An entering block takes the value prescribed at its central sub-block**: if the `k`
straight-line averages above `(ℤ/LN)^ι` vanish on the links inside the block `z`, and `χ` takes at
the centre of the central sub-block of `z` the value of the contour potential of `k` steps there,
then `χ` takes at the centre of `z` the value of the contour potential of `k + 1` steps at `z` (the
two centres coincide; read through `towerSize_succ'`). -/
theorem apply_iterCentre_succ_eq_of_block (k : ℕ)
    (X : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → ℝ)
    (χ : (ι → ZMod (towerSize L N (k + 1))) → ℝ) (z : ι → ZMod N)
    (hX : ∀ l : LatticeLink (ι → ZMod (L * N)) ι, torusBlockIndex L N l.site = z →
      torusBlockIndex L N (l.site + Pi.single l.dir 1) = z →
        iterLineAverage L (L * N) k (linkTransport (towerSize_succ' k) X) l = 0)
    (hχ : siteTransport (towerSize_succ' k) χ (iterCentre L (L * N) k (torusBlockCenter L N z)) =
      iterContourPotential L (L * N) k (linkTransport (towerSize_succ' k) X)
        (torusBlockCenter L N z)) :
    χ (iterCentre L N (k + 1) z) = iterContourPotential L N (k + 1) X z := by
  rw [iterContourPotential_succ_apply_eq_of_block k X z hX, ← hχ,
    ← siteCast_iterCentre_succ (L := L) (N := N) k z, siteTransport_apply_siteCast]

/-- info:
'LatticeGauge.Abelian.apply_iterCentre_succ_eq_of_block'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms apply_iterCentre_succ_eq_of_block

/-- **The kernel transfer on one level, with entering blocks**: if the straight-line average of
`k + 1` steps of `X` vanishes at the coarse link `b`, and each end block `z` of `b` is either
prescribed (`χ (c z) = P X (z)`) or entering (the `k` straight-line averages above `(ℤ/LN)^ι`
vanish on the links inside `z`, and `χ` takes the value of the contour potential of `k` steps at
the centre of the central sub-block of `z`), then the root average of `X + ∇χ` vanishes at `b`. -/
theorem iterBlockAverage_succ_add_gradient_apply_eq_zero (k : ℕ)
    (X : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → ℝ)
    (χ : (ι → ZMod (towerSize L N (k + 1))) → ℝ) (c : LatticeLink (ι → ZMod N) ι)
    (hline : iterLineAverage L N (k + 1) X c = 0)
    (hend : ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) →
      χ (iterCentre L N (k + 1) z) = iterContourPotential L N (k + 1) X z ∨
        ((∀ l : LatticeLink (ι → ZMod (L * N)) ι, torusBlockIndex L N l.site = z →
            torusBlockIndex L N (l.site + Pi.single l.dir 1) = z →
              iterLineAverage L (L * N) k (linkTransport (towerSize_succ' k) X) l = 0) ∧
          siteTransport (towerSize_succ' k) χ
              (iterCentre L (L * N) k (torusBlockCenter L N z)) =
            iterContourPotential L (L * N) k (linkTransport (towerSize_succ' k) X)
              (torusBlockCenter L N z))) :
    iterBlockAverage L N (k + 1) (X + gradient (Pi.single · 1) χ) c = 0 := by
  have key : ∀ z, (z = c.site ∨ z = c.target (Pi.single · 1)) →
      χ (iterCentre L N (k + 1) z) = iterContourPotential L N (k + 1) X z := fun z hz ↦
    (hend z hz).elim id fun h ↦ apply_iterCentre_succ_eq_of_block k X χ z h.1 h.2
  exact iterBlockAverage_add_gradient_apply_eq_zero (k + 1) X χ c hline (key _ (Or.inl rfl))
    (key _ (Or.inr rfl))

/-- info:
'LatticeGauge.Abelian.iterBlockAverage_succ_add_gradient_apply_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterBlockAverage_succ_add_gradient_apply_eq_zero

/-! ### Witness: an entering block, with a nonzero root average before the transfer -/

section Witness

/-- **The block average of a point mass**: `L^{-d}` on the block of the point, `0` elsewhere. -/
theorem torusSiteAverage_single {M : ℕ} [NeZero M] (x : ι → ZMod (L * M)) (y : ι → ZMod M) :
    torusSiteAverage L M (Pi.single x 1) y =
      if torusBlockIndex L M x = y then ((L : ℝ) ^ Fintype.card ι)⁻¹ else 0 := by
  rw [← LinearMap.toMatrix'_apply, toMatrix'_torusSiteAverage_apply]

/-- info:
'LatticeGauge.Abelian.torusSiteAverage_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms torusSiteAverage_single

/-- **Witness of the kernel transfer on one level through an entering block** (`k = 1`, `L ≥ 3`,
`N ≥ 2`): `a` the iterated centre of the block `z`, `X = ∇ψ`, `ψ = δ_a - δ_{a + e_μ}` (a pure
gauge whose block averages vanish), `χ = -δ_a`. Every straight-line average of `X` vanishes (one
step above `(ℤ/LN)^ι`, two steps above `(ℤ/N)^ι`); the block `z` is entering: `χ` takes at the
centre of its central sub-block the contour potential of one step there; the other end block
`z + e_ν` is prescribed; the root average of `X` at `b = (z, ν)` is `-1` and that of `X + ∇χ` is
`0`.

Exercises: (i)+(iii): the premises hold jointly with the end block `z` entering, and the root
average `-1 ≠ 0` before the transfer is a conjunct of this example. Degenerate aspects: one level
(`k = 1`), and `X` is a pure gauge whose line averages vanish everywhere. -/
theorem iterBlockAverage_succ_add_gradient_apply_eq_zero_witness (hL : 3 ≤ L) (hN : 2 ≤ N)
    (z : ι → ZMod N) (μ ν : ι) (a : ι → ZMod (L * (L * N)))
    (ha : a = torusBlockCenter L (L * N) (torusBlockCenter L N z))
    (X : LatticeLink (ι → ZMod (L * (L * N))) ι → ℝ) (χ : (ι → ZMod (L * (L * N))) → ℝ)
    (hX : X = gradient (Pi.single · 1) (Pi.single a (1 : ℝ) - Pi.single (a + Pi.single μ 1) 1))
    (hχ : χ = -Pi.single a (1 : ℝ)) :
    iterLineAverage L N (1 + 1) X ⟨z, ν⟩ = 0 ∧
      (∀ l : LatticeLink (ι → ZMod (L * N)) ι,
        iterLineAverage L (L * N) 1 (linkTransport (towerSize_succ' (L := L) (N := N) 1) X) l =
          0) ∧
      siteTransport (towerSize_succ' (L := L) (N := N) 1) χ
          (iterCentre L (L * N) 1 (torusBlockCenter L N z)) =
        iterContourPotential L (L * N) 1 (linkTransport (towerSize_succ' (L := L) (N := N) 1) X)
          (torusBlockCenter L N z) ∧
      χ (iterCentre L N (1 + 1) (z + Pi.single ν 1)) =
        iterContourPotential L N (1 + 1) X (z + Pi.single ν 1) ∧
      iterBlockAverage L N (1 + 1) X ⟨z, ν⟩ = -1 ∧
      iterBlockAverage L N (1 + 1) (X + gradient (Pi.single · 1) χ) ⟨z, ν⟩ = 0 := by
  have hoa : torusBlockOffset L (L * N) a = 0 := by
    rw [ha]
    exact torusBlockOffset_torusBlockCenter _
  have hab := torusBlock_add_single_of_lt a μ (by
    rw [hoa, Pi.zero_apply, zero_add]
    omega)
  have hob : torusBlockOffset L (L * N) (a + Pi.single μ 1) = Pi.single μ 1 := by
    rw [hab.2, hoa, zero_add]
  have hne : ∀ w : ι → ZMod (L * N), a + Pi.single μ 1 ≠ torusBlockCenter L (L * N) w :=
    fun w h ↦ by
      have h1 := congrArg (torusBlockOffset L (L * N)) h
      rw [hob, torusBlockOffset_torusBlockCenter] at h1
      have h2 := congrFun h1 μ
      simp at h2
  have hcinj : ∀ w w' : ι → ZMod N, torusBlockCenter L (L * N) (torusBlockCenter L N w) =
      torusBlockCenter L (L * N) (torusBlockCenter L N w') → w = w' := fun w w' h ↦ by
    have h1 := congrArg (torusBlockIndex L N ∘ torusBlockIndex L (L * N)) h
    simpa only [comp_apply, torusBlockIndex_torusBlockCenter] using h1
  have hz : z + Pi.single ν 1 ≠ z := fun h ↦ by
    have h1 : (1 : ZMod N) = 0 := by simpa using congrFun h ν
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at h2
    exact one_ne_zero h2
  have hS : torusSiteAverage L (L * N) (Pi.single a (1 : ℝ) - Pi.single (a + Pi.single μ 1) 1) =
      0 := by
    funext y
    rw [map_sub, Pi.sub_apply, torusSiteAverage_single, torusSiteAverage_single, hab.1, sub_self]
    rfl
  have hline1 : torusLineAverage L (L * N) X = 0 := by
    rw [hX, torusLineAverage_gradient, hS, map_zero]
  have hψa : (Pi.single a (1 : ℝ) - Pi.single (a + Pi.single μ 1) 1 :
      (ι → ZMod (L * (L * N))) → ℝ) a = 1 := by
    have hab' : a ≠ a + Pi.single μ 1 := fun h ↦ hne (torusBlockCenter L N z) (h.symm.trans ha)
    rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hab', sub_zero]
  have hne' : torusBlockCenter L (L * N) (torusBlockCenter L N (z + Pi.single ν 1)) ≠ a :=
    fun h ↦ hz (hcinj _ _ (h.trans ha))
  have hψa' : (Pi.single a (1 : ℝ) - Pi.single (a + Pi.single μ 1) 1 :
      (ι → ZMod (L * (L * N))) → ℝ)
        (torusBlockCenter L (L * N) (torusBlockCenter L N (z + Pi.single ν 1))) = 0 := by
    rw [Pi.sub_apply, Pi.single_eq_of_ne hne', Pi.single_eq_of_ne (hne _).symm, sub_zero]
  have C1 : iterLineAverage L N (1 + 1) X ⟨z, ν⟩ = 0 := by
    change iterLineAverage L N 1 (torusLineAverage L (L * N) X) ⟨z, ν⟩ = 0
    rw [hline1]
    exact congrFun (map_zero (iterLineAverage (ι := ι) L N 1)) _
  have C2 : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      iterLineAverage L (L * N) 1 (linkTransport (towerSize_succ' (L := L) (N := N) 1) X) l =
        0 := fun l ↦ by
    change torusLineAverage L (L * N) X l = 0
    rw [hline1]
    rfl
  have C3 : siteTransport (towerSize_succ' (L := L) (N := N) 1) χ
        (iterCentre L (L * N) 1 (torusBlockCenter L N z)) =
      iterContourPotential L (L * N) 1 (linkTransport (towerSize_succ' (L := L) (N := N) 1) X)
        (torusBlockCenter L N z) := by
    have hl : siteTransport (towerSize_succ' (L := L) (N := N) 1) χ
        (iterCentre L (L * N) 1 (torusBlockCenter L N z)) = -1 := by
      rw [← siteCast_iterCentre_succ (L := L) (N := N) 1 z]
      refine (siteTransport_apply_siteCast (towerSize_succ' (L := L) (N := N) 1) χ _).trans ?_
      change χ (torusBlockCenter L (L * N) (torusBlockCenter L N z)) = -1
      rw [← ha, hχ, Pi.neg_apply, Pi.single_eq_same]
    have hr : iterContourPotential L (L * N) 1
        (linkTransport (towerSize_succ' (L := L) (N := N) 1) X) (torusBlockCenter L N z) = -1 := by
      change (0 : ℝ) + contourPotential L (L * N) X (torusBlockCenter L N z) = -1
      rw [zero_add, hX, contourPotential_gradient, Pi.sub_apply, hS, comp_apply, ← ha, hψa]
      simp
    rw [hl, hr]
  have C4 : χ (iterCentre L N (1 + 1) (z + Pi.single ν 1)) =
      iterContourPotential L N (1 + 1) X (z + Pi.single ν 1) := by
    have hl : χ (iterCentre L N (1 + 1) (z + Pi.single ν 1)) = 0 := by
      change χ (torusBlockCenter L (L * N) (torusBlockCenter L N (z + Pi.single ν 1))) = 0
      rw [hχ, Pi.neg_apply, Pi.single_eq_of_ne hne', neg_zero]
    have h0 : iterContourPotential L N 1 (torusLineAverage L (L * N) X) (z + Pi.single ν 1) =
        0 := by
      change (0 : ℝ) + contourPotential L N (torusLineAverage L (L * N) X) (z + Pi.single ν 1) = 0
      rw [hline1, zero_add]
      exact congrFun (map_zero (contourPotentialₗ (ι := ι) L N)) _
    have hr : iterContourPotential L N (1 + 1) X (z + Pi.single ν 1) = 0 := by
      change iterContourPotential L N 1 (torusLineAverage L (L * N) X) (z + Pi.single ν 1) +
        contourPotential L (L * N) X (torusBlockCenter L N (z + Pi.single ν 1)) = 0
      rw [h0, zero_add, hX, contourPotential_gradient, Pi.sub_apply, hS, comp_apply, hψa']
      simp
    rw [hl, hr]
  have C5 : iterBlockAverage L N (1 + 1) X ⟨z, ν⟩ = -1 := by
    change torusBlockAverage L N (torusBlockAverage L (L * N) X) ⟨z, ν⟩ = -1
    rw [hX, torusBlockAverage_gradient, torusBlockAverage_gradient, gradient_apply]
    change (Pi.single a (1 : ℝ) - Pi.single (a + Pi.single μ 1) 1 :
          (ι → ZMod (L * (L * N))) → ℝ)
        (torusBlockCenter L (L * N) (torusBlockCenter L N (z + Pi.single ν 1))) -
      (Pi.single a (1 : ℝ) - Pi.single (a + Pi.single μ 1) 1 : (ι → ZMod (L * (L * N))) → ℝ)
        (torusBlockCenter L (L * N) (torusBlockCenter L N z)) = -1
    rw [hψa', ← ha, hψa]
    norm_num
  refine ⟨C1, C2, C3, C4, C5, ?_⟩
  refine iterBlockAverage_succ_add_gradient_apply_eq_zero 1 X χ ⟨z, ν⟩ C1 fun w hw ↦ ?_
  rcases hw with rfl | rfl
  · exact Or.inr ⟨fun l _ _ ↦ C2 l, C3⟩
  · exact Or.inl C4

/-- info:
'LatticeGauge.Abelian.iterBlockAverage_succ_add_gradient_apply_eq_zero_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms iterBlockAverage_succ_add_gradient_apply_eq_zero_witness

end Witness

end LatticeGauge.Abelian
