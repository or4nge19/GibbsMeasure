/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.Group.MixedFwdDiff
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Components indexed by sets of variables

For a function on a finite product, its component supported on a finite variable set `S` is the
Boolean-lattice Möbius transform

`f_S(z) = ∑_{T ⊆ S} (-1)^{|S \ T|} f(z|_T)`.

The components sum back to `f`, and `f_S` vanishes when a coordinate in `S` vanishes.  The
implementation is the existing mixed forward difference along the coordinate steps, so the API
also records the elementary `2 ^ (|S| - 2)` estimate obtained after isolating two marked
differences.  These are the generic Möbius steps used in [RR1, Proposition 8.3, lines 3122--3170].
-/

@[expose] public section

open Finset fwdDiff

variable {E ι M : Type*} [DecidableEq ι] [AddCommMonoid M] [NormedAddCommGroup E]

/-- Keep the coordinates in `S` and set every other coordinate to zero. -/
def Function.restrictCoordinates (S : Finset ι) (z : ι → M) : ι → M :=
  fun i ↦ if i ∈ S then z i else 0

namespace Function

@[simp]
theorem restrictCoordinates_apply (S : Finset ι) (z : ι → M) (i : ι) :
    restrictCoordinates S z i = if i ∈ S then z i else 0 :=
  rfl

@[simp]
theorem restrictCoordinates_empty (z : ι → M) : restrictCoordinates ∅ z = 0 := by
  ext i
  simp [restrictCoordinates]

theorem restrictCoordinates_univ [Fintype ι] (z : ι → M) :
    restrictCoordinates univ z = z := by
  ext i
  simp [restrictCoordinates]

theorem restrictCoordinates_inter (S T : Finset ι) (z : ι → M) :
    restrictCoordinates S (restrictCoordinates T z) = restrictCoordinates (S ∩ T) z := by
  ext i
  by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
    simp [restrictCoordinates, hiS, hiT]

/-- The component of `f` which uses exactly the variables in `S`, by Boolean-lattice Möbius
inversion. -/
def variableSetComponent (f : (ι → M) → E) (S : Finset ι) (z : ι → M) : E :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ #(S \ T) • f (restrictCoordinates T z)

theorem zero_add_sum_single_eq_restrictCoordinates (S : Finset ι) (z : ι → M) :
    0 + ∑ i ∈ S, Pi.single i (z i) = restrictCoordinates S z := by
  ext i
  by_cases hi : i ∈ S
  · simp [restrictCoordinates, hi]
  · simp [restrictCoordinates, hi]

/-- A variable-set component is the mixed forward difference along its coordinate steps. -/
theorem variableSetComponent_eq_mixedFwdDiff (f : (ι → M) → E) (S : Finset ι)
    (z : ι → M) :
    variableSetComponent f S z =
      mixedFwdDiff (fun i ↦ Pi.single i (z i)) S f 0 := by
  rw [variableSetComponent, mixedFwdDiff]
  exact sum_congr rfl fun T _ ↦ by rw [zero_add_sum_single_eq_restrictCoordinates]

/-- **Boolean-lattice Möbius inversion:** the variable-set components sum to the original
function. -/
theorem sum_variableSetComponent [Fintype ι] (f : (ι → M) → E) (z : ι → M) :
    ∑ S : Finset ι, variableSetComponent f S z = f z := by
  have hsum : (∑ i, Pi.single i (z i)) = z := by
    simpa only [zero_add, restrictCoordinates_univ] using
      zero_add_sum_single_eq_restrictCoordinates (univ : Finset ι) z
  simp_rw [variableSetComponent_eq_mixedFwdDiff]
  calc
    ∑ S : Finset ι, mixedFwdDiff (fun i ↦ Pi.single i (z i)) S f 0 =
        ∑ S ∈ (univ : Finset ι).powerset,
          mixedFwdDiff (fun i ↦ Pi.single i (z i)) S f 0 := by simp
    _ = f (∑ i, Pi.single i (z i)) := by
      simpa only [zero_add] using
        (sum_powerset_mixedFwdDiff (fun i ↦ Pi.single i (z i)) f univ 0)
    _ = f z := congrArg f hsum

/-- The `S`-component depends only on the coordinates in `S`. -/
theorem variableSetComponent_restrictCoordinates (f : (ι → M) → E) (S : Finset ι)
    (z : ι → M) :
    variableSetComponent f S (restrictCoordinates S z) = variableSetComponent f S z := by
  unfold variableSetComponent
  refine sum_congr rfl fun T hT ↦ ?_
  rw [restrictCoordinates_inter]
  have hTS : T ⊆ S := mem_powerset.1 hT
  rw [inter_eq_left.2 hTS]

/-- The `S`-component vanishes on every coordinate hyperplane belonging to `S`. -/
theorem variableSetComponent_eq_zero_of_apply_eq_zero (f : (ι → M) → E)
    {S : Finset ι} {z : ι → M} {i : ι} (hi : i ∈ S) (hzi : z i = 0) :
    variableSetComponent f S z = 0 := by
  rw [variableSetComponent_eq_mixedFwdDiff]
  refine mixedFwdDiff_eq_zero_of_add_eq (fun j ↦ Pi.single j (z j)) f hi fun T hT ↦ ?_
  rw [hzi]
  simp only [Pi.single_zero, add_zero, zero_add]

/-- A mixed forward difference is bounded by `2 ^ |S|` times a common bound for its vertex
values. -/
theorem norm_mixedFwdDiff_le_pow_card_mul {N : Type*} [AddCommMonoid N] (h : ι → N)
    (f : N → E) (S : Finset ι) (y : N) {B : ℝ}
    (hB : ∀ T ⊆ S, ‖f (y + ∑ i ∈ T, h i)‖ ≤ B) :
    ‖mixedFwdDiff h S f y‖ ≤ 2 ^ S.card * B := by
  rw [mixedFwdDiff]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ T ∈ S.powerset, ‖(-1 : ℤ) ^ #(S \ T) • f (y + ∑ i ∈ T, h i)‖
        ≤ ∑ _T ∈ S.powerset, B := by
          refine sum_le_sum fun T hT ↦ ?_
          have hnorm : ∀ n : ℕ,
              ‖(-1 : ℤ) ^ n • f (y + ∑ i ∈ T, h i)‖ =
                ‖f (y + ∑ i ∈ T, h i)‖ := by
            intro n
            induction n with
            | zero => simp
            | succ n ih => simpa [pow_succ, mul_smul] using ih
          rw [hnorm]
          exact hB T (mem_powerset.1 hT)
    _ = 2 ^ S.card * B := by simp

/-- **Two marked differences control a variable-set component.** After isolating distinct
coordinates `i, j ∈ S`, the other `|S| - 2` differences cost at most a factor `2` each. This is
the Boolean-lattice step in the separated-cell estimate of RR1 Proposition 8.3, lines 3099--3120.
-/
theorem norm_variableSetComponent_le_pow_card_sub_two_mul
    (f : (ι → M) → E) {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (z : ι → M) {B : ℝ}
    (hB : ∀ T ⊆ (S.erase i).erase j,
      ‖Δ_[Pi.single j (z j)] (Δ_[Pi.single i (z i)] f)
        (∑ k ∈ T, Pi.single k (z k))‖ ≤ B) :
    ‖variableSetComponent f S z‖ ≤ 2 ^ (S.card - 2) * B := by
  let R := (S.erase i).erase j
  let h : ι → (ι → M) := fun k ↦ Pi.single k (z k)
  have hj' : j ∈ S.erase i := mem_erase.2 ⟨hij.symm, hj⟩
  have hiR : i ∉ R := by simp [R]
  have hjR : j ∉ R := by simp [R]
  have hS : S = insert i (insert j R) := by
    calc
      S = insert i (S.erase i) := (insert_erase hi).symm
      _ = insert i (insert j R) := congrArg (insert i) (insert_erase hj').symm
  have hcard : R.card = S.card - 2 := by
    dsimp [R]
    rw [card_erase_of_mem hj', card_erase_of_mem hi]
    omega
  rw [variableSetComponent_eq_mixedFwdDiff]
  have hmixed : mixedFwdDiff h S f 0 =
      mixedFwdDiff h R (Δ_[h j] (Δ_[h i] f)) 0 := by
    rw [hS, mixedFwdDiff_insert' h f (by simp [hiR, hij]),
      mixedFwdDiff_insert' h (Δ_[h i] f) hjR]
  rw [hmixed]
  have hbound := norm_mixedFwdDiff_le_pow_card_mul h
    (Δ_[h j] (Δ_[h i] f)) R 0 (B := B) (fun T hT ↦ by
      simpa only [zero_add, h] using hB T hT)
  simpa only [hcard] using hbound

end Function
