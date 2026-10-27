/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Hodge
public import Mathlib.Tactic.LinearCombination

/-!
# Removing a 1-cochain from a plane by a coexact correction

Let a height `H : X →+ G` (`G = ℤ`, or `ZMod N` on a torus) count the steps in a normal direction
`μ₀`: `H (e μ₀) = 1`, `H (e μ) = 0` for `μ ≠ μ₀`. The **plane shift** `planeShift e H μ₀ j δ` of a
1-cochain `δ` moves its spatial part on the plane `H = j` to the plane `H = j + 1`. If `δ` has no
link `x → x + e μ₀` leaving the plane `j - 1` and zero divergence on the plane `j` (a gauge
invariant exponent with no charge on the plane), then `δ + d* d u`, `u` the plane shift, vanishes
on every link based in the plane `j` (`add_codiff_coboundary_planeShift_eq_zero`), and the
correction `d* d u` lives on the planes `j, j + 1, j + 2` only
(`codiff_coboundary_planeShift_eq_zero`). This is the cancellation of the eliminated exponent of
[LP1, eq:diag-lowest-plane-charge, eq:diag-outer-cancellation]: in the components of [LP1],
`(d*du)_j = -v`, `(d*du)^⊥_j = -d_s^* v`, `(d*du)_{j+1} = (2 + d_s^* d_s) v`,
`(d*du)^⊥_{j+1} = d_s^* v`, `(d*du)_{j+2} = -v`.

On a finite lattice `d* ∘ d* = 0` (`codiff_codiff`), so the correction does not change the
divergence, and the planes can be cleared one after another
(`exists_add_codiff_coboundary_eq_zero`): this is the termination of the lowest-plane
eliminations in [LP1, thm:diag-polynomial-reduction] on the photon exponent.

## Main results

* `codiff_zero_apply` (the divergence), `hodgeLaplacian_one_apply`, `codiff_coboundary_one`
  (`d* d = Δ - d d*` on 1-cochains), `codiff_coboundary_one_apply` (componentwise),
  `codiff_codiff`.
* `planeShift`, `planeShift_apply`, `codiff_planeShift_eq_zero`.
* `add_codiff_coboundary_planeShift_eq_zero`, `codiff_coboundary_planeShift_eq_zero`,
  `exists_add_codiff_coboundary_eq_zero`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3.
-/

@[expose] public section

open Finset CubicalCell

namespace CubicalCochain

variable {X ι R : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] [CommRing R] {e : ι → X}
  {k : ℕ}

/-- **The divergence** `d* v (x) = ∑_ν (v(x - e ν, ν) - v(x, ν))` of a 1-cochain. -/
theorem codiff_zero_apply (v : CubicalCell X ι 1 → R) (x : X) :
    codiff e 0 v (vertexEquiv x) =
      ∑ ν, (v (linkEquiv (x - e ν, ν)) - v (linkEquiv (x, ν))) := by
  have h : codiff e 0 v (vertexEquiv x) = totalCodiff e (extend 1 v) x ∅ := rfl
  rw [h, totalCodiff_apply]
  simp only [notMem_empty, not_false_eq_true, filter_empty, card_empty, pow_zero,
    one_mul, insert_empty_eq, filter_true_of_mem fun _ _ ↦ trivial]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [extend_apply_of_card_eq _ _ (card_singleton ν),
    extend_apply_of_card_eq _ _ (card_singleton ν)]
  rfl

/-- **The Laplacian of a 1-cochain on a link**, componentwise. -/
theorem hodgeLaplacian_one_apply (u : CubicalCell X ι 1 → R) (x : X) (μ : ι) :
    hodgeLaplacian e 1 u (linkEquiv (x, μ)) = ∑ ν, (2 * u (linkEquiv (x, μ)) -
      u (linkEquiv (x + e ν, μ)) - u (linkEquiv (x - e ν, μ))) :=
  hodgeLaplacian_apply u _

/-- **`d* ∘ d* = 0`** on a finite lattice, by transposition of `d ∘ d = 0`. -/
theorem codiff_codiff [Fintype X] (w : CubicalCell X ι (k + 2) → R) :
    codiff e k (codiff e (k + 1) w) = 0 := by
  classical
  funext c
  have h1 := sum_codiff_mul (e := e) (codiff e (k + 1) w) (Pi.single c 1)
  have h2 := sum_codiff_mul (e := e) w (coboundary e k (Pi.single c (1 : R)))
  rw [coboundary_coboundary] at h2
  rw [h2] at h1
  simpa [Pi.single_apply] using h1

/-- `d* d = Δ - d d*` on 1-cochains. -/
theorem codiff_coboundary_one (u : CubicalCell X ι 1 → R) :
    codiff e 1 (coboundary e 1 u) = hodgeLaplacian e 1 u - coboundary e 0 (codiff e 0 u) := by
  rw [hodgeLaplacian_succ]
  simp

/-- **`d* d` on a link**, componentwise: `Δ u - d d* u` (`codiff_coboundary_one`) with the
lattice Laplacian and the divergences at the two ends. -/
theorem codiff_coboundary_one_apply (u : CubicalCell X ι 1 → R) (x : X) (μ : ι) :
    codiff e 1 (coboundary e 1 u) (linkEquiv (x, μ)) =
      ∑ ν, (2 * u (linkEquiv (x, μ)) - u (linkEquiv (x + e ν, μ)) - u (linkEquiv (x - e ν, μ))) -
        (∑ ν, (u (linkEquiv (x + e μ - e ν, ν)) - u (linkEquiv (x + e μ, ν))) -
          ∑ ν, (u (linkEquiv (x - e ν, ν)) - u (linkEquiv (x, ν)))) := by
  rw [codiff_coboundary_one, Pi.sub_apply, hodgeLaplacian_one_apply, coboundary_zero_apply,
    codiff_zero_apply, codiff_zero_apply]

/-! ### The plane shift -/

section PlaneShift

variable {G : Type*} [AddCommGroupWithOne G] [DecidableEq G]

variable (e) in
/-- **The plane shift** of a 1-cochain `δ` for a height `H` and a normal direction `μ₀`: the
cochain on the spatial links (directions `≠ μ₀`) of the plane `H = j + 1` whose value over `x`
is the value of `δ` on the spatial link over `x - e μ₀` in the plane `H = j`. -/
noncomputable def planeShift (H : X → G) (μ₀ : ι) (j : G) (δ : CubicalCell X ι 1 → R) :
    CubicalCell X ι 1 → R := fun c ↦
  if H (linkEquiv.symm c).1 = j + 1 ∧ (linkEquiv.symm c).2 ≠ μ₀ then
    δ (linkEquiv ((linkEquiv.symm c).1 - e μ₀, (linkEquiv.symm c).2)) else 0

omit [Fintype ι] in
theorem planeShift_apply (H : X → G) (μ₀ : ι) (j : G) (δ : CubicalCell X ι 1 → R) (x : X)
    (μ : ι) : planeShift e H μ₀ j δ (linkEquiv (x, μ)) =
      if H x = j + 1 ∧ μ ≠ μ₀ then δ (linkEquiv (x - e μ₀, μ)) else 0 := by
  simp only [planeShift, Equiv.symm_apply_apply]

variable {H : X →+ G} {μ₀ : ι} (hH0 : H (e μ₀) = 1) (hHs : ∀ μ, μ ≠ μ₀ → H (e μ) = 0)
  {j : G} {δ : CubicalCell X ι 1 → R}

include hHs in
/-- The divergence of the plane shift vanishes off the plane `H = j + 1`. -/
theorem codiff_planeShift_eq_zero {y : X} (hy : H y ≠ j + 1) :
    codiff e 0 (planeShift e H μ₀ j δ) (vertexEquiv y) = 0 := by
  rw [codiff_zero_apply]
  refine sum_eq_zero fun ν _ ↦ ?_
  rw [planeShift_apply, planeShift_apply]
  by_cases hν : ν = μ₀
  · simp [hν]
  · rw [map_sub, hHs ν hν, sub_zero]
    simp [hy]

include hH0 hHs in
/-- **The plane shift changes `δ + d*d u` only on the planes `j`, `j + 1`, `j + 2`.** -/
theorem codiff_coboundary_planeShift_eq_zero {x : X} (h0 : H x ≠ j) (h1 : H x ≠ j + 1)
    (h2 : H x ≠ j + 2) (μ : ι) :
    codiff e 1 (coboundary e 1 (planeShift e H μ₀ j δ)) (linkEquiv (x, μ)) = 0 := by
  rw [codiff_coboundary_one, Pi.sub_apply, hodgeLaplacian_one_apply, coboundary_zero_apply,
    codiff_planeShift_eq_zero hHs h1, codiff_planeShift_eq_zero hHs ?_, sub_zero, sub_zero]
  · refine sum_eq_zero fun ν _ ↦ ?_
    rw [planeShift_apply, planeShift_apply, planeShift_apply, map_add, map_sub]
    have hp : H x + H (e ν) ≠ j + 1 := by
      by_cases hν : ν = μ₀
      · rw [hν, hH0]
        exact fun h ↦ h0 (add_right_cancel h)
      · rwa [hHs ν hν, add_zero]
    have hm : H x - H (e ν) ≠ j + 1 := by
      by_cases hν : ν = μ₀
      · rw [hν, hH0]
        intro h
        exact h2 (by rw [← sub_add_cancel (H x) 1, h, add_assoc, one_add_one_eq_two])
      · rwa [hHs ν hν, sub_zero]
    simp [h1, hp, hm]
  · rw [map_add]
    by_cases hμ : μ = μ₀
    · rw [hμ, hH0]
      exact fun h ↦ h0 (add_right_cancel h)
    · rwa [hHs μ hμ, add_zero]

include hH0 hHs in
/-- **The plane `j` is removed** ([LP1, eq:diag-lowest-plane-charge,
eq:diag-outer-cancellation]): if `δ` vanishes on the links `x → x + e μ₀` from the plane
`H = j - 1` and has zero divergence on the plane `H = j`, then `δ + d* d u`, `u` the plane shift
of `δ`, vanishes on every link based in the plane `H = j` (the spatial links of the plane and the
links `x → x + e μ₀` leaving it). -/
theorem add_codiff_coboundary_planeShift_eq_zero (h2 : (2 : G) ≠ 0)
    (hδ : ∀ x, H x = j - 1 → δ (linkEquiv (x, μ₀)) = 0)
    (hdiv : ∀ x, H x = j → codiff e 0 δ (vertexEquiv x) = 0) {x : X} (hx : H x = j) (μ : ι) :
    δ (linkEquiv (x, μ)) +
      codiff e 1 (coboundary e 1 (planeShift e H μ₀ j δ)) (linkEquiv (x, μ)) = 0 := by
  have h1' : (1 : G) ≠ 0 := fun h ↦ h2 (by rw [← one_add_one_eq_two, h, add_zero])
  have h1 : H x ≠ j + 1 := by
    rw [hx]
    intro h
    exact h1' (by simpa using h)
  have hm : j - 1 ≠ j + 1 := by
    intro h
    apply h2
    calc (2 : G) = (j + 1) - (j - 1) := by rw [← one_add_one_eq_two]; abel
      _ = 0 := by rw [← h, sub_self]
  have hj : j ≠ j + 1 := hx ▸ h1
  rw [codiff_coboundary_one, Pi.sub_apply, hodgeLaplacian_one_apply, coboundary_zero_apply,
    codiff_planeShift_eq_zero hHs h1, sub_zero]
  by_cases hμ : μ = μ₀
  · subst hμ
    have hΔ : ∑ ν, (2 * planeShift e H μ j δ (linkEquiv (x, μ)) -
        planeShift e H μ j δ (linkEquiv (x + e ν, μ)) -
          planeShift e H μ j δ (linkEquiv (x - e ν, μ))) = 0 :=
      sum_eq_zero fun ν _ ↦ by
        simp only [planeShift_apply, ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_zero,
          sub_zero]
    have hdu : codiff e 0 (planeShift e H μ j δ) (vertexEquiv (x + e μ)) =
        δ (linkEquiv (x, μ)) := by
      have hc := hdiv x hx
      rw [codiff_zero_apply] at hc ⊢
      rw [← Finset.add_sum_erase _ _ (mem_univ μ)] at hc ⊢
      rw [hδ (x - e μ) (by rw [map_sub, hx, hH0]), zero_sub] at hc
      have hrest : ∑ ν ∈ univ.erase μ, (planeShift e H μ j δ (linkEquiv (x + e μ - e ν, ν)) -
          planeShift e H μ j δ (linkEquiv (x + e μ, ν))) =
          ∑ ν ∈ univ.erase μ, (δ (linkEquiv (x - e ν, ν)) - δ (linkEquiv (x, ν))) := by
        refine sum_congr rfl fun ν hν ↦ ?_
        have hνμ : ν ≠ μ := ne_of_mem_erase hν
        rw [planeShift_apply, planeShift_apply, map_sub, map_add, hx, hH0, hHs ν hνμ, sub_zero]
        simp only [hνμ, ne_eq, not_false_eq_true, and_true, ↓reduceIte]
        congr 3 <;> abel_nf
      rw [hrest]
      simp only [planeShift_apply, ne_eq, not_true_eq_false, and_false, ↓reduceIte, sub_self,
        zero_add]
      linear_combination hc
    rw [hΔ, hdu]
    ring
  · have hΔ : ∑ ν, (2 * planeShift e H μ₀ j δ (linkEquiv (x, μ)) -
        planeShift e H μ₀ j δ (linkEquiv (x + e ν, μ)) -
          planeShift e H μ₀ j δ (linkEquiv (x - e ν, μ))) = -δ (linkEquiv (x, μ)) := by
      rw [Finset.sum_eq_single μ₀]
      · rw [planeShift_apply, planeShift_apply, planeShift_apply, map_add, map_sub, hx, hH0]
        simp only [hj, hμ, ne_eq, not_false_eq_true, and_true, ↓reduceIte, mul_zero,
          zero_sub, hm, sub_zero, add_sub_cancel_right, and_self]
      · intro ν _ hν
        rw [planeShift_apply, planeShift_apply, planeShift_apply, map_add, map_sub, hx,
          hHs ν hν, add_zero, sub_zero]
        simp only [hj, false_and, ↓reduceIte, mul_zero, sub_zero]
      · simp
    have hx' : H (x + e μ) ≠ j + 1 := by rw [map_add, hHs μ hμ, add_zero, hx]; exact hj
    rw [hΔ, codiff_planeShift_eq_zero hHs hx']
    ring

include hH0 hHs in
/-- **Clearing consecutive planes** (the lowest-plane eliminations in the proof of
[LP1, thm:diag-polynomial-reduction], on the exponent): on a finite lattice, if `δ` vanishes on
the links `x → x + e μ₀` from the plane `a - 1` and has zero divergence on the planes
`a, …, a + n - 1`, whose heights up to `a + n + 1` are distinct, then a coexact correction
`d* d κ` (a sum of plane shifts) makes `δ + d* d κ` vanish on every link based in these planes,
and changes nothing outside the planes `a, …, a + n + 1`. The divergence is unchanged
(`codiff_codiff`), and `κ` is integral when `δ` is. -/
theorem exists_add_codiff_coboundary_eq_zero [Fintype X] (h2 : (2 : G) ≠ 0) (a : G) (n : ℕ)
    (hdist : ∀ i i' : ℕ, i ≤ n + 1 → i' ≤ n + 1 → (i : G) = i' → i = i')
    (hδ : ∀ x, H x = a - 1 → δ (linkEquiv (x, μ₀)) = 0)
    (hdiv : ∀ x, ∀ i < n, H x = a + i → codiff e 0 δ (vertexEquiv x) = 0) :
    ∃ κ : CubicalCell X ι 1 → R,
      (∀ x μ, ∀ i < n, H x = a + i →
        δ (linkEquiv (x, μ)) + codiff e 1 (coboundary e 1 κ) (linkEquiv (x, μ)) = 0) ∧
      (∀ x μ, (∀ i : ℕ, i ≤ n + 1 → H x ≠ a + i) →
        codiff e 1 (coboundary e 1 κ) (linkEquiv (x, μ)) = 0) := by
  have h1' : (1 : G) ≠ 0 := fun h ↦ h2 (by rw [← one_add_one_eq_two, h, add_zero])
  induction n with
  | zero =>
    exact ⟨0, fun x μ i hi ↦ absurd hi (Nat.not_lt_zero i), fun x μ _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨κ, hκ1, hκ2⟩ := ih (fun i i' hi hi' ↦ hdist i i' (by omega) (by omega))
      fun x i hi ↦ hdiv x i (by omega)
    set δn : CubicalCell X ι 1 → R := δ + codiff e 1 (coboundary e 1 κ) with hδn
    have hcast (i m : ℕ) (hi : i ≤ n + 2) (hm : m ≤ n + 2) (hne : i ≠ m) :
        a + (i : G) ≠ a + m := fun h ↦ hne (hdist i m hi hm (add_left_cancel h))
    -- the hypotheses of the plane cancellation at `a + n`
    have hδ' : ∀ x, H x = a + n - 1 → δn (linkEquiv (x, μ₀)) = 0 := by
      intro x hx
      rcases n with _ | m
      · rw [Nat.cast_zero, add_zero] at hx
        simp only [δn, Pi.add_apply]
        rw [hδ x hx, zero_add]
        refine hκ2 x μ₀ fun i hi h ↦ ?_
        rw [hx] at h
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
        · exact h1' (by simpa using h)
        · apply h2
          push_cast at h
          calc (2 : G) = (a + 1) - (a - 1) := by rw [← one_add_one_eq_two]; abel
            _ = 0 := by rw [← h, sub_self]
      · refine hκ1 x μ₀ m (by omega) ?_
        rw [hx]
        push_cast
        abel
    have hdiv' : ∀ x, H x = a + n → codiff e 0 δn (vertexEquiv x) = 0 := by
      intro x hx
      rw [hδn, map_add, Pi.add_apply, codiff_codiff, Pi.zero_apply, add_zero]
      exact hdiv x n (by omega) hx
    refine ⟨κ + planeShift e H μ₀ (a + n) δn, fun x μ i hi hx ↦ ?_, fun x μ hx ↦ ?_⟩
    · rw [map_add, map_add, Pi.add_apply, ← add_assoc]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hκ1 x μ i hi hx, zero_add]
        refine codiff_coboundary_planeShift_eq_zero hH0 hHs ?_ ?_ ?_ μ <;> rw [hx]
        · exact hcast i n (by omega) (by omega) (by omega)
        · rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add]
          exact hcast i (n + 1) (by omega) (by omega) (by omega)
        · rw [add_assoc, ← Nat.cast_two, ← Nat.cast_add]
          exact hcast i (n + 2) (by omega) (by omega) (by omega)
      · exact add_codiff_coboundary_planeShift_eq_zero hH0 hHs h2 hδ' hdiv' hx μ
    · rw [map_add, map_add, Pi.add_apply, hκ2 x μ fun i hi ↦ hx i (by omega), zero_add]
      refine codiff_coboundary_planeShift_eq_zero hH0 hHs ?_ ?_ ?_ μ
      · exact hx n (by omega)
      · rw [add_assoc, ← Nat.cast_one, ← Nat.cast_add]
        exact hx (n + 1) (by omega)
      · rw [add_assoc, ← Nat.cast_two, ← Nat.cast_add]
        exact hx (n + 2) (by omega)

end PlaneShift

end CubicalCochain
