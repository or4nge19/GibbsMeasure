/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMirror

/-!
# The boundary characters of the diagonal torus `D(a, b, c)`

The seam background `diagTorusBackground a b c ea eb ec` of `D(a, b, c)` (periods `a e₋`, `b e₊`,
`c e₃`, `e₋ = e₀ - e₁`, `e₊ = e₀ + e₁`) **realizes the boundary character**
`χ(a e₋) = (-1)^{ea}`, `χ(b e₊) = (-1)^{eb}`, `χ(c e₃) = (-1)^{ec}`: for nonzero periods, its
holonomies around the three period loops through any point are these signs
(`holonomy_diagonal_diagTorusBackground`, `holonomy_antidiagonal_diagTorusBackground`,
`holonomy_axis_diagTorusBackground`). The loops are
the lattice paths `x → x + e₀ → x + e₀ - e₁ → ⋯` (`a` steps of `e₋`), `x → x + e₀ → x + e₀ + e₁ → ⋯`
(`b` steps of `e₊`) and `x → x + e₂ → ⋯` (`c` steps), each closing on the torus.

At the `ℓ₋` mirrors `x₀ - x₁ = k` a character with `ea` even is not admissible: the background is
not a reflection-invariant background times the seam of the mirror, up to a gauge transformation
(`not_exists_admissible_diagonal`). The holonomy around the `e₋` loop is `1` for the background,
`1` for every reflection-invariant link field (the reflection reverses the loop), `1` for every
gauge link field and `-1` for the seam.

## References

* LPM1 (QED₃ infinite-lattice reflection positivity), §§3.3, 6.
-/

@[expose] public section

open CubicalCochain CubicalCell LatticeGauge AffineSignedPerm AffineSignedPerm.MirrorHeight

/-! ### Signs of floors and periodic products -/

section Sign

variable {G : Type*} [Group G] [HasDistribNeg G]

/-- The sign `(-1)^{⌊n/m⌋}` flips exactly on the steps `n → n + 1` with `n ≡ -1 mod m`. -/
theorem neg_one_zpow_add_one_ediv (m : ℕ) [NeZero m] (n : ℤ) :
    (-1 : G) ^ ((n + 1) / (m : ℤ)) =
      (-1 : G) ^ (n / (m : ℤ)) * if (n : ZMod m) = -1 then -1 else 1 := by
  have hm : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
  have hr := Int.emod_nonneg n hm.ne'
  have hr' := Int.emod_lt_of_pos n hm
  have hn := Int.emod_add_mul_ediv n m
  have hv : (((n : ZMod m).val : ℕ) : ℤ) = n % m := ZMod.val_intCast n
  have h1 : (n : ZMod m) = -1 ↔ (n : ZMod m).val + 1 = m := by
    rw [eq_neg_iff_add_eq_zero, ← ZMod.val_eq_zero, ZMod.val_add_one_eq_ite]
    split_ifs with h <;> simp [h]
  split_ifs with h <;> rw [h1] at h
  · have hq : (n + 1) / m = n / m + 1 :=
      ((Int.ediv_emod_unique (r := 0) hm).2
        ⟨by linear_combination hn - (by omega : n % m + 1 = m), le_refl 0, hm⟩).1
    rw [hq, zpow_add_one]
  · have hq : (n + 1) / m = n / m :=
      ((Int.ediv_emod_unique (r := n % m + 1) hm).2
        ⟨by linear_combination hn, by omega, by omega⟩).1
    rw [hq, mul_one]

/-- The sign `(-1)^{⌊n/m⌋}` flips exactly on the steps `n → n - 1` with `n ≡ 0 mod m`. -/
theorem neg_one_zpow_sub_one_ediv (m : ℕ) [NeZero m] (n : ℤ) :
    (-1 : G) ^ ((n - 1) / (m : ℤ)) =
      (-1 : G) ^ (n / (m : ℤ)) * if (n : ZMod m) = 0 then -1 else 1 := by
  have h := neg_one_zpow_add_one_ediv (G := G) m (n - 1)
  simp only [sub_add_cancel, Int.cast_sub, Int.cast_one, sub_eq_neg_self] at h
  rw [h, mul_assoc]
  split_ifs <;> simp

end Sign

namespace Function.Periodic

variable {M : Type*} [CommGroup M] {F : ℤ → M} {n : ℕ}

/-- A product over `range n` of a function of period `n` on `ℤ` is invariant under shifts. -/
theorem prod_range_add (hF : Periodic F n) (j : ℤ) :
    ∏ t ∈ Finset.range n, F (t + j) = ∏ t ∈ Finset.range n, F t := by
  have hstep : ∀ j : ℤ,
      ∏ t ∈ Finset.range n, F (t + (j + 1)) = ∏ t ∈ Finset.range n, F (t + j) := by
    intro j
    have h := (Finset.prod_range_succ' (fun t : ℕ ↦ F (t + j)) n).symm.trans
      (Finset.prod_range_succ (fun t : ℕ ↦ F (t + j)) n)
    rw [Nat.cast_zero, zero_add, add_comm (n : ℤ), hF] at h
    rw [← mul_right_cancel h]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    push_cast
    ring_nf
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih => rw [hstep, ih]
  | pred i ih =>
    have h := hstep (-i - 1)
    rw [sub_add_cancel] at h
    rw [← h, ih]

/-- A product over `range n` of a function of period `n` on `ℤ` is invariant under the
reflections `t ↦ j - t`. -/
theorem prod_range_sub (hF : Periodic F n) (j : ℤ) :
    ∏ t ∈ Finset.range n, F (j - t) = ∏ t ∈ Finset.range n, F t := by
  rw [← Finset.prod_range_reflect (fun t : ℕ ↦ F (j - t)) n, ← hF.prod_range_add (j - n + 1)]
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  have := Finset.mem_range.1 ht
  congr 1
  omega

end Function.Periodic

namespace AbelianGauge

variable (a b c : ℕ)

/-- **The holonomy of a link field around the `e₋` loop** through `x` of `D(a, b, c)`: the product
over `a` steps `y → y + e₀ → y + e₀ - e₁` of the link values, the second link traversed
backwards. -/
noncomputable def holonomyDiagonal
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle) (x : Fin 3 → ℤ) :
    Circle :=
  ∏ t ∈ Finset.range a,
    u (linkEquiv (((x + (t : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) :
        (Fin 3 → ℤ) ⧸ diagTorus a b c), 0)) *
      (u (linkEquiv (((x + (t : ℤ) • (Pi.single 0 1 - Pi.single 1 1) + Pi.single 0 1 -
        Pi.single 1 1 : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus a b c), 1)))⁻¹

/-- **The holonomy of a link field around the `e₊` loop** through `x`: the product over `b` steps
`y → y + e₀ → y + e₀ + e₁` of the link values. -/
noncomputable def holonomyAntidiagonal
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle) (x : Fin 3 → ℤ) :
    Circle :=
  ∏ t ∈ Finset.range b,
    u (linkEquiv (((x + (t : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) :
        (Fin 3 → ℤ) ⧸ diagTorus a b c), 0)) *
      u (linkEquiv (((x + (t : ℤ) • (Pi.single 0 1 + Pi.single 1 1) + Pi.single 0 1 :
        Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus a b c), 1))

/-- **The holonomy of a link field around the `e₃` loop** through `x`: the product over `c` steps
`y → y + e₂` of the link values. -/
noncomputable def holonomyAxis
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle) (x : Fin 3 → ℤ) :
    Circle :=
  ∏ t ∈ Finset.range c,
    u (linkEquiv (((x + (t : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) :
      (Fin 3 → ℤ) ⧸ diagTorus a b c), 2))

/-- The `e₋` loop closes on the torus. -/
theorem mk_add_smul_diagonal (x : Fin 3 → ℤ) :
    (((x + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ)) :
      (Fin 3 → ℤ) ⧸ diagTorus a b c) = (x : (Fin 3 → ℤ) ⧸ diagTorus a b c) := by
  rw [QuotientAddGroup.mk_add,
    (QuotientAddGroup.eq_zero_iff _).2 (smul_diagonal_mem_diagTorus a b c), add_zero]

/-- The `e₊` loop closes on the torus. -/
theorem mk_add_smul_antidiagonal (x : Fin 3 → ℤ) :
    (((x + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ)) :
      (Fin 3 → ℤ) ⧸ diagTorus a b c) = (x : (Fin 3 → ℤ) ⧸ diagTorus a b c) := by
  rw [QuotientAddGroup.mk_add,
    (QuotientAddGroup.eq_zero_iff _).2 (smul_antidiagonalNormal_mem_diagTorus a b c), add_zero]

/-- The `e₃` loop closes on the torus. -/
theorem mk_add_smul_axis (x : Fin 3 → ℤ) :
    (((x + (c : ℤ) • Pi.single 2 1 : Fin 3 → ℤ)) : (Fin 3 → ℤ) ⧸ diagTorus a b c) =
      (x : (Fin 3 → ℤ) ⧸ diagTorus a b c) := by
  rw [QuotientAddGroup.mk_add,
    (QuotientAddGroup.eq_zero_iff _).2 (smul_single_two_mem_diagTorus a b c), add_zero]

/-! ### Multiplicativity -/

/-- Holonomies are multiplicative in the link field. -/
theorem holonomyDiagonal_mul
    (u v : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle) (x : Fin 3 → ℤ) :
    holonomyDiagonal a b c (u * v) x =
      holonomyDiagonal a b c u x * holonomyDiagonal a b c v x := by
  rw [holonomyDiagonal, holonomyDiagonal, holonomyDiagonal, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Pi.mul_apply, Pi.mul_apply, mul_inv, mul_mul_mul_comm]

/-- The holonomy around the `e₊` loop is multiplicative in the link field. -/
theorem holonomyAntidiagonal_mul
    (u v : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle) (x : Fin 3 → ℤ) :
    holonomyAntidiagonal a b c (u * v) x =
      holonomyAntidiagonal a b c u x * holonomyAntidiagonal a b c v x := by
  rw [holonomyAntidiagonal, holonomyAntidiagonal, holonomyAntidiagonal,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm]

/-- The holonomy around the `e₃` loop is multiplicative in the link field. -/
theorem holonomyAxis_mul
    (u v : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle) (x : Fin 3 → ℤ) :
    holonomyAxis a b c (u * v) x = holonomyAxis a b c u x * holonomyAxis a b c v x := by
  rw [holonomyAxis, holonomyAxis, holonomyAxis, ← Finset.prod_mul_distrib]
  rfl

/-- The holonomy around the `e₋` loop of a power is the power of the holonomy. -/
theorem holonomyDiagonal_zpow
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle) (j : ℤ)
    (x : Fin 3 → ℤ) :
    holonomyDiagonal a b c (u ^ j) x = holonomyDiagonal a b c u x ^ j := by
  rw [holonomyDiagonal, holonomyDiagonal, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Pi.pow_apply, Pi.pow_apply, mul_zpow, inv_zpow]

/-- The holonomy around the `e₊` loop of a power is the power of the holonomy. -/
theorem holonomyAntidiagonal_zpow
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle) (j : ℤ)
    (x : Fin 3 → ℤ) :
    holonomyAntidiagonal a b c (u ^ j) x = holonomyAntidiagonal a b c u x ^ j := by
  rw [holonomyAntidiagonal, holonomyAntidiagonal, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [Pi.pow_apply, Pi.pow_apply, mul_zpow]

/-- The holonomy around the `e₃` loop of a power is the power of the holonomy. -/
theorem holonomyAxis_zpow
    (u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle) (j : ℤ)
    (x : Fin 3 → ℤ) :
    holonomyAxis a b c (u ^ j) x = holonomyAxis a b c u x ^ j := by
  rw [holonomyAxis, holonomyAxis, ← Finset.prod_zpow]
  rfl

/-! ### Coboundaries on the universal cover -/

/-- **The holonomy of a coboundary on `ℤ³`** around the `e₋` loop: if on the `0`- and `1`-links
`u` is the coboundary `φ(y)⁻¹ φ(y + e_ν)` of a function `φ` on `ℤ³`, its holonomy through `x` is
`φ(x)⁻¹ φ(x + a e₋)`. -/
theorem holonomyDiagonal_eq_of_lift
    {u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle}
    (φ : (Fin 3 → ℤ) → Circle)
    (h₀ : ∀ y : Fin 3 → ℤ, u (linkEquiv ((y : (Fin 3 → ℤ) ⧸ diagTorus a b c), 0)) =
      (φ y)⁻¹ * φ (y + Pi.single 0 1))
    (h₁ : ∀ y : Fin 3 → ℤ, u (linkEquiv ((y : (Fin 3 → ℤ) ⧸ diagTorus a b c), 1)) =
      (φ y)⁻¹ * φ (y + Pi.single 1 1)) (x : Fin 3 → ℤ) :
    holonomyDiagonal a b c u x =
      (φ x)⁻¹ * φ (x + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) := by
  have h := Finset.prod_range_div
    (fun t : ℕ ↦ φ (x + (t : ℤ) • (Pi.single 0 1 - Pi.single 1 1))) a
  rw [Nat.cast_zero, zero_smul, add_zero, div_eq_inv_mul] at h
  rw [holonomyDiagonal, ← h]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hstep : (x + ((t + 1 : ℕ) : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) =
      x + (t : ℤ) • (Pi.single 0 1 - Pi.single 1 1) + Pi.single 0 1 - Pi.single 1 1 := by
    push_cast
    rw [add_smul, one_smul]
    abel
  rw [h₀, h₁, sub_add_cancel, hstep, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left,
    div_eq_mul_inv, mul_comm]

/-- **The holonomy of a coboundary on `ℤ³`** around the `e₊` loop. -/
theorem holonomyAntidiagonal_eq_of_lift
    {u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle}
    (φ : (Fin 3 → ℤ) → Circle)
    (h₀ : ∀ y : Fin 3 → ℤ, u (linkEquiv ((y : (Fin 3 → ℤ) ⧸ diagTorus a b c), 0)) =
      (φ y)⁻¹ * φ (y + Pi.single 0 1))
    (h₁ : ∀ y : Fin 3 → ℤ, u (linkEquiv ((y : (Fin 3 → ℤ) ⧸ diagTorus a b c), 1)) =
      (φ y)⁻¹ * φ (y + Pi.single 1 1)) (x : Fin 3 → ℤ) :
    holonomyAntidiagonal a b c u x =
      (φ x)⁻¹ * φ (x + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) := by
  have h := Finset.prod_range_div
    (fun t : ℕ ↦ φ (x + (t : ℤ) • (Pi.single 0 1 + Pi.single 1 1))) b
  rw [Nat.cast_zero, zero_smul, add_zero, div_eq_inv_mul] at h
  rw [holonomyAntidiagonal, ← h]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hstep : (x + ((t + 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) =
      x + (t : ℤ) • (Pi.single 0 1 + Pi.single 1 1) + Pi.single 0 1 + Pi.single 1 1 := by
    push_cast
    rw [add_smul, one_smul]
    abel
  rw [h₀, h₁, hstep, mul_assoc, mul_inv_cancel_left, div_eq_mul_inv, mul_comm]

/-- **The holonomy of a coboundary on `ℤ³`** around the `e₃` loop. -/
theorem holonomyAxis_eq_of_lift
    {u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle}
    (φ : (Fin 3 → ℤ) → Circle)
    (h₂ : ∀ y : Fin 3 → ℤ, u (linkEquiv ((y : (Fin 3 → ℤ) ⧸ diagTorus a b c), 2)) =
      (φ y)⁻¹ * φ (y + Pi.single 2 1)) (x : Fin 3 → ℤ) :
    holonomyAxis a b c u x = (φ x)⁻¹ * φ (x + (c : ℤ) • Pi.single 2 1) := by
  have h := Finset.prod_range_div (fun t : ℕ ↦ φ (x + (t : ℤ) • Pi.single 2 1)) c
  rw [Nat.cast_zero, zero_smul, add_zero, div_eq_inv_mul] at h
  rw [holonomyAxis, ← h]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hstep : (x + ((t + 1 : ℕ) : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) =
      x + (t : ℤ) • Pi.single 2 1 + Pi.single 2 1 := by
    push_cast
    rw [add_smul, one_smul, add_assoc]
  rw [h₂, hstep, div_eq_mul_inv, mul_comm]

/-- **Gauge link fields have trivial holonomy** around the `e₋` loop. -/
theorem holonomyDiagonal_gaugeLinkField (g : (Fin 3 → ℤ) ⧸ diagTorus a b c → Circle)
    (x : Fin 3 → ℤ) :
    holonomyDiagonal a b c (gaugeLinkField (QuotientAddGroup.mk' (diagTorus a b c)) g) x = 1 := by
  rw [holonomyDiagonal_eq_of_lift a b c (fun y ↦ g y), mk_add_smul_diagonal, inv_mul_cancel]
  all_goals
    intro y
    rw [gaugeLinkField_linkEquiv, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk_add]

/-! ### The holonomies of the three seams -/

/-- The diagonal seam has holonomy `-1` around the `e₋` loop. (The proof writes it, on the `0`-
and `1`-links, as the coboundary of `(-1)^{⌊(y₀ - y₁)/2a⌋}` on `ℤ³`.) -/
theorem holonomyDiagonal_diagCoordSeam [NeZero a] (x : Fin 3 → ℤ) :
    holonomyDiagonal a b c (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b c)) x = -1 := by
  have hd : ∀ y : Fin 3 → ℤ, diagCoord 0 1 0 (dvd_sub_of_mem_diagTorus a b c)
      (y : (Fin 3 → ℤ) ⧸ diagTorus a b c) = ((y 0 - y 1 : ℤ) : ZMod (2 * a)) := fun y ↦ by
    rw [diagCoord_mk, sub_zero]
  rw [holonomyDiagonal_eq_of_lift a b c
    (fun y ↦ (-1 : Circle) ^ ((y 0 - y 1) / ((2 * a : ℕ) : ℤ)))]
  · have h : (x + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) 0 -
        (x + (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) 1 =
          x 0 - x 1 + 1 * ((2 * a : ℕ) : ℤ) := by
      simp
      ring
    have ha : ((2 * a : ℕ) : ℤ) ≠ 0 := by have := NeZero.pos a; omega
    simp only [h, Int.add_mul_ediv_right _ _ ha, zpow_add_one, inv_mul_cancel_left]
  · intro y
    have h : (y + Pi.single 0 1 : Fin 3 → ℤ) 0 - (y + Pi.single 0 1 : Fin 3 → ℤ) 1 =
        y 0 - y 1 + 1 := by
      simp
      ring
    simp only [diagCoordSeam_linkEquiv, hd, h, neg_one_zpow_add_one_ediv, inv_mul_cancel_left]
    simp
  · intro y
    have h : (y + Pi.single 1 1 : Fin 3 → ℤ) 0 - (y + Pi.single 1 1 : Fin 3 → ℤ) 1 =
        y 0 - y 1 - 1 := by
      simp
      ring
    simp only [diagCoordSeam_linkEquiv, hd, h, neg_one_zpow_sub_one_ediv, inv_mul_cancel_left]
    simp

/-- The antidiagonal seam has trivial holonomy around the `e₋` loop: both links of a step start
at the same antidiagonal coordinate. -/
theorem holonomyDiagonal_antidiagCoordSeam (x : Fin 3 → ℤ) :
    holonomyDiagonal a b c (antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b c)) x = 1 := by
  refine Finset.prod_eq_one fun t _ ↦ ?_
  have h : antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b c)
      (((x + (t : ℤ) • (Pi.single 0 1 - Pi.single 1 1) + Pi.single 0 1 - Pi.single 1 1 :
        Fin 3 → ℤ)) : (Fin 3 → ℤ) ⧸ diagTorus a b c) =
      antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b c)
        (((x + (t : ℤ) • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ)) :
          (Fin 3 → ℤ) ⧸ diagTorus a b c) := by
    rw [antidiagCoord_mk, antidiagCoord_mk]
    congr 1
    simp
  rw [antidiagCoordSeam_linkEquiv, antidiagCoordSeam_linkEquiv]
  simp only [h]
  simp

/-- The coordinate seam of `x₂` has trivial holonomy around the `e₋` loop. -/
theorem holonomyDiagonal_axisCoordSeam (x : Fin 3 → ℤ) :
    holonomyDiagonal a b c (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b c)) x = 1 := by
  refine Finset.prod_eq_one fun t _ ↦ ?_
  rw [axisCoordSeam_linkEquiv, axisCoordSeam_linkEquiv]
  simp

/-- The antidiagonal seam has holonomy `-1` around the `e₊` loop. (The proof writes it, on the
`0`- and `1`-links, as the coboundary of `(-1)^{⌊(y₀ + y₁)/2b⌋}` on `ℤ³`.) -/
theorem holonomyAntidiagonal_antidiagCoordSeam [NeZero b] (x : Fin 3 → ℤ) :
    holonomyAntidiagonal a b c (antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b c)) x =
      -1 := by
  have hd : ∀ y : Fin 3 → ℤ, antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b c)
      (y : (Fin 3 → ℤ) ⧸ diagTorus a b c) = ((y 0 + y 1 : ℤ) : ZMod (2 * b)) := fun y ↦ by
    rw [antidiagCoord_mk, sub_zero]
  rw [holonomyAntidiagonal_eq_of_lift a b c
    (fun y ↦ (-1 : Circle) ^ ((y 0 + y 1) / ((2 * b : ℕ) : ℤ)))]
  · have h : (x + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 0 +
        (x + (b : ℤ) • (Pi.single 0 1 + Pi.single 1 1) : Fin 3 → ℤ) 1 =
          x 0 + x 1 + 1 * ((2 * b : ℕ) : ℤ) := by
      simp
      ring
    have hb : ((2 * b : ℕ) : ℤ) ≠ 0 := by have := NeZero.pos b; omega
    simp only [h, Int.add_mul_ediv_right _ _ hb, zpow_add_one, inv_mul_cancel_left]
  · intro y
    have h : (y + Pi.single 0 1 : Fin 3 → ℤ) 0 + (y + Pi.single 0 1 : Fin 3 → ℤ) 1 =
        y 0 + y 1 + 1 := by
      simp
      ring
    simp only [antidiagCoordSeam_linkEquiv, hd, h, neg_one_zpow_add_one_ediv,
      inv_mul_cancel_left]
    simp
  · intro y
    have h : (y + Pi.single 1 1 : Fin 3 → ℤ) 0 + (y + Pi.single 1 1 : Fin 3 → ℤ) 1 =
        y 0 + y 1 + 1 := by
      simp
      ring
    simp only [antidiagCoordSeam_linkEquiv, hd, h, neg_one_zpow_add_one_ediv,
      inv_mul_cancel_left]
    simp

/-- The diagonal seam has trivial holonomy around the `e₊` loop: on each step the `0`-link from
`x₀ - x₁ ≡ -1` and the `1`-link from `x₀ - x₁ ≡ 0` are crossed together or not at all. -/
theorem holonomyAntidiagonal_diagCoordSeam (x : Fin 3 → ℤ) :
    holonomyAntidiagonal a b c (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b c)) x = 1 := by
  refine Finset.prod_eq_one fun t _ ↦ ?_
  rw [diagCoordSeam_linkEquiv, diagCoordSeam_linkEquiv,
    QuotientAddGroup.mk_add _ _ (Pi.single 0 1 : Fin 3 → ℤ), diagCoord_add_single_left (by decide)]
  simp only [← eq_neg_iff_add_eq_zero]
  split_ifs <;> simp_all

/-- The coordinate seam of `x₂` has trivial holonomy around the `e₊` loop. -/
theorem holonomyAntidiagonal_axisCoordSeam (x : Fin 3 → ℤ) :
    holonomyAntidiagonal a b c (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b c)) x = 1 := by
  refine Finset.prod_eq_one fun t _ ↦ ?_
  rw [axisCoordSeam_linkEquiv, axisCoordSeam_linkEquiv]
  simp

/-- The coordinate seam of `x₂` has holonomy `-1` around the `e₃` loop. (The proof writes it, on
the `2`-links, as the coboundary of `(-1)^{⌊y₂/c⌋}` on `ℤ³`.) -/
theorem holonomyAxis_axisCoordSeam [NeZero c] (x : Fin 3 → ℤ) :
    holonomyAxis a b c (axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b c)) x = -1 := by
  rw [holonomyAxis_eq_of_lift a b c (fun y ↦ (-1 : Circle) ^ (y 2 / (c : ℤ)))]
  · have h : (x + (c : ℤ) • Pi.single 2 1 : Fin 3 → ℤ) 2 = x 2 + 1 * (c : ℤ) := by simp
    have hc : (c : ℤ) ≠ 0 := by have := NeZero.pos c; omega
    simp only [h, Int.add_mul_ediv_right _ _ hc, zpow_add_one, inv_mul_cancel_left]
  · intro y
    have h : (y + Pi.single 2 1 : Fin 3 → ℤ) 2 = y 2 + 1 := by simp
    simp only [axisCoordSeam_linkEquiv, axisCoord_mk, h, neg_one_zpow_add_one_ediv,
      inv_mul_cancel_left]
    simp

/-- The diagonal seam has trivial holonomy around the `e₃` loop. -/
theorem holonomyAxis_diagCoordSeam (x : Fin 3 → ℤ) :
    holonomyAxis a b c (diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b c)) x = 1 := by
  refine Finset.prod_eq_one fun t _ ↦ ?_
  rw [diagCoordSeam_linkEquiv]
  simp

/-- The antidiagonal seam has trivial holonomy around the `e₃` loop. -/
theorem holonomyAxis_antidiagCoordSeam (x : Fin 3 → ℤ) :
    holonomyAxis a b c (antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b c)) x = 1 := by
  refine Finset.prod_eq_one fun t _ ↦ ?_
  rw [antidiagCoordSeam_linkEquiv]
  simp

/-! ### The boundary character of the background -/

/-- **The background realizes the character on `a e₋`**. -/
theorem holonomy_diagonal_diagTorusBackground [NeZero a] (ea eb ec : ℤ) (x : Fin 3 → ℤ) :
    holonomyDiagonal a b c (diagTorusBackground a b c ea eb ec) x = (-1) ^ ea := by
  rw [diagTorusBackground, holonomyDiagonal_mul, holonomyDiagonal_mul, holonomyDiagonal_zpow,
    holonomyDiagonal_zpow, holonomyDiagonal_zpow, holonomyDiagonal_diagCoordSeam,
    holonomyDiagonal_antidiagCoordSeam, holonomyDiagonal_axisCoordSeam, one_zpow, one_zpow,
    mul_one, mul_one]

/-- **The background realizes the character on `b e₊`**. -/
theorem holonomy_antidiagonal_diagTorusBackground [NeZero b] (ea eb ec : ℤ) (x : Fin 3 → ℤ) :
    holonomyAntidiagonal a b c (diagTorusBackground a b c ea eb ec) x = (-1) ^ eb := by
  rw [diagTorusBackground, holonomyAntidiagonal_mul, holonomyAntidiagonal_mul,
    holonomyAntidiagonal_zpow, holonomyAntidiagonal_zpow, holonomyAntidiagonal_zpow,
    holonomyAntidiagonal_diagCoordSeam, holonomyAntidiagonal_antidiagCoordSeam,
    holonomyAntidiagonal_axisCoordSeam, one_zpow, one_zpow, one_mul, mul_one]

/-- **The background realizes the character on `c e₃`**. -/
theorem holonomy_axis_diagTorusBackground [NeZero c] (ea eb ec : ℤ) (x : Fin 3 → ℤ) :
    holonomyAxis a b c (diagTorusBackground a b c ea eb ec) x = (-1) ^ ec := by
  rw [diagTorusBackground, holonomyAxis_mul, holonomyAxis_mul, holonomyAxis_zpow,
    holonomyAxis_zpow, holonomyAxis_zpow, holonomyAxis_diagCoordSeam,
    holonomyAxis_antidiagCoordSeam, holonomyAxis_axisCoordSeam, one_zpow, one_zpow, one_mul,
    one_mul]

/-! ### The obstruction at the `ℓ₋` mirrors -/

variable [NeZero a]

open Classical in
/-- **The seam of an `ℓ₋` mirror has holonomy `-1`** around the `e₋` loop. -/
theorem holonomyDiagonal_seam (k : ℤ) (x : Fin 3 → ℤ) :
    holonomyDiagonal a b c (diagonalOf (τ := 0) (σ := 1) (by decide) a
      (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c) k).seam x = -1 := by
  obtain ⟨g, hg⟩ := exists_diagCoordSeam_eq_seam_mul_gaugeLinkField (τ := 0) (σ := 1)
    (by decide) a (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c) k
  have h := holonomyDiagonal_diagCoordSeam a b c x
  rwa [hg, holonomyDiagonal_mul, holonomyDiagonal_gaugeLinkField, mul_one] at h

open Classical in
/-- **Link fields invariant under the reflection in `x₀ - x₁ = k` have trivial holonomy** around
the `e₋` loop: the reflection maps the loop onto itself, reversed. -/
theorem holonomyDiagonal_eq_one_of_reflectLinkField_eq (k : ℤ)
    {u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle}
    (hu : reflectLinkField (diagonalOf (τ := 0) (σ := 1) (by decide) a
      (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c)
        k).photon.toLatticeReflection u = u) (x : Fin 3 → ℤ) :
    holonomyDiagonal a b c u x = 1 := by
  obtain ⟨F, hF⟩ : ∃ F : ℤ → Circle, ∀ j : ℤ, F j =
      u (linkEquiv (((x + j • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) :
        (Fin 3 → ℤ) ⧸ diagTorus a b c), 1)) := ⟨_, fun _ ↦ rfl⟩
  have hper : Function.Periodic F a := fun j ↦ by
    rw [hF, hF, add_smul, ← add_assoc, mk_add_smul_diagonal]
  have hE : ∀ t : ℤ, u (linkEquiv (((x + t • (Pi.single 0 1 - Pi.single 1 1) : Fin 3 → ℤ) :
      (Fin 3 → ℤ) ⧸ diagTorus a b c), 0)) = F (x 1 - x 0 + k - t) := by
    intro t
    have h := congrFun hu (linkEquiv (((x + t • (Pi.single 0 1 - Pi.single 1 1) :
      Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ diagTorus a b c), 0))
    rw [reflectLinkField_diagonalOf_linkEquiv, diagRefl_mk, Equiv.swap_apply_left] at h
    rw [← h, hF]
    congr 3
    refine congrArg _ (funext fun i ↦ ?_)
    fin_cases i <;> simp [Equiv.swap_apply_def] <;> ring
  rw [holonomyDiagonal]
  refine (Finset.prod_congr rfl fun t _ ↦ ?_).trans
    (?_ : ∏ t ∈ Finset.range a, F (x 1 - x 0 + k - t) * (F (t + 1))⁻¹ = 1)
  · have hstep : (x + (t : ℤ) • (Pi.single 0 1 - Pi.single 1 1) + Pi.single 0 1 -
        Pi.single 1 1 : Fin 3 → ℤ) = x + ((t : ℤ) + 1) • (Pi.single 0 1 - Pi.single 1 1) := by
      rw [add_smul, one_smul]
      abel
    rw [hE, hstep, hF, hF]
  · rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, hper.prod_range_sub,
      hper.prod_range_add, mul_inv_cancel]

open Classical in
/-- **No admissible decomposition at the `ℓ₋` mirrors for a character even on `a e₋`**: the
background is not a reflection-invariant link field times the seam of the mirror `x₀ - x₁ = k`,
up to a gauge transformation (the diagonal mirror cuts no link, so this is the admissibility of
`isReflectionPositiveOn_chamberLaw_diagonalOf`). -/
theorem not_exists_admissible_diagonal (k : ℤ) (ea eb ec : ℤ) (hea : Even ea) :
    ¬ ∃ (τ₀ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle)
      (g : (Fin 3 → ℤ) ⧸ diagTorus a b c → Circle),
      reflectLinkField (diagonalOf (τ := 0) (σ := 1) (by decide) a
        (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c)
          k).photon.toLatticeReflection τ₀ = τ₀ ∧
      diagTorusBackground a b c ea eb ec =
        τ₀ * (diagonalOf (τ := 0) (σ := 1) (by decide) a (smul_diagonal_mem_diagTorus a b c)
          (dvd_sub_of_mem_diagTorus a b c) k).seam *
          gaugeLinkField (QuotientAddGroup.mk' (diagTorus a b c)) g := by
  rintro ⟨τ₀, g, hτ₀, h⟩
  have hhol := congrArg (fun u ↦ holonomyDiagonal a b c u 0) h
  rw [holonomyDiagonal_mul, holonomyDiagonal_mul] at hhol
  rw [holonomy_diagonal_diagTorusBackground, hea.neg_one_zpow,
    holonomyDiagonal_eq_one_of_reflectLinkField_eq a b c k hτ₀, holonomyDiagonal_seam,
    holonomyDiagonal_gaugeLinkField, one_mul, mul_one] at hhol
  exact Circle.neg_ne_self 1 hhol.symm

end AbelianGauge
