/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LocalGreen

/-!
# Block averages of abelian cochains: gauge covariance, Stokes, and the curl bound

Let the fine torus `(ℤ/LN)^ι` (`d = #ι` directions, unit spacing) be divided into the blocks of
side `L` of `torusBlockIndex`, the sites of the coarse torus `(ℤ/N)^ι`, and let `e`, `e'` be the
unit steps of the two tori. For real cochains (`CubicalCochain`):

* `blockVertexAverage`: the average `Q' λ (y) = L^{-d} ∑_{x ∈ y} λ(x)` of a `0`-cochain over each
  block;
* `blockLineAverage`: the average over the block `y` of the line sums of length `L` in the
  direction `μ`, `Q A (y, μ) = L^{-d} ∑_{x ∈ y} ∑_{t < L} A(x + t e μ, μ)`: the abelian block
  average of a gauge field, the average of its integrals along the straight contours from the
  sites of the block to their translates by a coarse step;
* `blockPlaquetteAverage`: the average over the block of the sums over the `L × L` squares,
  `Q⁽²⁾ F (y; μ ν) = L^{-d} ∑_{x ∈ y} ∑_{s, t < L} F(x + s e μ + t e ν; μ ν)`.

## Main results

* `blockLineAverage_coboundary_zero` (gauge covariance): `Q (dλ) = d (Q' λ)`; a fine gauge
  transformation `A ↦ A + dλ` moves the averaged field by the coarse gauge transformation `Q' λ`.
* `coboundary_one_blockLineAverage` (Stokes): `d (Q A) = Q⁽²⁾ (dA)`. The curl of the averaged
  field is the average of the curl; the boundary of an `L × L` square is the sum of the
  boundaries of its plaquettes (`sum_range_sum_range_curl`).
* `sum_sq_blockPlaquetteAverage_le` (contraction): `‖Q⁽²⁾ F‖² ≤ L ^ (4 - d) ‖F‖²`, by
  Cauchy–Schwarz over the `L ^ (d + 2)` terms and translation invariance.
* `sum_sq_coboundary_one_blockLineAverage_le`: hence `‖d (Q A)‖² ≤ L ^ (4 - d) ‖dA‖²` for every
  `A`. With the fine spacing `η = 1 / L`, the fine curl `η ^ 2` times the physical one and the
  physical norm `η ^ d ∑`, this reads `⟨∂₁ B, ∂₁ B⟩ ≤ ‖∂A‖²` whenever `Q A = B`: the minimal
  Maxwell action with average `B` dominates the unit-lattice Maxwell action of `B`, with
  constant `1`.

The upper bound (the minimal action is at most a constant times `⟨∂₁ B, ∂₁ B⟩`) needs an
extension of `B` with controlled curl and is not proved here.

## References

* T. Bałaban, *Propagators and renormalization transformations for lattice gauge theories. I*,
  Comm. Math. Phys. 95 (1984), (1.18) (the average `Q_k`), (1.20) (gauge covariance), and the
  lower bound in (1.67).
-/

@[expose] public section

open Finset Function CubicalCochain CubicalCell

namespace LatticeGauge

/-! ### The discrete Stokes formula for a rectangle -/

/-- **The discrete Stokes formula for a rectangle**: the sum of the curls
`f(z) + g(z + a) - f(z + b) - g(z)` over the `m × k` rectangle `z = x + s a + t b` is the sum of
the boundary terms. -/
theorem sum_range_sum_range_curl {X R : Type*} [AddCommMonoid X] [AddCommGroup R]
    (f g : X → R) (x a b : X) (m k : ℕ) :
    ∑ s ∈ range m, ∑ t ∈ range k, (f (x + s • a + t • b) + g (x + s • a + t • b + a) -
        f (x + s • a + t • b + b) - g (x + s • a + t • b)) =
      (∑ s ∈ range m, (f (x + s • a) - f (x + s • a + k • b))) +
        ∑ t ∈ range k, (g (x + m • a + t • b) - g (x + t • b)) := by
  have h1 : ∀ s : ℕ, ∑ t ∈ range k, (f (x + s • a + t • b) - f (x + s • a + t • b + b)) =
      f (x + s • a) - f (x + s • a + k • b) := fun s ↦ by
    have := sum_range_sub' (fun t ↦ f (x + s • a + t • b)) k
    simp only [succ_nsmul, ← add_assoc, zero_smul, add_zero] at this
    exact this
  have h2 : ∀ t : ℕ, ∑ s ∈ range m, (g (x + s • a + t • b + a) - g (x + s • a + t • b)) =
      g (x + m • a + t • b) - g (x + t • b) := fun t ↦ by
    have := sum_range_sub (fun s ↦ g (x + s • a + t • b)) m
    simp only [zero_smul, add_zero] at this
    rw [← this]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [succ_nsmul]
    congr 1
    abel_nf
  have hsplit : ∀ s t : ℕ, f (x + s • a + t • b) + g (x + s • a + t • b + a) -
      f (x + s • a + t • b + b) - g (x + s • a + t • b) =
        (f (x + s • a + t • b) - f (x + s • a + t • b + b)) +
          (g (x + s • a + t • b + a) - g (x + s • a + t • b)) := fun s t ↦ by abel
  simp only [hsplit, sum_add_distrib, h1]
  rw [sum_comm]
  simp only [h2]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
/-- A coarse step is `L` fine steps: `L z + i + L e μ = L (z + e μ) + i`. -/
theorem torusBlockSite_add_nsmul_single (z : ι → ZMod N) (i : ι → Fin L) (μ : ι) :
    torusBlockSite L N z i + L • (Pi.single μ 1 : ι → ZMod (L * N)) =
      torusBlockSite L N (z + Pi.single μ 1) i := by
  have hmod (k : ℕ) : ((L * (k % N) : ℕ) : ZMod (L * N)) = ((L * k : ℕ) : ZMod (L * N)) := by
    conv_rhs => rw [← Nat.mod_add_div k N]
    rw [mul_add, Nat.cast_add, ← mul_assoc, Nat.cast_mul (L * N), ZMod.natCast_self, zero_mul,
      add_zero]
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [Pi.add_apply, torusBlockSite, Pi.smul_apply, Pi.single_eq_same, nsmul_one]
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, Nat.cast_add, Nat.cast_add, hmod]
    push_cast
    ring
  · simp [torusBlockSite, Pi.single_eq_of_ne hν]

/-! ### The block averages -/

variable (L N) in
/-- The average `Q' λ (y) = L^{-d} ∑_{x ∈ y} λ(x)` of a `0`-cochain of the fine torus over the
block `y`. -/
noncomputable def blockVertexAverage (u : CubicalCell (ι → ZMod (L * N)) ι 0 → ℝ) :
    CubicalCell (ι → ZMod N) ι 0 → ℝ :=
  fun c ↦ (Fintype.card (ι → Fin L) : ℝ)⁻¹ *
    ∑ i, u (vertexEquiv (torusBlockSite L N c.site i))

variable (L N) in
/-- The **abelian block average** of a `1`-cochain of the fine torus: the average over the block
`y` of the line sums `∑_{t < L} A(x + t e μ, μ)`. -/
noncomputable def blockLineAverage (A : CubicalCell (ι → ZMod (L * N)) ι 1 → ℝ) :
    CubicalCell (ι → ZMod N) ι 1 → ℝ :=
  fun c ↦ (Fintype.card (ι → Fin L) : ℝ)⁻¹ * ∑ i, ∑ t ∈ range L,
    A (linkEquiv (torusBlockSite L N (linkEquiv.symm c).1 i +
      t • Pi.single (linkEquiv.symm c).2 1, (linkEquiv.symm c).2))

variable (L N) in
/-- The average over the block `y` of the sums of a `2`-cochain over the `L × L` squares. -/
noncomputable def blockPlaquetteAverage
    (F : CubicalCell (ι → ZMod (L * N)) ι 2 → ℝ) : CubicalCell (ι → ZMod N) ι 2 → ℝ :=
  fun c ↦ (Fintype.card (ι → Fin L) : ℝ)⁻¹ * ∑ i, ∑ s ∈ range L, ∑ t ∈ range L,
    F (plaquetteEquiv (torusBlockSite L N (plaquetteEquiv.symm c).1 i +
      s • Pi.single (plaquetteEquiv.symm c).2.1.1 1 +
        t • Pi.single (plaquetteEquiv.symm c).2.1.2 1, (plaquetteEquiv.symm c).2))

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem blockLineAverage_linkEquiv (A : CubicalCell (ι → ZMod (L * N)) ι 1 → ℝ)
    (y : ι → ZMod N) (μ : ι) :
    blockLineAverage L N A (linkEquiv (y, μ)) = (Fintype.card (ι → Fin L) : ℝ)⁻¹ *
      ∑ i, ∑ t ∈ range L, A (linkEquiv (torusBlockSite L N y i + t • Pi.single μ 1, μ)) := by
  simp only [blockLineAverage, Equiv.symm_apply_apply]

omit [NeZero L] [NeZero N] in
theorem blockPlaquetteAverage_plaquetteEquiv
    (F : CubicalCell (ι → ZMod (L * N)) ι 2 → ℝ) (y : ι → ZMod N) {μ ν : ι} (h : μ < ν) :
    blockPlaquetteAverage L N F (plaquetteEquiv (y, ⟨(μ, ν), h⟩)) =
      (Fintype.card (ι → Fin L) : ℝ)⁻¹ * ∑ i, ∑ s ∈ range L, ∑ t ∈ range L,
        F (plaquetteEquiv (torusBlockSite L N y i + s • Pi.single μ 1 + t • Pi.single ν 1,
          ⟨(μ, ν), h⟩)) := by
  simp only [blockPlaquetteAverage, Equiv.symm_apply_apply]

/-! ### Gauge covariance and Stokes -/

omit [NeZero L] in
/-- **Gauge covariance of the block average**: `Q (dλ) = d (Q' λ)`. -/
theorem blockLineAverage_coboundary_zero (u : CubicalCell (ι → ZMod (L * N)) ι 0 → ℝ) :
    blockLineAverage L N (coboundary (Pi.single · 1) 0 u) =
      coboundary (Pi.single · 1) 0 (blockVertexAverage L N u) := by
  funext c
  obtain ⟨⟨y, μ⟩, rfl⟩ := linkEquiv.surjective c
  rw [blockLineAverage_linkEquiv, coboundary_zero_apply]
  simp only [coboundary_zero_apply, blockVertexAverage, vertexEquiv_apply]
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have := sum_range_sub (fun t ↦ u (vertexEquiv (torusBlockSite L N y i +
    t • (Pi.single μ 1 : ι → ZMod (L * N))))) L
  simp only [vertexEquiv_apply, succ_nsmul, ← add_assoc, zero_smul, add_zero] at this
  rw [this, torusBlockSite_add_nsmul_single]

omit [NeZero L] in
/-- **Stokes for the block average**: `d (Q A) = Q⁽²⁾ (dA)`. -/
theorem coboundary_one_blockLineAverage
    (A : CubicalCell (ι → ZMod (L * N)) ι 1 → ℝ) :
    coboundary (Pi.single · 1) 1 (blockLineAverage L N A) =
      blockPlaquetteAverage L N (coboundary (Pi.single · 1) 1 A) := by
  funext c
  obtain ⟨⟨y, ⟨μ, ν⟩, h⟩, rfl⟩ := plaquetteEquiv.surjective c
  rw [coboundary_one_apply _ _ h, blockPlaquetteAverage_plaquetteEquiv _ _ h]
  simp only [blockLineAverage_linkEquiv, coboundary_one_apply _ _ h]
  rw [← mul_add, ← mul_sub, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_range_sum_range_curl (fun z ↦ A (linkEquiv (z, μ))) (fun z ↦ A (linkEquiv (z, ν)))
    (torusBlockSite L N y i) (Pi.single μ 1) (Pi.single ν 1) L L, ← torusBlockSite_add_nsmul_single,
    ← torusBlockSite_add_nsmul_single]
  simp only [sum_sub_distrib]
  have e1 : ∀ s : ℕ, torusBlockSite L N y i + s • (Pi.single μ 1 : ι → ZMod (L * N)) +
      L • (Pi.single ν 1 : ι → ZMod (L * N)) =
        torusBlockSite L N y i + L • (Pi.single ν 1 : ι → ZMod (L * N)) +
          s • (Pi.single μ 1 : ι → ZMod (L * N)) := fun s ↦ by abel
  simp only [e1]
  abel

/-! ### The contraction of the plaquette average -/

/-- **The plaquette average contracts**: `∑ (Q⁽²⁾ F)² ≤ L ^ (4 - d) ∑ F²`, i.e.
`L ^ d ∑ (Q⁽²⁾ F)² ≤ L ^ 4 ∑ F²`. -/
theorem sum_sq_blockPlaquetteAverage_le (F : CubicalCell (ι → ZMod (L * N)) ι 2 → ℝ) :
    (Fintype.card (ι → Fin L) : ℝ) * ∑ c, blockPlaquetteAverage L N F c ^ 2 ≤
      (L : ℝ) ^ 4 * ∑ c, F c ^ 2 := by
  set K : ℝ := (Fintype.card (ι → Fin L) : ℝ)
  have hK : 0 < K := by
    have : Nonempty (ι → Fin L) := ⟨fun _ ↦ ⟨0, NeZero.pos L⟩⟩
    simp only [K]
    exact_mod_cast Fintype.card_pos
  have key : ∀ p : {q : ι × ι // q.1 < q.2},
      K * ∑ y, blockPlaquetteAverage L N F (plaquetteEquiv (y, p)) ^ 2 ≤
        L ^ 4 * ∑ x, F (plaquetteEquiv (x, p)) ^ 2 := by
    rintro ⟨⟨μ, ν⟩, h⟩
    set G : (ι → ZMod (L * N)) → ℝ := fun x ↦ F (plaquetteEquiv (x, ⟨(μ, ν), h⟩))
    simp only [blockPlaquetteAverage_plaquetteEquiv _ _ h]
    -- Cauchy–Schwarz over the block and the square
    have hcs : ∀ y : ι → ZMod N, K * (K⁻¹ * ∑ i, ∑ s ∈ range L, ∑ t ∈ range L,
        G (torusBlockSite L N y i + s • Pi.single μ 1 + t • Pi.single ν 1)) ^ 2 ≤
          L ^ 2 * ∑ i, ∑ s ∈ range L, ∑ t ∈ range L,
            G (torusBlockSite L N y i + s • Pi.single μ 1 + t • Pi.single ν 1) ^ 2 := fun y ↦ by
      have h3 : (∑ i, ∑ s ∈ range L, ∑ t ∈ range L,
          G (torusBlockSite L N y i + s • Pi.single μ 1 + t • Pi.single ν 1)) ^ 2 ≤
            K * (L * (L * ∑ i, ∑ s ∈ range L, ∑ t ∈ range L,
              G (torusBlockSite L N y i + s • Pi.single μ 1 + t • Pi.single ν 1) ^ 2)) := by
        refine (sq_sum_le_card_mul_sum_sq (α := ℝ) (s := univ)).trans ?_
        rw [card_univ]
        refine mul_le_mul_of_nonneg_left ?_ hK.le
        rw [mul_sum, mul_sum]
        refine sum_le_sum fun i _ ↦ (sq_sum_le_card_mul_sum_sq (α := ℝ) (s := range L)).trans ?_
        rw [card_range]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_sum]
        exact sum_le_sum fun s _ ↦
          (sq_sum_le_card_mul_sum_sq (α := ℝ) (s := range L)).trans (by rw [card_range])
      calc K * (K⁻¹ * ∑ i, ∑ s ∈ range L, ∑ t ∈ range L,
            G (torusBlockSite L N y i + s • Pi.single μ 1 + t • Pi.single ν 1)) ^ 2
          = K⁻¹ * (∑ i, ∑ s ∈ range L, ∑ t ∈ range L,
              G (torusBlockSite L N y i + s • Pi.single μ 1 + t • Pi.single ν 1)) ^ 2 := by
            field_simp
        _ ≤ K⁻¹ * (K * (L * (L * ∑ i, ∑ s ∈ range L, ∑ t ∈ range L,
              G (torusBlockSite L N y i + s • Pi.single μ 1 + t • Pi.single ν 1) ^ 2))) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = L ^ 2 * ∑ i, ∑ s ∈ range L, ∑ t ∈ range L,
              G (torusBlockSite L N y i + s • Pi.single μ 1 + t • Pi.single ν 1) ^ 2 := by
            field_simp
    have hcomm : ∀ a : (ι → ZMod N) → (ι → Fin L) → ℕ → ℕ → ℝ,
        ∑ y, ∑ i, ∑ s ∈ range L, ∑ t ∈ range L, a y i s t =
          ∑ s ∈ range L, ∑ t ∈ range L, ∑ y, ∑ i, a y i s t := fun a ↦ by
      calc ∑ y, ∑ i, ∑ s ∈ range L, ∑ t ∈ range L, a y i s t
          = ∑ y, ∑ s ∈ range L, ∑ i, ∑ t ∈ range L, a y i s t :=
            sum_congr rfl fun y _ ↦ sum_comm
        _ = ∑ s ∈ range L, ∑ y, ∑ i, ∑ t ∈ range L, a y i s t := sum_comm
        _ = ∑ s ∈ range L, ∑ y, ∑ t ∈ range L, ∑ i, a y i s t :=
            sum_congr rfl fun s _ ↦ sum_congr rfl fun y _ ↦ sum_comm
        _ = ∑ s ∈ range L, ∑ t ∈ range L, ∑ y, ∑ i, a y i s t :=
            sum_congr rfl fun s _ ↦ sum_comm
    -- translation invariance
    have htrans : ∀ s t : ℕ, ∑ y : ι → ZMod N, ∑ i,
        G (torusBlockSite L N y i + s • Pi.single μ 1 + t • Pi.single ν 1) ^ 2 =
          ∑ x, G x ^ 2 := fun s t ↦ by
      have h1 := sum_eq_sum_sum_torusBlockSite (L := L) (N := N) (fun x ↦
        G (x + s • Pi.single μ 1 + t • Pi.single ν 1) ^ 2)
      rw [← h1]
      have := Equiv.sum_comp (Equiv.addRight (s • Pi.single μ (1 : ZMod (L * N)) +
        t • Pi.single ν 1)) (fun x ↦ G x ^ 2)
      simpa only [Equiv.coe_addRight, add_assoc] using this
    calc K * ∑ y, (K⁻¹ * ∑ i, ∑ s ∈ range L, ∑ t ∈ range L,
          G (torusBlockSite L N y i + s • Pi.single μ 1 + t • Pi.single ν 1)) ^ 2
        ≤ ∑ y, L ^ 2 * ∑ i, ∑ s ∈ range L, ∑ t ∈ range L,
            G (torusBlockSite L N y i + s • Pi.single μ 1 + t • Pi.single ν 1) ^ 2 := by
          rw [mul_sum]
          exact sum_le_sum fun y _ ↦ hcs y
      _ = L ^ 2 * ∑ s ∈ range L, ∑ t ∈ range L, ∑ y : ι → ZMod N, ∑ i,
            G (torusBlockSite L N y i + s • Pi.single μ 1 + t • Pi.single ν 1) ^ 2 := by
          rw [← mul_sum]
          congr 1
          exact hcomm _
      _ = L ^ 4 * ∑ x, G x ^ 2 := by
          rw [sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ htrans s t]
          simp only [sum_const, card_range, nsmul_eq_mul]
          ring
  calc K * ∑ c, blockPlaquetteAverage L N F c ^ 2
      = ∑ p, K * ∑ y, blockPlaquetteAverage L N F (plaquetteEquiv (y, p)) ^ 2 := by
        rw [← plaquetteEquiv.sum_comp, Fintype.sum_prod_type, sum_comm, mul_sum]
    _ ≤ ∑ p, L ^ 4 * ∑ x, F (plaquetteEquiv (x, p)) ^ 2 := sum_le_sum fun p _ ↦ key p
    _ = L ^ 4 * ∑ c, F c ^ 2 := by
        rw [← plaquetteEquiv.sum_comp (fun c ↦ F c ^ 2), Fintype.sum_prod_type, sum_comm,
          mul_sum]

/-- **The curl of the block average**: `L ^ d ‖d (Q A)‖² ≤ L ^ 4 ‖dA‖²` for every `1`-cochain `A`;
on the lattice of spacing `1 / L` this is the lower bound `⟨∂₁ B, ∂₁ B⟩ ≤ ‖∂A‖²` for `Q A = B`. -/
theorem sum_sq_coboundary_one_blockLineAverage_le (A : CubicalCell (ι → ZMod (L * N)) ι 1 → ℝ) :
    (Fintype.card (ι → Fin L) : ℝ) *
        ∑ c, coboundary (Pi.single · 1) 1 (blockLineAverage L N A) c ^ 2 ≤
      (L : ℝ) ^ 4 * ∑ c, coboundary (Pi.single · 1) 1 A c ^ 2 := by
  rw [coboundary_one_blockLineAverage]
  exact sum_sq_blockPlaquetteAverage_le _

end LatticeGauge
