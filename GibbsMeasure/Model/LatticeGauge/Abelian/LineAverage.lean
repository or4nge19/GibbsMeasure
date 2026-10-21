/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.Gaussian
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The straight-line block average and the curl bound of the effective Maxwell form

On the torus `(ℤ/LN)^ι` (`d = #ι`) blocked to `(ℤ/N)^ι`, the **straight-line block average**
`torusLineAverage L N` of a field `A` on the links is, on the coarse link `(z, μ)`, the average
over the sites `x` of the block `z` of the sums of `A` along the straight paths of `L` steps from
`x` along `μ`: the average `Q` of CMP 95 (1.11) and `Q_k` of (1.18) (there divided by `L`), the
average of the Fourier analysis of §C–E.

**Relation with the double-contour average** (`torusBlockAverage_eq_torusLineAverage_sub_gradient`).
The carrier's linearised double-contour average `torusBlockAverage` differs from the straight-line
average by a coarse gradient:

  `torusBlockAverage A = torusLineAverage A - ∇ (contourPotential A)`,

`contourPotential A z` the average over the sites of the block `z` and the contours of the family
of the sums of `A` from the centre. In particular the two averages have the same curl
(`curl_torusBlockAverage`).

**Stokes and the curl bound.** The curl of the line average is the block average of the sums of
the fine curl over the `L × L` squares (`curl_torusLineAverage`, from the discrete Stokes formula
for a rectangle `sum_range_sum_range_curl`); by Cauchy–Schwarz over the `L ^ (d + 2)` terms and
translation invariance,

  `L ^ d ‖curl (Q A)‖² ≤ L ^ 4 ‖curl A‖²`

for `Q` either average (`sum_sq_curl_torusLineAverage_le`, `sum_sq_curl_torusBlockAverage_le`).

## Main results

* `mul_dotProduct_curlMatrix_le_mul_blockForm` (**the lower bound of CMP 95 (1.67)**): for every
  coarse field `B`, `L ^ d ‖curl B‖² ≤ L ^ 4 ‖blockForm (curl) B‖²`, i.e. the least Maxwell action
  of a fine field with block average `B` is at least `L ^ (d - 4)` times the coarse Maxwell action
  of `B`. On the fine lattice of spacing `η = 1 / L` (fine curls `η ^ 2` times the physical ones,
  physical norms `η ^ d ∑`) this is `⟨∂₁ B, ∂₁ B⟩ ≤ ⟨B, 𝒜₁ B⟩`, with constant `1`.
* `pow_mul_dotProduct_curlMatrix_le_pow_mul_iterBlockForm`: after `k` steps,
  `L ^ (d k) ‖curl B‖² ≤ L ^ (4 k) ‖iterBlockForm k (curl) B‖²`, i.e. `⟨∂₁ B, ∂₁ B⟩ ≤ ⟨B, 𝒜_k B⟩`
  on the lattice of spacing `L ^ (-k)`.

The upper bound of CMP 95 (1.67), `⟨B, 𝒜_k B⟩ ≤ γ₁ ⟨∂₁ B, ∂₁ B⟩`, is not proved here: the face
field (`faceField`), a right inverse of the average, carries the flux of each coarse plaquette on
`L ^ (d - 2)` fine plaquettes and gives only `‖curl (faceField B)‖² = L ^ (d - 2) ‖curl B‖²`,
a factor `L ^ 2` above the scale of the bound; the sharp bound needs an extension spreading the
flux over the `L ^ d` plaquettes of the block (CMP 95 (1.58)–(1.66)).

## References

* T. Bałaban, *Propagators and renormalization transformations for lattice gauge theories. I*,
  Comm. Math. Phys. 95 (1984), (1.8)–(1.18), (1.65)–(1.67).
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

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

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-! ### Sums over the blocks -/

/-- Sums over the fine torus are sums over the blocks of sums over the offsets from the centres. -/
theorem sum_sum_blockOffsets_torusBlockCenter_add {M : Type*} [AddCommMonoid M]
    (G : (ι → ZMod (L * N)) → M) :
    ∑ z, ∑ n ∈ blockOffsets L, G (torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1) =
      ∑ x, G x := by
  simp only [sum_zsmul_single_one]
  rw [← sum_product']
  refine sum_nbij' (fun p ↦ torusBlockCenter L N p.1 + fun ν ↦ (p.2 ν : ZMod (L * N)))
    (fun x ↦ (torusBlockIndex L N x, torusBlockOffset L N x)) (fun _ _ ↦ mem_univ _)
    (fun x _ ↦ mem_product.2 ⟨mem_univ _, mem_blockOffsets.2 (torusBlockOffset_mem_box x)⟩)
    (fun p hp ↦ ?_) (fun x _ ↦ torusBlockCenter_torusBlockIndex_add_torusBlockOffset x)
    (fun _ _ ↦ rfl)
  obtain ⟨-, hn⟩ := mem_product.1 hp
  have h := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) p.1
    (mem_blockOffsets.1 hn)
  exact Prod.ext h.1 h.2

/-! ### The straight-line average and the contour potential -/

variable (L N) in
/-- **The straight-line block average**: on the coarse link `(z, μ)`, the average over the sites
`x` of the block `z` of the sum of `A` along the `L` links from `x` along `μ`. -/
noncomputable def torusLineAverage :
    (LatticeLink (ι → ZMod (L * N)) ι → ℝ) →ₗ[ℝ] LatticeLink (ι → ZMod N) ι → ℝ where
  toFun A c := ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
    pathSum (Pi.single · 1) A (torusBlockCenter L N c.site + ∑ ν, n ν • Pi.single ν 1)
      (List.replicate L (c.dir, true))
  map_add' A B := by
    ext c
    simp only [Pi.add_apply, pathSum_add, mul_add, sum_add_distrib]
  map_smul' r A := by
    ext c
    simp only [Pi.smul_apply, pathSum_smul, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun n _ ↦ by ring

omit [NeZero L] [NeZero N] in
theorem torusLineAverage_apply (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (c : LatticeLink (ι → ZMod N) ι) :
    torusLineAverage L N A c = ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
      pathSum (Pi.single · 1) A (torusBlockCenter L N c.site + ∑ ν, n ν • Pi.single ν 1)
        (List.replicate L (c.dir, true)) :=
  rfl

variable (L N) in
/-- **The contour potential**: the average over the sites of the block `z` and over the contours
of the family `𝐆(n)` of the sums of `A` from the centre of the block. -/
noncomputable def contourPotential (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (z : ι → ZMod N) : ℝ :=
  ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
    ∑ Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
      pathSum (Pi.single · 1) A (torusBlockCenter L N z) Γ

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem sum_inv_card_mul_add {α : Type*} {s : Finset α} (hs : 0 < #s) (f : α → ℝ) (c : ℝ) :
    ∑ a ∈ s, ((#s : ℝ))⁻¹ * (f a + c) = ∑ a ∈ s, ((#s : ℝ))⁻¹ * f a + c := by
  have hs' : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [mul_add, sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hs', one_mul]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem sum_inv_card_mul_sub {α : Type*} {s : Finset α} (hs : 0 < #s) (c : ℝ) (f : α → ℝ) :
    ∑ a ∈ s, ((#s : ℝ))⁻¹ * (c - f a) = c - ∑ a ∈ s, ((#s : ℝ))⁻¹ * f a := by
  have hs' : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [mul_sub, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hs', one_mul]

/-- **The double-contour average is the straight-line average minus a coarse gradient**:
`torusBlockAverage A = torusLineAverage A - ∇ (contourPotential A)`. -/
theorem torusBlockAverage_eq_torusLineAverage_sub_gradient
    (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    torusBlockAverage L N A =
      torusLineAverage L N A - gradient (Pi.single · 1) (contourPotential L N A) := by
  ext ⟨z, μ⟩
  simp only [Pi.sub_apply, torusLineAverage_apply, gradient_apply, LatticeLink.target_mk,
    contourPotential, torusBlockCenter_add_single, torusBlockAverage_apply, blockAverage]
  set y := torusBlockCenter L N z
  set c : ℝ := ((L : ℝ) ^ Fintype.card ι)⁻¹
  set S₀ := pathSum (Pi.single · 1) A y (List.replicate L (μ, true))
  set S : (ι → ℤ) → ℝ := fun n ↦
    pathSum (Pi.single · 1) A (y + ∑ ν, n ν • Pi.single ν 1) (List.replicate L (μ, true))
  set P : (ι → ℤ) → ℝ := fun n ↦ ∑ Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
    pathSum (Pi.single · 1) A y Γ
  set P' : (ι → ℤ) → ℝ := fun n ↦ ∑ Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
    pathSum (Pi.single · 1) A (y + L • (Pi.single μ 1 : ι → ZMod (L * N))) Γ
  have hc : ∑ _n ∈ (blockOffsets L : Finset (ι → ℤ)), c = 1 := by
    have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    rw [sum_const, card_blockOffsets, nsmul_eq_mul]
    push_cast
    simp only [c]
    field_simp
  have hloop : ∀ n ∈ (blockOffsets L : Finset (ι → ℤ)),
      ∑ Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
        ∑ Γ' ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
          pathSum (Pi.single · 1) A y (blockLoopWord L μ Γ Γ') = P n + ((S n - S₀) - P' n) :=
    fun n _ ↦ by
      have hpos := card_contourFamily_pos (ι := ι) n
      have h1 : ∀ Γ ∈ contourFamily n, ∑ Γ' ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
          pathSum (Pi.single · 1) A y (blockLoopWord L μ Γ Γ') =
            pathSum (Pi.single · 1) A y Γ + ((S n - S₀) - P' n) := fun Γ hΓ ↦ by
        rw [← add_sub_assoc, ← sum_inv_card_mul_sub hpos]
        refine sum_congr rfl fun Γ' hΓ' ↦ ?_
        rw [pathSum_blockLoopWord hΓ hΓ']
        simp only [S, S₀, y]
        ring
      rw [sum_congr rfl fun Γ hΓ ↦ by rw [h1 Γ hΓ], sum_inv_card_mul_add hpos]
  rw [sum_congr rfl fun n hn ↦ by rw [hloop n hn]]
  have hsplit : ∀ n, c * (P n + ((S n - S₀) - P' n)) = c * P n + c * S n - c * P' n - c * S₀ :=
    fun n ↦ by ring
  simp only [hsplit, sum_sub_distrib, sum_add_distrib, ← sum_mul, hc, one_mul]
  ring

/-- **The two averages have the same curl.** -/
theorem curl_torusBlockAverage (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    curl (Pi.single · 1) (torusBlockAverage L N A) =
      curl (Pi.single · 1) (torusLineAverage L N A) := by
  rw [torusBlockAverage_eq_torusLineAverage_sub_gradient, map_sub, curl_gradient, sub_zero]

/-! ### Stokes for the straight-line average -/

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **Stokes for an `L × L` square**: the sum of `A` around the boundary of the square spanned
by `L` steps along `μ` and along `ν` at `x` is the sum of the curl over its `L ^ 2` plaquettes. -/
theorem pathSum_replicate_square {X : Type*} [AddCommGroup X] (e : ι → X)
    (A : LatticeLink X ι → ℝ) (x : X) {μ ν : ι} (h : μ < ν) :
    pathSum e A x (List.replicate L (μ, true)) +
        pathSum e A (x + L • e μ) (List.replicate L (ν, true)) -
        pathSum e A (x + L • e ν) (List.replicate L (μ, true)) -
        pathSum e A x (List.replicate L (ν, true)) =
      ∑ s ∈ range L, ∑ t ∈ range L, curl e A ⟨x + s • e μ + t • e ν, μ, ν, h⟩ := by
  simp only [pathSum_replicate, curl_apply]
  rw [sum_range_sum_range_curl (fun w ↦ A ⟨w, μ⟩) (fun w ↦ A ⟨w, ν⟩) x (e μ) (e ν) L L]
  simp only [sum_sub_distrib]
  have h1 : ∀ j : ℕ, x + j • e μ + L • e ν = x + L • e ν + j • e μ := fun j ↦ by abel
  simp only [h1]
  ring

/-- **Stokes for the straight-line average**: the curl of `Q A` on the coarse plaquette `(z; μν)`
is the block average of the sums of `curl A` over the `L × L` squares. -/
theorem curl_torusLineAverage (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) (z : ι → ZMod N)
    {μ ν : ι} (h : μ < ν) :
    curl (Pi.single · 1) (torusLineAverage L N A) ⟨z, μ, ν, h⟩ =
      ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ s ∈ range L, ∑ t ∈ range L,
        curl (Pi.single · 1) A ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 +
          s • Pi.single μ 1 + t • Pi.single ν 1, μ, ν, h⟩ := by
  rw [curl_apply]
  simp only [torusLineAverage_apply, torusBlockCenter_add_single]
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← pathSum_replicate_square _ A _ h, add_right_comm (torusBlockCenter L N z),
    add_right_comm (torusBlockCenter L N z) (L • Pi.single ν 1)]
  ring

/-! ### The curl bound -/

/-- Sums over the plaquettes are sums over the pairs of directions of sums over the sites. -/
theorem sum_latticePlaquette_eq {M : Type*} [AddCommMonoid M] {X : Type*} [Fintype X]
    (F : LatticePlaquette X ι → M) :
    ∑ p, F p = ∑ q : {q : ι × ι // q.1 < q.2}, ∑ x, F ⟨x, q.1.1, q.1.2, q.2⟩ := by
  rw [← LatticePlaquette.equivProd.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

/-- **The block averages of square sums contract**: for every function `G` on the fine sites and
steps `a`, `b`, `L ^ d ∑_z (L^{-d} ∑_{n, s, t < L} G(z + n + s a + t b))² ≤ L ^ 4 ∑_x G(x)²`. -/
theorem mul_sum_sq_blockAverage_squareSum_le (G : (ι → ZMod (L * N)) → ℝ)
    (a b : ι → ZMod (L * N)) :
    (L : ℝ) ^ Fintype.card ι * ∑ z : ι → ZMod N, (∑ n ∈ blockOffsets L,
      ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ s ∈ range L, ∑ t ∈ range L,
        G (torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 + s • a + t • b)) ^ 2 ≤
      (L : ℝ) ^ 4 * ∑ x, G x ^ 2 := by
  set K : ℝ := (L : ℝ) ^ Fintype.card ι
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hK : 0 < K := by positivity
  set nv : (ι → ℤ) → ι → ZMod (L * N) := fun n ↦ ∑ κ, n κ • Pi.single κ 1
  -- Cauchy–Schwarz over the block and the square
  have hcs : ∀ z : ι → ZMod N, K * (∑ n ∈ blockOffsets L, K⁻¹ * ∑ s ∈ range L, ∑ t ∈ range L,
      G (torusBlockCenter L N z + nv n + s • a + t • b)) ^ 2 ≤
        L ^ 2 * ∑ n ∈ blockOffsets L, ∑ s ∈ range L, ∑ t ∈ range L,
          G (torusBlockCenter L N z + nv n + s • a + t • b) ^ 2 := fun z ↦ by
    rw [← mul_sum]
    have h3 : (∑ n ∈ blockOffsets L, ∑ s ∈ range L, ∑ t ∈ range L,
        G (torusBlockCenter L N z + nv n + s • a + t • b)) ^ 2 ≤
          K * (L * (L * ∑ n ∈ blockOffsets L, ∑ s ∈ range L, ∑ t ∈ range L,
            G (torusBlockCenter L N z + nv n + s • a + t • b) ^ 2)) := by
      refine (sq_sum_le_card_mul_sum_sq (s := blockOffsets L)).trans ?_
      rw [card_blockOffsets]
      push_cast
      refine mul_le_mul_of_nonneg_left ?_ hK.le
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun n _ ↦ (sq_sum_le_card_mul_sum_sq (s := range L)).trans ?_
      rw [card_range]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_sum]
      exact sum_le_sum fun s _ ↦
        (sq_sum_le_card_mul_sum_sq (s := range L)).trans (by rw [card_range])
    calc K * (K⁻¹ * ∑ n ∈ blockOffsets L, ∑ s ∈ range L, ∑ t ∈ range L,
          G (torusBlockCenter L N z + nv n + s • a + t • b)) ^ 2
        = K⁻¹ * (∑ n ∈ blockOffsets L, ∑ s ∈ range L, ∑ t ∈ range L,
            G (torusBlockCenter L N z + nv n + s • a + t • b)) ^ 2 := by
          field_simp
      _ ≤ K⁻¹ * (K * (L * (L * ∑ n ∈ blockOffsets L, ∑ s ∈ range L, ∑ t ∈ range L,
            G (torusBlockCenter L N z + nv n + s • a + t • b) ^ 2))) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = L ^ 2 * ∑ n ∈ blockOffsets L, ∑ s ∈ range L, ∑ t ∈ range L,
            G (torusBlockCenter L N z + nv n + s • a + t • b) ^ 2 := by
          field_simp
  -- translation invariance
  have htrans : ∀ s t : ℕ, ∑ z : ι → ZMod N, ∑ n ∈ blockOffsets L,
      G (torusBlockCenter L N z + nv n + s • a + t • b) ^ 2 = ∑ x, G x ^ 2 := fun s t ↦ by
    have h1 := sum_sum_blockOffsets_torusBlockCenter_add (L := L) (N := N)
      (fun x ↦ G (x + s • a + t • b) ^ 2)
    simp only [nv] at h1 ⊢
    rw [h1]
    have := Equiv.sum_comp (Equiv.addRight (s • a + t • b)) (fun x ↦ G x ^ 2)
    simpa only [Equiv.coe_addRight, add_assoc] using this
  have hcomm : ∀ F : (ι → ZMod N) → (ι → ℤ) → ℕ → ℕ → ℝ,
      ∑ z, ∑ n ∈ blockOffsets L, ∑ s ∈ range L, ∑ t ∈ range L, F z n s t =
        ∑ s ∈ range L, ∑ t ∈ range L, ∑ z, ∑ n ∈ blockOffsets L, F z n s t := fun F ↦ by
    calc ∑ z, ∑ n ∈ blockOffsets L, ∑ s ∈ range L, ∑ t ∈ range L, F z n s t
        = ∑ z, ∑ s ∈ range L, ∑ n ∈ blockOffsets L, ∑ t ∈ range L, F z n s t :=
          sum_congr rfl fun z _ ↦ sum_comm
      _ = ∑ s ∈ range L, ∑ z, ∑ n ∈ blockOffsets L, ∑ t ∈ range L, F z n s t := sum_comm
      _ = ∑ s ∈ range L, ∑ z, ∑ t ∈ range L, ∑ n ∈ blockOffsets L, F z n s t :=
          sum_congr rfl fun s _ ↦ sum_congr rfl fun z _ ↦ sum_comm
      _ = ∑ s ∈ range L, ∑ t ∈ range L, ∑ z, ∑ n ∈ blockOffsets L, F z n s t :=
          sum_congr rfl fun s _ ↦ sum_comm
  rw [mul_sum]
  calc ∑ z, K * (∑ n ∈ blockOffsets L, K⁻¹ * ∑ s ∈ range L, ∑ t ∈ range L,
        G (torusBlockCenter L N z + nv n + s • a + t • b)) ^ 2
      ≤ ∑ z, L ^ 2 * ∑ n ∈ blockOffsets L, ∑ s ∈ range L, ∑ t ∈ range L,
          G (torusBlockCenter L N z + nv n + s • a + t • b) ^ 2 :=
        sum_le_sum fun z _ ↦ hcs z
    _ = L ^ 2 * ∑ s ∈ range L, ∑ t ∈ range L, ∑ z : ι → ZMod N, ∑ n ∈ blockOffsets L,
          G (torusBlockCenter L N z + nv n + s • a + t • b) ^ 2 := by
        rw [← mul_sum, hcomm (fun z n s t ↦ G (torusBlockCenter L N z + nv n + s • a + t • b) ^ 2)]
    _ = L ^ 4 * ∑ x, G x ^ 2 := by
        rw [sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ htrans s t]
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring

/-- **The straight-line average contracts the curl**: `L ^ d ‖curl (Q A)‖² ≤ L ^ 4 ‖curl A‖²`. -/
theorem sum_sq_curl_torusLineAverage_le (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    (L : ℝ) ^ Fintype.card ι * ∑ p, curl (Pi.single · 1) (torusLineAverage L N A) p ^ 2 ≤
      (L : ℝ) ^ 4 * ∑ p, curl (Pi.single · 1) A p ^ 2 := by
  rw [sum_latticePlaquette_eq, sum_latticePlaquette_eq, mul_sum, mul_sum]
  refine sum_le_sum fun q _ ↦ ?_
  obtain ⟨⟨μ, ν⟩, h⟩ := q
  simp only [curl_torusLineAverage _ _ h]
  exact mul_sum_sq_blockAverage_squareSum_le (fun x ↦ curl (Pi.single · 1) A ⟨x, μ, ν, h⟩)
    (Pi.single μ 1) (Pi.single ν 1)

/-- **The double-contour average contracts the curl**: `L ^ d ‖curl (Q A)‖² ≤ L ^ 4 ‖curl A‖²`. -/
theorem sum_sq_curl_torusBlockAverage_le (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    (L : ℝ) ^ Fintype.card ι * ∑ p, curl (Pi.single · 1) (torusBlockAverage L N A) p ^ 2 ≤
      (L : ℝ) ^ 4 * ∑ p, curl (Pi.single · 1) A p ^ 2 := by
  rw [curl_torusBlockAverage]
  exact sum_sq_curl_torusLineAverage_le A

/-- **`k` steps contract the curl**: `L ^ (d k) ‖curl (Q^k A)‖² ≤ L ^ (4 k) ‖curl A‖²`. -/
theorem sum_sq_curl_iterBlockAverage_le (k : ℕ)
    (A : LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ) :
    (L : ℝ) ^ (Fintype.card ι * k) * ∑ p, curl (Pi.single · 1) (iterBlockAverage L N k A) p ^ 2 ≤
      (L : ℝ) ^ (4 * k) * ∑ p, curl (Pi.single · 1) A p ^ 2 := by
  induction k with
  | zero =>
    simp only [iterBlockAverage, mul_zero, pow_zero, one_mul]
    exact le_rfl
  | succ k ih =>
    have hstep := sum_sq_curl_torusBlockAverage_le (L := L) (N := torusSize L N k) A
    have h := ih (torusBlockAverage L (torusSize L N k) A)
    have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    suffices key : (L : ℝ) ^ (Fintype.card ι * (k + 1)) * ∑ p, curl (Pi.single · 1)
        (iterBlockAverage L N k (torusBlockAverage L (torusSize L N k) A)) p ^ 2 ≤
          (L : ℝ) ^ (4 * (k + 1)) * ∑ p, curl (Pi.single · 1) A p ^ 2 from key
    calc (L : ℝ) ^ (Fintype.card ι * (k + 1)) *
          ∑ p, curl (Pi.single · 1)
            (iterBlockAverage L N k (torusBlockAverage L (torusSize L N k) A)) p ^ 2
        = (L : ℝ) ^ Fintype.card ι * ((L : ℝ) ^ (Fintype.card ι * k) *
            ∑ p, curl (Pi.single · 1)
              (iterBlockAverage L N k (torusBlockAverage L (torusSize L N k) A)) p ^ 2) := by
          rw [mul_add, mul_one, pow_add]
          ring
      _ ≤ (L : ℝ) ^ Fintype.card ι * ((L : ℝ) ^ (4 * k) *
            ∑ p, curl (Pi.single · 1) (torusBlockAverage L (torusSize L N k) A) p ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = (L : ℝ) ^ (4 * k) * ((L : ℝ) ^ Fintype.card ι *
            ∑ p, curl (Pi.single · 1) (torusBlockAverage L (torusSize L N k) A) p ^ 2) := by
          ring
      _ ≤ (L : ℝ) ^ (4 * k) * ((L : ℝ) ^ 4 * ∑ p, curl (Pi.single · 1) A p ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (L : ℝ) ^ (4 * (k + 1)) * ∑ p, curl (Pi.single · 1) A p ^ 2 := by
          rw [mul_add, mul_one, pow_add]
          ring

/-! ### The lower bound of the effective Maxwell form -/

omit [NeZero L] in
theorem dotProduct_curlMatrix_mulVec_self {M : ℕ} [NeZero M]
    (A : LatticeLink (ι → ZMod M) ι → ℝ) :
    (curlMatrix ι M *ᵥ A) ⬝ᵥ (curlMatrix ι M *ᵥ A) = ∑ p, curl (Pi.single · 1) A p ^ 2 := by
  rw [curlMatrix_mulVec, dotProduct]
  exact sum_congr rfl fun p _ ↦ (sq _).symm

variable {o : List ι}

/-- **The lower bound of the effective Maxwell form** (CMP 95 (1.67), first inequality): for every
coarse field `B`, `L ^ d ‖curl B‖² ≤ L ^ 4 ‖blockForm (curl) B‖²`; the least Maxwell action of a
fine field with block average `B` is at least `L ^ (d - 4)` times the Maxwell action of `B`. -/
theorem mul_dotProduct_curlMatrix_le_mul_blockForm (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    (L : ℝ) ^ Fintype.card ι * ((curlMatrix ι N *ᵥ B) ⬝ᵥ (curlMatrix ι N *ᵥ B)) ≤
      (L : ℝ) ^ 4 * ((blockForm L N o (curlMatrix ι (L * N)) *ᵥ B) ⬝ᵥ
        (blockForm L N o (curlMatrix ι (L * N)) *ᵥ B)) := by
  obtain ⟨A, hA, hval⟩ := (isLeast_blockForm_of_gradient (L := L) (N := N) ho ho'
    (curl_eq_zero_of_curlMatrix_mulVec_eq_zero (M := L * N))
    (curlMatrix_mulVec_gradient (M := L * N)) B).1
  dsimp only at hval
  rw [← hval, dotProduct_curlMatrix_mulVec_self, dotProduct_curlMatrix_mulVec_self,
    ← show torusBlockAverage L N A = B from hA]
  exact sum_sq_curl_torusBlockAverage_le A

/-- **The lower bound after `k` steps** (CMP 95 (1.67), first inequality, for `𝒜_k`):
`L ^ (d k) ‖curl B‖² ≤ L ^ (4 k) ‖iterBlockForm k (curl) B‖²`. -/
theorem pow_mul_dotProduct_curlMatrix_le_pow_mul_iterBlockForm (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    (L : ℝ) ^ (Fintype.card ι * k) * ((curlMatrix ι N *ᵥ B) ⬝ᵥ (curlMatrix ι N *ᵥ B)) ≤
      (L : ℝ) ^ (4 * k) * ((iterBlockForm L N o k (curlMatrix ι (torusSize L N k)) *ᵥ B) ⬝ᵥ
        (iterBlockForm L N o k (curlMatrix ι (torusSize L N k)) *ᵥ B)) := by
  obtain ⟨A, hA, hval⟩ := (isLeast_iterBlockForm (L := L) (N := N) ho ho' k
    (curl_eq_zero_of_curlMatrix_mulVec_eq_zero (M := torusSize L N k))
    (curlMatrix_mulVec_gradient (M := torusSize L N k)) B).1
  dsimp only at hval
  rw [← hval, dotProduct_curlMatrix_mulVec_self, dotProduct_curlMatrix_mulVec_self,
    ← show iterBlockAverage L N k A = B from hA]
  exact sum_sq_curl_iterBlockAverage_le k A

end LatticeGauge.Abelian
