/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.Ring.GeomSum
public import GibbsMeasure.Model.LatticeGauge.Abelian.Fourier
public import GibbsMeasure.Model.LatticeGauge.Abelian.Landau
public import Mathlib.Algebra.Order.Chebyshev

/-!
# The straight-line block average and the bounds of the effective Maxwell form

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
(`curl_torusBlockAverage`) and the same effective forms.

**Stokes and the lower bound.** The curl of the line average is the block average of the sums of
the fine curl over the `L × L` squares (`curl_torusLineAverage`, from the discrete Stokes formula
for a rectangle `sum_range_sum_range_curl`); by Cauchy–Schwarz over the `L ^ (d + 2)` terms and
translation invariance, `L ^ d ‖curl (Q A)‖² ≤ L ^ 4 ‖curl A‖²` for `Q` either average
(`sum_sq_curl_torusLineAverage_le`, `sum_sq_curl_torusBlockAverage_le`).

**Plane waves and the upper bound.** The line average is diagonal on the plane waves: it maps
`e_p ⊗ δ_μ`, `p = minimalLift q`, to `L^{-d} β_q v_{q μ} e_q ⊗ δ_μ`, `β` and `v` the block and line
symbols (`sum_blockOffsets_sum_range_torusChar`). After `k` blockings the symbol is
`iterLineSymbol k q μ = L^{-dk} (∏_κ S_κ) S_μ`, `S_κ = ∑_{t < L^k} e^{2πi t p_κ / L^k N}` the symbol
of the straight sum of `L ^ k` steps (`iterLineSymbol_eq`: the line symbols of the successive
blockings telescope), and `|S_κ| ≥ 2 L ^ k / π` (`norm_iterLineSum_ge`). The plane-wave extension
`planeWaveExtension k B`, with the coefficients `B̂_μ(q) / (N ^ d iterLineSymbol k q μ)`, has
`k`-step block average `B` up to a coarse gradient, removed by a gauge transformation; its curl has
the coefficients `L ^ (d k) F̂_{μν}(q) / (N ^ d (∏_κ S_κ) S_μ S_ν)`, `F = curl B`
(`planeWaveExtension_curl_coeff`), and by Parseval
`L ^ (4 k) ‖curl A‖² ≤ (π / 2) ^ (2 d + 4) L ^ (d k) ‖curl B‖²`
(`pow_mul_sum_sq_curl_planeWaveExtension_le`).

## Main results

On the fine lattice of spacing `η = L ^ (-k)` (fine curls `η ^ 2` times the physical ones,
physical norms `η ^ d ∑`), `L ^ (d k) ‖curl B‖² ≤ L ^ (4 k) ‖𝒜‖²` reads
`⟨∂₁ B, ∂₁ B⟩ ≤ ⟨B, 𝒜_k B⟩`. The bounds of CMP 95 (1.67),
`γ₀ ⟨∂₁ B, ∂₁ B⟩ ≤ ⟨B, 𝒜_k B⟩ ≤ γ₁ ⟨∂₁ B, ∂₁ B⟩`, hold with `γ₀ = 1` and `γ₁ = (π / 2) ^ (2 d + 4)`,
uniformly in `k`, `L` and `N`:

* `mul_dotProduct_curlMatrix_le_mul_blockForm`,
  `pow_mul_dotProduct_curlMatrix_le_pow_mul_iterBlockForm` (**lower bound**):
  `L ^ (d k) ‖curl B‖² ≤ L ^ (4 k) ‖iterBlockForm k (curl) B‖²`.
* `pow_mul_blockForm_le_mul_dotProduct_curlMatrix`,
  `pow_mul_iterBlockForm_le_pow_mul_dotProduct_curlMatrix` (**upper bound**):
  `L ^ (4 k) ‖iterBlockForm k (curl) B‖² ≤ (π / 2) ^ (2 d + 4) L ^ (d k) ‖curl B‖²`.
* `pow_mul_dotProduct_le_mul_dotProduct_landau` (**the block-averaged Landau-gauge propagator is
  bounded below**): for `a > 0`,
  `L ^ 4 ‖B‖² ≤ (a L ^ 4 + 16 d (π / 2) ^ (2 d + 4) L ^ d) ⟨B, Q G Q* B⟩`, `G = 𝒜_a⁻¹`
  (`landauForm`), from the upper bound, `isLeast_landau` and
  `‖curl B‖² ≤ 16 d ‖B‖²` (`sum_sq_curl_le`). In `d = 4`, `Q G Q* ≥ (a + 64 (π / 2) ^ 12)⁻¹`
  uniformly in `L` and `N`: the vector analogue of the bound on `Q' G' Q'*` of CMP 95 §E (p. 26),
  and a uniform lower bound in (1.100).
* `pow_mul_dotProduct_le_mul_dotProduct_axial`: the same in axial gauge, for
  `S = T (Dᵀ D + Tᵀ T)⁻¹ Tᵀ`, `D = curl ∘ E`, `T = Q ∘ E`, whose inverse minus `1` is the effective
  form: `L ^ 4 ‖B‖² ≤ (L ^ 4 + 16 d (π / 2) ^ (2 d + 4) L ^ d) ⟨B, S B⟩`.
* `pow_mul_dotProduct_le_mul_dotProduct_inv_iterBlockForm` (the `k`-step version): with
  `𝒜_k = Kᵀ K`, `K = iterBlockForm k (curl)`,
  `L ^ (4 k) ‖B‖² ≤ (a L ^ (4 k) + 16 d (π / 2) ^ (2 d + 4) L ^ (d k)) ⟨B, (𝒜_k + a)⁻¹ B⟩`.
  All three are the inversion `Matrix.mul_re_dotProduct_le_mul_re_dotProduct_inv_mulVec` of the
  upper bound of (1.67).

## References

* T. Bałaban, *Propagators and renormalization transformations for lattice gauge theories. I*,
  Comm. Math. Phys. 95 (1984), (1.8)–(1.18), (1.29)–(1.37), (1.58)–(1.67), (1.100).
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

/-! ### Plane waves: the symbol of the straight-line average -/

section PlaneWave

open ZMod

omit [NeZero L] [NeZero N] in
/-- `torusSize L N k = L ^ k N`. -/
theorem torusSize_eq (k : ℕ) : torusSize L N k = L ^ k * N := by
  induction k with
  | zero => simp [torusSize]
  | succ k ih => rw [torusSize, ih, pow_succ]; ring

omit [NeZero N] in
/-- The offsets from the centre enumerate the block:
`∑_{n ∈ blockOffsets L} G(c_z + n) = ∑_{i ∈ [0, L)^ι} G(L z + i)`. -/
theorem sum_blockOffsets_torusBlockCenter_add {R : Type*} [AddCommMonoid R] (z : ι → ZMod N)
    (G : (ι → ZMod (L * N)) → R) :
    ∑ n ∈ blockOffsets L, G (torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1) =
      ∑ i, G (torusBlockSite L N z i) := by
  symm
  simp only [sum_zsmul_single_one]
  refine sum_nbij' (fun i μ ↦ ((i μ : ℕ) : ℤ) - ((L / 2 : ℕ) : ℤ))
    (fun n μ ↦ ⟨(n μ + ((L / 2 : ℕ) : ℤ)).toNat % L, Nat.mod_lt _ (NeZero.pos L)⟩)
    (fun i _ ↦ ?_) (fun _ _ ↦ mem_univ _) (fun i _ ↦ ?_) (fun n hn ↦ ?_) (fun i _ ↦ ?_)
  · rw [mem_blockOffsets]
    intro μ
    have := (i μ).2
    have : L / 2 ≤ L := Nat.div_le_self L 2
    omega
  · funext μ
    apply Fin.ext
    have := (i μ).2
    simp only [sub_add_cancel, Int.toNat_natCast, Nat.mod_eq_of_lt this]
  · funext μ
    have h := (mem_blockOffsets.1 hn) μ
    have h1 : (n μ + ((L / 2 : ℕ) : ℤ)).toNat < L := by omega
    simp only [Nat.mod_eq_of_lt h1]
    omega
  · congr 1
    funext μ
    simp only [torusBlockSite, torusBlockCenter, Pi.add_apply, Nat.cast_add, Nat.cast_mul,
      Int.cast_sub, Int.cast_natCast]
    ring

variable (L N) in
/-- **The line symbol** `∑_{t < L} e^{2πi t p_μ / LN}`, `p = minimalLift q`: the Fourier
symbol of the straight sum of `L` steps along `μ`. -/
noncomputable def lineSymbol (q : ι → ZMod N) (μ : ι) : ℂ :=
  ∑ t ∈ range L, ((AddChar.zmod (L * N) (minimalLift L N q μ) 1 : Circle) : ℂ) ^ t

omit [Fintype ι] [LinearOrder ι] in
/-- `L` fine steps make one coarse step: `(e^{2πi p_μ / LN}) ^ L = e^{2πi q_μ / N}`,
`p = minimalLift q`. -/
theorem zmod_minimalLift_one_pow (q : ι → ZMod N) (μ : ι) :
    ((AddChar.zmod (L * N) (minimalLift L N q μ) 1 : Circle) : ℂ) ^ L =
      ((AddChar.zmod N (q μ) 1 : Circle) : ℂ) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_one, minimalLift]
  conv_rhs => rw [← ZMod.coe_valMinAbs (q μ)]
  rw [show ((L : ℕ) : ZMod (L * N)) = (((L : ℕ) : ℤ) : ZMod (L * N)) by simp,
    show (1 : ZMod N) = ((1 : ℤ) : ZMod N) by simp, AddChar.zmod_intCast, AddChar.zmod_intCast]
  congr 2
  push_cast
  field_simp

/-- The block symbol is the product of the line symbols of the directions. -/
theorem blockSymbol_eq_prod_lineSymbol (q : ι → ZMod N) :
    blockSymbol L N q = ∏ μ, lineSymbol L N q μ := by
  have hprod : blockSymbol L N q = ∏ μ, ∑ t : Fin L,
      ((AddChar.zmod (L * N) (minimalLift L N q μ) ((t : ℕ) : ZMod (L * N)) : Circle) : ℂ) := by
    rw [Fintype.prod_sum (fun μ (t : Fin L) ↦
      ((AddChar.zmod (L * N) (minimalLift L N q μ) ((t : ℕ) : ZMod (L * N)) : Circle) : ℂ))]
    rfl
  rw [hprod]
  exact prod_congr rfl fun μ _ ↦ ZMod.sum_fin_zmod_eq_sum_range_pow _ L

/-- **The straight-line block sum of a plane wave**: the sum over the block `z` of the sums of
`e_p`, `p = minimalLift q`, along the straight paths of `L` steps along `μ` is
`e_q(z) β_q v_{q μ}`, the block and line symbols. -/
theorem sum_blockOffsets_sum_range_torusChar (q z : ι → ZMod N) (μ : ι) :
    ∑ n ∈ blockOffsets L, ∑ t ∈ range L, torusChar (L * N) (minimalLift L N q)
      (torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1 + t • Pi.single μ 1) =
      torusChar N q z * blockSymbol L N q * lineSymbol L N q μ := by
  simp only [torusChar_add_nsmul_single, ← mul_sum]
  rw [← sum_mul, sum_blockOffsets_torusBlockCenter_add (L := L) z
    (fun x ↦ torusChar (L * N) (minimalLift L N q) x)]
  simp only [torusChar_minimalLift_torusBlockSite, ← mul_sum]
  rfl

/-- The straight-line block sum of a sum of plane waves of momenta `minimalLift (r j)`. -/
theorem sum_blockOffsets_sum_range_sum_mul_torusChar {J : Type*} [Fintype J]
    (r : J → ι → ZMod N) (c : J → ℂ) (z : ι → ZMod N) (μ : ι) :
    ∑ n ∈ blockOffsets L, ∑ t ∈ range L, ∑ j, c j * torusChar (L * N) (minimalLift L N (r j))
      (torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1 + t • Pi.single μ 1) =
      ∑ j, c j * (torusChar N (r j) z * blockSymbol L N (r j) * lineSymbol L N (r j) μ) := by
  calc _ = ∑ n ∈ blockOffsets L, ∑ j, ∑ t ∈ range L, c j * torusChar (L * N)
        (minimalLift L N (r j))
        (torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1 + t • Pi.single μ 1) :=
        sum_congr rfl fun n _ ↦ sum_comm
    _ = ∑ j, ∑ n ∈ blockOffsets L, ∑ t ∈ range L, c j * torusChar (L * N)
        (minimalLift L N (r j))
        (torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1 + t • Pi.single μ 1) := sum_comm
    _ = _ := sum_congr rfl fun j _ ↦ by
        rw [← sum_blockOffsets_sum_range_torusChar, mul_sum]
        simp only [mul_sum]

/-- **The straight-line average of a plane-wave field**: the real part of
`∑_j c_{j μ} e_{minimalLift (r j)}` is mapped to the real part of
`∑_j c_{j μ} L^{-d} β_{r j} v_{r j, μ} e_{r j}`. -/
theorem torusLineAverage_re_sum {J : Type*} [Fintype J] (r : J → ι → ZMod N) (c : J → ι → ℂ) :
    torusLineAverage L N
        (fun l ↦ (∑ j, c j l.dir * torusChar (L * N) (minimalLift L N (r j)) l.site).re) =
      fun l ↦ (∑ j, c j l.dir * (((L : ℂ) ^ Fintype.card ι)⁻¹ *
        (blockSymbol L N (r j) * lineSymbol L N (r j) l.dir)) * torusChar N (r j) l.site).re := by
  ext ⟨z, μ⟩
  rw [torusLineAverage_apply]
  simp only [pathSum_replicate]
  simp only [← Complex.re_sum, ← Complex.re_ofReal_mul]
  congr 1
  calc _ = ∑ n ∈ blockOffsets L, ∑ t ∈ range L, ∑ j,
        ((L : ℂ) ^ Fintype.card ι)⁻¹ * c j μ *
          torusChar (L * N) (minimalLift L N (r j))
            (torusBlockCenter L N z + ∑ ν, n ν • Pi.single ν 1 + t • Pi.single μ 1) := by
        push_cast
        simp only [mul_sum, mul_assoc]
    _ = _ := by
        rw [sum_blockOffsets_sum_range_sum_mul_torusChar]
        refine sum_congr rfl fun j _ ↦ ?_
        ring

/-! ### The symbol after `k` blockings -/

variable (L N) in
/-- The lift of a coarse momentum `q` to the torus `(ℤ/L^k N)^ι` of `k` blockings, read in
`(-N/2, N/2]`; for `k = 1`, `minimalLift`. -/
def iterMinimalLift (k : ℕ) (q : ι → ZMod N) : ι → ZMod (torusSize L N k) :=
  fun μ ↦ (((q μ).valMinAbs : ℤ) : ZMod (torusSize L N k))

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem iterMinimalLift_zero (q : ι → ZMod N) : iterMinimalLift L N 0 q = q :=
  funext fun μ ↦ ZMod.coe_valMinAbs (q μ)

omit [Fintype ι] [LinearOrder ι] in
/-- The lift to `k + 1` blockings is the minimal lift of the lift to `k` blockings. -/
theorem iterMinimalLift_succ (k : ℕ) (q : ι → ZMod N) :
    iterMinimalLift L N (k + 1) q =
      minimalLift L (torusSize L N k) (iterMinimalLift L N k q) := by
  funext μ
  simp only [iterMinimalLift, minimalLift]
  congr 1
  symm
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  have h := (q μ).valMinAbs_mem_Ioc
  have hN : (N : ℤ) ≤ torusSize L N k := by
    rw [torusSize_eq]
    exact_mod_cast Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) k)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem iterMinimalLift_injective (k : ℕ) : Injective (iterMinimalLift (ι := ι) L N k) :=
  fun q q' h ↦ by
    funext μ
    have h1 := congrFun h μ
    simp only [iterMinimalLift] at h1
    have hd : N ∣ torusSize L N k := by rw [torusSize_eq]; exact Dvd.intro_left _ rfl
    have h2 := congrArg (ZMod.castHom hd (ZMod N)) h1
    simpa only [map_intCast, ZMod.coe_valMinAbs] using h2

omit [LinearOrder ι] in
theorem torusChar_iterMinimalLift_zero (q x : ι → ZMod N) :
    torusChar (torusSize L N 0) (iterMinimalLift L N 0 q) x = torusChar N q x := by
  change torusChar N (iterMinimalLift L N 0 q) x = _
  rw [iterMinimalLift_zero]

variable (L N) in
/-- **The symbol of `k` straight-line averages** at the coarse momentum `q`:
`∏_{j < k} L^{-d} β_j v_{j μ}`, the block and line symbols of the `j`-th blocking at the lift of
`q`. -/
noncomputable def iterLineSymbol (k : ℕ) (q : ι → ZMod N) (μ : ι) : ℂ :=
  ∏ j ∈ range k, ((L : ℂ) ^ Fintype.card ι)⁻¹ *
    (blockSymbol L (torusSize L N j) (iterMinimalLift L N j q) *
      lineSymbol L (torusSize L N j) (iterMinimalLift L N j q) μ)

theorem iterLineSymbol_succ (k : ℕ) (q : ι → ZMod N) (μ : ι) :
    iterLineSymbol L N (k + 1) q μ = iterLineSymbol L N k q μ * (((L : ℂ) ^ Fintype.card ι)⁻¹ *
      (blockSymbol L (torusSize L N k) (iterMinimalLift L N k q) *
        lineSymbol L (torusSize L N k) (iterMinimalLift L N k q) μ)) :=
  prod_range_succ _ _

variable (L N) in
/-- **The symbol of the straight sum of `L ^ k` steps** along `μ` on the torus of `k` blockings,
`S_μ = ∑_{t < L^k} e^{2πi t p_μ / L^k N}`, `p` the lift of `q`. -/
noncomputable def iterLineSum (k : ℕ) (q : ι → ZMod N) (μ : ι) : ℂ :=
  ∑ t ∈ range (L ^ k),
    ((AddChar.zmod (torusSize L N k) (iterMinimalLift L N k q μ) 1 : Circle) : ℂ) ^ t

omit [Fintype ι] [LinearOrder ι] in
/-- **The line symbols telescope**: `S^{(k+1)}_μ = S^{(k)}_μ v_{k μ}`, a geometric sum of `L^{k+1}`
terms split into `L^k` blocks of `L`. -/
theorem iterLineSum_succ (k : ℕ) (q : ι → ZMod N) (μ : ι) :
    iterLineSum L N (k + 1) q μ =
      iterLineSum L N k q μ * lineSymbol L (torusSize L N k) (iterMinimalLift L N k q) μ := by
  have hζ := zmod_minimalLift_one_pow (L := L) (N := torusSize L N k) (iterMinimalLift L N k q) μ
  rw [iterLineSum, iterLineSum, lineSymbol, ← hζ, geom_sum_pow_mul_geom_sum, ← pow_succ]
  congr 2
  rw [iterMinimalLift_succ]
  rfl

/-- **The symbol of `k` straight-line averages in closed form**: `L^{-dk} (∏_κ S_κ) S_μ`, with
`S_κ = iterLineSum k q κ`; it is the symbol of the straight-line average of side `L ^ k`. -/
theorem iterLineSymbol_eq (k : ℕ) (q : ι → ZMod N) (μ : ι) :
    iterLineSymbol L N k q μ = ((L : ℂ) ^ Fintype.card ι)⁻¹ ^ k *
      ((∏ κ, iterLineSum L N k q κ) * iterLineSum L N k q μ) := by
  induction k with
  | zero => simp [iterLineSymbol, iterLineSum]
  | succ k ih =>
    rw [iterLineSymbol_succ, ih, blockSymbol_eq_prod_lineSymbol]
    simp only [iterLineSum_succ, prod_mul_distrib]
    ring

omit [Fintype ι] [LinearOrder ι] in
/-- `L ^ k` fine steps make one coarse step. -/
theorem zmod_iterMinimalLift_one_pow (k : ℕ) (q : ι → ZMod N) (μ : ι) :
    ((AddChar.zmod (torusSize L N k) (iterMinimalLift L N k q μ) 1 : Circle) : ℂ) ^ (L ^ k) =
      ((AddChar.zmod N (q μ) 1 : Circle) : ℂ) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hT : ((torusSize L N k : ℕ) : ℝ) = (L : ℝ) ^ k * N := by rw [torusSize_eq]; push_cast; ring
  rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_one, iterMinimalLift]
  conv_rhs => rw [← ZMod.coe_valMinAbs (q μ)]
  rw [show ((L ^ k : ℕ) : ZMod (torusSize L N k)) = (((L ^ k : ℕ) : ℤ) : ZMod (torusSize L N k))
      by simp,
    show (1 : ZMod N) = ((1 : ℤ) : ZMod N) by simp, AddChar.zmod_intCast, AddChar.zmod_intCast]
  congr 2
  rw [hT]
  push_cast
  field_simp

omit [Fintype ι] [LinearOrder ι] in
/-- `(e^{2πi p_μ / L^k N} - 1) S_μ = e^{2πi q_μ / N} - 1`. -/
theorem sub_one_mul_iterLineSum (k : ℕ) (q : ι → ZMod N) (μ : ι) :
    (((AddChar.zmod (torusSize L N k) (iterMinimalLift L N k q μ) 1 : Circle) : ℂ) - 1) *
        iterLineSum L N k q μ = ((AddChar.zmod N (q μ) 1 : Circle) : ℂ) - 1 := by
  rw [iterLineSum, mul_comm, geom_sum_mul, zmod_iterMinimalLift_one_pow]

omit [Fintype ι] [LinearOrder ι] in
/-- **The symbol of the straight sum of `L ^ k` steps is bounded below**: `|S_μ| ≥ 2 L ^ k / π`. -/
theorem norm_iterLineSum_ge (k : ℕ) (q : ι → ZMod N) (μ : ι) :
    2 * (L : ℝ) ^ k / Real.pi ≤ ‖iterLineSum L N k q μ‖ := by
  have h := two_mul_div_pi_le_norm_sum_zmod (L := L ^ k) (M := torusSize L N k)
    ((q μ).valMinAbs) (by
      have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
      have hk : |((q μ).valMinAbs : ℝ)| ≤ N / 2 := by
        have := ZMod.natAbs_valMinAbs_le (q μ)
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        calc (((q μ).valMinAbs.natAbs : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by exact_mod_cast this
          _ ≤ N / 2 := Nat.cast_div_le
      rw [torusSize_eq]
      push_cast
      nlinarith [pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) k])
  rw [ZMod.sum_fin_zmod_eq_sum_range_pow] at h
  push_cast at h
  exact h

omit [Fintype ι] [LinearOrder ι] in
theorem iterLineSum_ne_zero (k : ℕ) (q : ι → ZMod N) (μ : ι) : iterLineSum L N k q μ ≠ 0 :=
  fun h ↦ by
    have h1 := norm_iterLineSum_ge (L := L) (N := N) k q μ
    have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    have h2 : 0 < 2 * (L : ℝ) ^ k / Real.pi := by positivity
    rw [h, norm_zero] at h1
    linarith

theorem iterLineSymbol_ne_zero (k : ℕ) (q : ι → ZMod N) (μ : ι) :
    iterLineSymbol L N k q μ ≠ 0 := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [iterLineSymbol_eq]
  refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hL))) (mul_ne_zero ?_ ?_)
  · exact prod_ne_zero_iff.2 fun κ _ ↦ iterLineSum_ne_zero k q κ
  · exact iterLineSum_ne_zero k q μ

/-! ### Plane-wave fields and the plane-wave extension -/

variable (L N) in
/-- **Plane-wave fields** on the torus of `k` blockings: the real part of
`∑_q c_{q μ} e_{p(q)}`, `p(q) = iterMinimalLift k q`. -/
noncomputable def planeWaveField (k : ℕ) (c : (ι → ZMod N) → ι → ℂ) :
    LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ := fun l ↦
  (∑ q, c q l.dir * torusChar (torusSize L N k) (iterMinimalLift L N k q) l.site).re

/-- One straight-line average of a plane-wave field. -/
theorem torusLineAverage_planeWaveField (k : ℕ) (c : (ι → ZMod N) → ι → ℂ) :
    torusLineAverage L (torusSize L N k) (planeWaveField L N (k + 1) c) =
      planeWaveField L N k fun q μ ↦ c q μ * (((L : ℂ) ^ Fintype.card ι)⁻¹ *
        (blockSymbol L (torusSize L N k) (iterMinimalLift L N k q) *
          lineSymbol L (torusSize L N k) (iterMinimalLift L N k q) μ)) := by
  have h : planeWaveField L N (k + 1) c =
      fun l : LatticeLink (ι → ZMod (L * torusSize L N k)) ι ↦ (∑ q, c q l.dir *
        torusChar (L * torusSize L N k) (minimalLift L (torusSize L N k)
          (iterMinimalLift L N k q)) l.site).re := by
    funext l
    simp only [planeWaveField, iterMinimalLift_succ]
    rfl
  rw [h, torusLineAverage_re_sum]
  rfl

/-- `k` block averages map gradients to gradients. -/
theorem exists_iterBlockAverage_gradient (k : ℕ) (χ : (ι → ZMod (torusSize L N k)) → ℝ) :
    ∃ Ψ, iterBlockAverage L N k (gradient (Pi.single · 1) χ) = gradient (Pi.single · 1) Ψ := by
  induction k with
  | zero => exact ⟨χ, rfl⟩
  | succ k ih =>
    obtain ⟨Ψ, hΨ⟩ := ih (χ ∘ torusBlockCenter L (torusSize L N k))
    refine ⟨Ψ, ?_⟩
    have h := torusBlockAverage_gradient (ι := ι) (L := L) (N := torusSize L N k) χ
    exact (congrArg (iterBlockAverage L N k) h).trans hΨ

/-- Every coarse gradient is the `k`-step block average of a fine gradient. -/
theorem exists_iterBlockAverage_gradient_eq (k : ℕ) (Ψ : (ι → ZMod N) → ℝ) :
    ∃ χ : (ι → ZMod (torusSize L N k)) → ℝ,
      iterBlockAverage L N k (gradient (Pi.single · 1) χ) = gradient (Pi.single · 1) Ψ := by
  induction k with
  | zero => exact ⟨Ψ, rfl⟩
  | succ k ih =>
    obtain ⟨χ, hχ⟩ := ih
    refine ⟨χ ∘ torusBlockIndex L (torusSize L N k), ?_⟩
    have h : χ ∘ torusBlockIndex L (torusSize L N k) ∘ torusBlockCenter L (torusSize L N k) = χ :=
      funext fun z ↦ by simp only [Function.comp_apply, torusBlockIndex_torusBlockCenter]
    have h' := torusBlockAverage_gradient (ι := ι) (L := L) (N := torusSize L N k)
      (χ ∘ torusBlockIndex L (torusSize L N k))
    rw [comp_assoc, h] at h'
    exact (congrArg (iterBlockAverage L N k) h').trans hχ

/-- **`k` block averages of a plane-wave field**: up to a coarse gradient, the coarse
plane-wave field with the coefficients multiplied by the symbol of `k` straight-line averages. -/
theorem exists_iterBlockAverage_planeWaveField (k : ℕ) (c : (ι → ZMod N) → ι → ℂ) :
    ∃ Ψ : (ι → ZMod N) → ℝ, iterBlockAverage L N k (planeWaveField L N k c) =
      (fun l ↦ (∑ q, c q l.dir * iterLineSymbol L N k q l.dir * torusChar N q l.site).re) -
        gradient (Pi.single · 1) Ψ := by
  induction k generalizing c with
  | zero =>
    refine ⟨0, ?_⟩
    ext l
    simp only [iterLineSymbol, range_zero, prod_empty, mul_one, map_zero, Pi.sub_apply,
      Pi.zero_apply, sub_zero]
    change planeWaveField L N 0 c l = _
    simp only [planeWaveField, torusChar_iterMinimalLift_zero]
  | succ k ih =>
    obtain ⟨Ψ₁, h₁⟩ := ih fun q μ ↦ c q μ * (((L : ℂ) ^ Fintype.card ι)⁻¹ *
        (blockSymbol L (torusSize L N k) (iterMinimalLift L N k q) *
          lineSymbol L (torusSize L N k) (iterMinimalLift L N k q) μ))
    obtain ⟨Ψ₂, h₂⟩ := exists_iterBlockAverage_gradient (L := L) (N := N) k
      (contourPotential L (torusSize L N k) (planeWaveField L N (k + 1) c))
    refine ⟨Ψ₁ + Ψ₂, ?_⟩
    have e₁ := torusBlockAverage_eq_torusLineAverage_sub_gradient (ι := ι) (L := L)
      (N := torusSize L N k) (planeWaveField L N (k + 1) c)
    change iterBlockAverage L N k (torusBlockAverage L (torusSize L N k)
      (planeWaveField L N (k + 1) c)) = _
    rw [e₁, map_sub, torusLineAverage_planeWaveField, h₁, h₂, map_add]
    have h : (fun l : LatticeLink (ι → ZMod N) ι ↦ (∑ q, c q l.dir *
        (((L : ℂ) ^ Fintype.card ι)⁻¹ *
          (blockSymbol L (torusSize L N k) (iterMinimalLift L N k q) *
            lineSymbol L (torusSize L N k) (iterMinimalLift L N k q) l.dir)) *
              iterLineSymbol L N k q l.dir * torusChar N q l.site).re) =
        fun l ↦ (∑ q, c q l.dir * iterLineSymbol L N (k + 1) q l.dir *
          torusChar N q l.site).re := by
      funext l
      congr 1
      refine sum_congr rfl fun q _ ↦ ?_
      rw [iterLineSymbol, iterLineSymbol, prod_range_succ]
      ring
    rw [h]
    abel

omit [NeZero L] in
/-- **The Fourier coefficients of the curl**:
`F̂_{μν}(q) = (e^{2πi q_μ / M} - 1) B̂_ν(q) - (e^{2πi q_ν / M} - 1) B̂_μ(q)`. -/
theorem fourierCoeff_curl {M : ℕ} [NeZero M] (B : LatticeLink (ι → ZMod M) ι → ℝ)
    (q : ι → ZMod M) {μ ν : ι} (h : μ < ν) :
    ∑ z, star (torusChar M q z) * (curl (Pi.single · 1) B ⟨z, μ, ν, h⟩ : ℂ) =
      (((AddChar.zmod M (q μ) 1 : Circle) : ℂ) - 1) *
          ∑ z, star (torusChar M q z) * (B ⟨z, ν⟩ : ℂ) -
        (((AddChar.zmod M (q ν) 1 : Circle) : ℂ) - 1) *
          ∑ z, star (torusChar M q z) * (B ⟨z, μ⟩ : ℂ) := by
  simp only [curl_apply, Complex.ofReal_sub, Complex.ofReal_add, mul_sub, mul_add,
    sum_sub_distrib, sum_add_distrib]
  rw [sum_star_torusChar_mul_add_single q (fun z ↦ (B ⟨z, ν⟩ : ℂ)) μ,
    sum_star_torusChar_mul_add_single q (fun z ↦ (B ⟨z, μ⟩ : ℂ)) ν]
  ring

/-- **The curl of a plane-wave field**. -/
theorem curl_planeWaveField (k : ℕ) (c : (ι → ZMod N) → ι → ℂ) (x : ι → ZMod (torusSize L N k))
    {μ ν : ι} (h : μ < ν) :
    curl (Pi.single · 1) (planeWaveField L N k c) ⟨x, μ, ν, h⟩ =
      (∑ q, (c q ν *
          (((AddChar.zmod (torusSize L N k) (iterMinimalLift L N k q μ) 1 : Circle) : ℂ) - 1) -
        c q μ *
          (((AddChar.zmod (torusSize L N k) (iterMinimalLift L N k q ν) 1 : Circle) : ℂ) - 1)) *
        torusChar (torusSize L N k) (iterMinimalLift L N k q) x).re := by
  rw [curl_apply]
  simp only [planeWaveField, ← Complex.add_re, ← Complex.sub_re, ← sum_add_distrib,
    ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun q _ ↦ ?_
  rw [torusChar_add_single, torusChar_add_single]
  ring

variable (L N) in
/-- **The plane-wave extension** of a coarse field `B` to the torus of `k` blockings: the
plane-wave field with the coefficients `B̂_μ(q) / (N ^ d σ_k(q, μ))`, `σ_k = iterLineSymbol k`. -/
noncomputable def planeWaveExtension (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    LatticeLink (ι → ZMod (torusSize L N k)) ι → ℝ :=
  planeWaveField L N k fun q μ ↦ (∑ z, star (torusChar N q z) * (B ⟨z, μ⟩ : ℂ)) /
    ((N : ℂ) ^ Fintype.card ι * iterLineSymbol L N k q μ)

/-- **`k` block averages of the plane-wave extension** give back `B` up to a coarse
gradient. -/
theorem exists_iterBlockAverage_planeWaveExtension (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    ∃ Ψ : (ι → ZMod N) → ℝ, iterBlockAverage L N k (planeWaveExtension L N k B) =
      B - gradient (Pi.single · 1) Ψ := by
  obtain ⟨Ψ, hΨ⟩ := exists_iterBlockAverage_planeWaveField (L := L) (N := N) k
    fun q μ ↦ (∑ z, star (torusChar N q z) * (B ⟨z, μ⟩ : ℂ)) /
      ((N : ℂ) ^ Fintype.card ι * iterLineSymbol L N k q μ)
  refine ⟨Ψ, ?_⟩
  rw [planeWaveExtension, hΨ]
  congr 1
  funext ⟨z, μ⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [← Complex.ofReal_re (B ⟨z, μ⟩)]
  congr 1
  calc _ = ∑ q, ((N : ℂ) ^ Fintype.card ι)⁻¹ *
        ((∑ y, star (torusChar N q y) * (B ⟨y, μ⟩ : ℂ)) * torusChar N q z) :=
        sum_congr rfl fun q _ ↦ by
          have := iterLineSymbol_ne_zero (L := L) (N := N) k q μ
          field_simp
    _ = (B ⟨z, μ⟩ : ℂ) := by
        rw [← mul_sum, sum_fourierCoeff_mul_torusChar (fun y ↦ (B ⟨y, μ⟩ : ℂ)) z]
        field_simp

/-- **The curl coefficients of the plane-wave extension**:
`L ^ (d k) F̂_{μν}(q) / (N ^ d P S_μ S_ν)`, `F = curl B`, `S_κ = iterLineSum k q κ`,
`P = ∏_κ S_κ`. -/
theorem planeWaveExtension_curl_coeff (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ)
    (q : ι → ZMod N) {μ ν : ι} (h : μ < ν) :
    (∑ z, star (torusChar N q z) * (B ⟨z, ν⟩ : ℂ)) /
          ((N : ℂ) ^ Fintype.card ι * iterLineSymbol L N k q ν) *
        (((AddChar.zmod (torusSize L N k) (iterMinimalLift L N k q μ) 1 : Circle) : ℂ) - 1) -
      (∑ z, star (torusChar N q z) * (B ⟨z, μ⟩ : ℂ)) /
          ((N : ℂ) ^ Fintype.card ι * iterLineSymbol L N k q μ) *
        (((AddChar.zmod (torusSize L N k) (iterMinimalLift L N k q ν) 1 : Circle) : ℂ) - 1) =
      ((L : ℂ) ^ Fintype.card ι) ^ k *
          (∑ z, star (torusChar N q z) * (curl (Pi.single · 1) B ⟨z, μ, ν, h⟩ : ℂ)) /
        ((N : ℂ) ^ Fintype.card ι *
          ((∏ κ, iterLineSum L N k q κ) * (iterLineSum L N k q μ * iterLineSum L N k q ν))) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hP : ∏ κ, iterLineSum L N k q κ ≠ 0 :=
    prod_ne_zero_iff.2 fun κ _ ↦ iterLineSum_ne_zero k q κ
  have hμ := iterLineSum_ne_zero (L := L) (N := N) k q μ
  have hν := iterLineSum_ne_zero (L := L) (N := N) k q ν
  have hΛ : ((L : ℂ) ^ Fintype.card ι) ^ k ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hL)
  rw [iterLineSymbol_eq, iterLineSymbol_eq, inv_pow, fourierCoeff_curl,
    ← sub_one_mul_iterLineSum (L := L) (N := N) k q μ,
    ← sub_one_mul_iterLineSum (L := L) (N := N) k q ν]
  generalize ((L : ℂ) ^ Fintype.card ι) ^ k = Λ at hΛ ⊢
  field_simp

/-- **The curl of the plane-wave extension is bounded by the coarse curl, uniformly in
`k`**: `L ^ (4 k) ‖curl A‖² ≤ (π / 2) ^ (2 d + 4) L ^ (d k) ‖curl B‖²`. -/
theorem pow_mul_sum_sq_curl_planeWaveExtension_le (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    (L : ℝ) ^ (4 * k) * ∑ p, curl (Pi.single · 1) (planeWaveExtension L N k B) p ^ 2 ≤
      (Real.pi / 2) ^ (2 * Fintype.card ι + 4) * (L : ℝ) ^ (Fintype.card ι * k) *
        ∑ p, curl (Pi.single · 1) B p ^ 2 := by
  rw [sum_latticePlaquette_eq, sum_latticePlaquette_eq, mul_sum, mul_sum]
  refine sum_le_sum fun r _ ↦ ?_
  obtain ⟨⟨μ, ν⟩, h⟩ := r
  simp only [planeWaveExtension, curl_planeWaveField _ _ _ h,
    planeWaveExtension_curl_coeff _ _ _ h]
  set d := Fintype.card ι
  set F : (ι → ZMod N) → ℂ := fun z ↦ (curl (Pi.single · 1) B ⟨z, μ, ν, h⟩ : ℂ) with hF
  set g : (ι → ZMod N) → ℂ := fun q ↦ ((L : ℂ) ^ d) ^ k * (∑ z, star (torusChar N q z) * F z) /
    ((N : ℂ) ^ d * ((∏ κ, iterLineSum L N k q κ) *
      (iterLineSum L N k q μ * iterLineSum L N k q ν))) with hg
  have hLpos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hNpos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hpi := Real.pi_pos
  set Lk : ℝ := (L : ℝ) ^ k with hLk
  have hLk0 : 0 < Lk := by positivity
  set K : ℝ := Lk ^ d / ((N : ℝ) ^ d * (2 * Lk / Real.pi) ^ (d + 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  -- each coefficient is bounded by `K` times the coarse coefficient
  have hgq : ∀ q, ‖g q‖ ≤ K * ‖∑ z, star (torusChar N q z) * F z‖ := fun q ↦ by
    have h0 : (0 : ℝ) ≤ 2 * Lk / Real.pi := by positivity
    have hP : (2 * Lk / Real.pi) ^ d ≤ ∏ κ, ‖iterLineSum L N k q κ‖ := by
      have hc : ∏ _κ : ι, (2 * Lk / Real.pi) = (2 * Lk / Real.pi) ^ d := by
        rw [prod_const, card_univ]
      rw [← hc]
      exact prod_le_prod₀ (fun _ _ ↦ h0) fun κ _ ↦ norm_iterLineSum_ge k q κ
    have hden : (2 * Lk / Real.pi) ^ (d + 2) ≤
        (∏ κ, ‖iterLineSum L N k q κ‖) *
          (‖iterLineSum L N k q μ‖ * ‖iterLineSum L N k q ν‖) := by
      rw [pow_add, pow_two]
      gcongr
      · exact norm_iterLineSum_ge k q μ
      · exact norm_iterLineSum_ge k q ν
    have hne : 0 < (N : ℝ) ^ d * ((∏ κ, ‖iterLineSum L N k q κ‖) *
        (‖iterLineSum L N k q μ‖ * ‖iterLineSum L N k q ν‖)) := by
      have hμ' := norm_pos_iff.2 (iterLineSum_ne_zero (L := L) (N := N) k q μ)
      have hν' := norm_pos_iff.2 (iterLineSum_ne_zero (L := L) (N := N) k q ν)
      have hP' : 0 < ∏ κ, ‖iterLineSum L N k q κ‖ :=
        prod_pos fun κ _ ↦ norm_pos_iff.2 (iterLineSum_ne_zero k q κ)
      exact mul_pos (pow_pos hNpos d) (mul_pos hP' (mul_pos hμ' hν'))
    simp only [g, norm_div, norm_mul, norm_pow, Complex.norm_natCast, norm_prod]
    rw [hK, div_mul_eq_mul_div, div_le_div_iff₀ hne (by positivity), ← pow_mul, mul_comm d k,
      pow_mul]
    gcongr
  have hre : ∀ w : ℂ, w.re ^ 2 ≤ ‖w‖ ^ 2 := fun w ↦ by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm w) 2
  have hPars := sum_norm_sq_sum_mul_torusChar (M := torusSize L N k) univ (iterMinimalLift L N k)
    ((iterMinimalLift_injective k).injOn) g
  have hPars' := sum_norm_sq_fourierCoeff (M := N) F
  have hFre : ∑ z, ‖F z‖ ^ 2 = ∑ z, curl (Pi.single · 1) B ⟨z, μ, ν, h⟩ ^ 2 :=
    sum_congr rfl fun z _ ↦ by simp only [F, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hT : ((torusSize L N k : ℕ) : ℝ) = Lk * N := by rw [torusSize_eq]; push_cast; rfl
  calc (L : ℝ) ^ (4 * k) *
        ∑ x, (∑ q, g q * torusChar (torusSize L N k) (iterMinimalLift L N k q) x).re ^ 2
      ≤ (L : ℝ) ^ (4 * k) *
          ∑ x, ‖∑ q, g q * torusChar (torusSize L N k) (iterMinimalLift L N k q) x‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ hre _) (by positivity)
    _ = (L : ℝ) ^ (4 * k) * (((torusSize L N k : ℕ) : ℝ) ^ d * ∑ q, ‖g q‖ ^ 2) := by rw [hPars]
    _ ≤ (L : ℝ) ^ (4 * k) * (((torusSize L N k : ℕ) : ℝ) ^ d *
          ∑ q, K ^ 2 * ‖∑ z, star (torusChar N q z) * F z‖ ^ 2) := by
        gcongr with q
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgq q) 2
    _ = (L : ℝ) ^ (4 * k) * (((torusSize L N k : ℕ) : ℝ) ^ d * K ^ 2 * (N : ℝ) ^ d) *
          ∑ z, curl (Pi.single · 1) B ⟨z, μ, ν, h⟩ ^ 2 := by
        rw [← mul_sum, hPars', hFre]
        ring
    _ = (Real.pi / 2) ^ (2 * d + 4) * (L : ℝ) ^ (d * k) *
          ∑ z, curl (Pi.single · 1) B ⟨z, μ, ν, h⟩ ^ 2 := by
        congr 1
        have hu : (0 : ℝ) < 2 * Lk / Real.pi := by positivity
        have hpu : Real.pi / 2 = Lk / (2 * Lk / Real.pi) := by field_simp
        rw [hT, hK, hpu, mul_comm 4 k, pow_mul, mul_comm d k, pow_mul, ← hLk]
        generalize 2 * Lk / Real.pi = u at hu ⊢
        have hu' : u ≠ 0 := hu.ne'
        have hL' : Lk ≠ 0 := hLk0.ne'
        have hN' : (N : ℝ) ≠ 0 := hNpos.ne'
        rw [div_pow, div_pow, mul_pow, mul_pow, show u ^ (2 * d + 4) = (u ^ (d + 2)) ^ 2 by ring]
        have hU : u ^ (d + 2) ≠ 0 := pow_ne_zero _ hu'
        generalize u ^ (d + 2) = U at hU ⊢
        field_simp
        ring

end PlaneWave

/-! ### The upper bound of the effective Maxwell form -/

/-- **A fine field with `k`-step block average `B` and small curl**: the plane-wave
extension corrected by a gauge transformation has `iterBlockAverage k A = B` and
`L ^ (4 k) ‖curl A‖² ≤ (π / 2) ^ (2 d + 4) L ^ (d k) ‖curl B‖²`. -/
theorem exists_iterBlockAverage_eq_pow_mul_sum_sq_curl_le (k : ℕ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    ∃ A, iterBlockAverage L N k A = B ∧
      (L : ℝ) ^ (4 * k) * ∑ p, curl (Pi.single · 1) A p ^ 2 ≤
        (Real.pi / 2) ^ (2 * Fintype.card ι + 4) * (L : ℝ) ^ (Fintype.card ι * k) *
          ∑ p, curl (Pi.single · 1) B p ^ 2 := by
  obtain ⟨Ψ, hΨ⟩ := exists_iterBlockAverage_planeWaveExtension (L := L) k B
  obtain ⟨χ, hχ⟩ := exists_iterBlockAverage_gradient_eq (L := L) (N := N) k Ψ
  refine ⟨planeWaveExtension L N k B + gradient (Pi.single · 1) χ, ?_, ?_⟩
  · rw [map_add, hΨ, hχ, sub_add_cancel]
  · rw [map_add, curl_gradient, add_zero]
    exact pow_mul_sum_sq_curl_planeWaveExtension_le k B

/-- The case `k = 1`: a fine field with block average `B` and
`L ^ 4 ‖curl A‖² ≤ (π / 2) ^ (2 d + 4) L ^ d ‖curl B‖²`. -/
theorem exists_torusBlockAverage_eq_pow_mul_sum_sq_curl_le
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    ∃ A : LatticeLink (ι → ZMod (L * N)) ι → ℝ, torusBlockAverage L N A = B ∧
      (L : ℝ) ^ 4 * ∑ p, curl (Pi.single · 1) A p ^ 2 ≤
        (Real.pi / 2) ^ (2 * Fintype.card ι + 4) * (L : ℝ) ^ Fintype.card ι *
          ∑ p, curl (Pi.single · 1) B p ^ 2 := by
  obtain ⟨A, hQ, hA⟩ := exists_iterBlockAverage_eq_pow_mul_sum_sq_curl_le (L := L) 1 B
  rw [mul_one, mul_one] at hA
  exact ⟨A, hQ, hA⟩

/-- **The upper bound of the effective Maxwell form after `k` steps** (CMP 95 (1.67),
second inequality):
`L ^ (4 k) ‖iterBlockForm k (curl) B‖² ≤ (π / 2) ^ (2 d + 4) L ^ (d k) ‖curl B‖²`, i.e.
`⟨B, 𝒜_k B⟩ ≤ (π / 2) ^ (2 d + 4) ⟨∂₁ B, ∂₁ B⟩` on the lattice of spacing `L ^ (-k)`, uniformly
in `k`, `L` and `N`. -/
theorem pow_mul_iterBlockForm_le_pow_mul_dotProduct_curlMatrix (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (k : ℕ) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    (L : ℝ) ^ (4 * k) * ((iterBlockForm L N o k (curlMatrix ι (torusSize L N k)) *ᵥ B) ⬝ᵥ
        (iterBlockForm L N o k (curlMatrix ι (torusSize L N k)) *ᵥ B)) ≤
      (Real.pi / 2) ^ (2 * Fintype.card ι + 4) * (L : ℝ) ^ (Fintype.card ι * k) *
        ((curlMatrix ι N *ᵥ B) ⬝ᵥ (curlMatrix ι N *ᵥ B)) := by
  obtain ⟨A, hQ, hA⟩ := exists_iterBlockAverage_eq_pow_mul_sum_sq_curl_le (L := L) k B
  have hle := (isLeast_iterBlockForm (L := L) (N := N) ho ho' k
    (curl_eq_zero_of_curlMatrix_mulVec_eq_zero (M := torusSize L N k))
    (curlMatrix_mulVec_gradient (M := torusSize L N k)) B).2 ⟨_, hQ, rfl⟩
  dsimp only at hle
  rw [dotProduct_curlMatrix_mulVec_self] at hle
  rw [dotProduct_curlMatrix_mulVec_self]
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hA

/-- **The upper bound of the effective Maxwell form** (CMP 95 (1.67), second inequality,
one step): `L ^ 4 ‖blockForm (curl) B‖² ≤ (π / 2) ^ (2 d + 4) L ^ d ‖curl B‖²`. -/
theorem pow_mul_blockForm_le_mul_dotProduct_curlMatrix (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    (L : ℝ) ^ 4 * ((blockForm L N o (curlMatrix ι (L * N)) *ᵥ B) ⬝ᵥ
        (blockForm L N o (curlMatrix ι (L * N)) *ᵥ B)) ≤
      (Real.pi / 2) ^ (2 * Fintype.card ι + 4) * (L : ℝ) ^ Fintype.card ι *
        ((curlMatrix ι N *ᵥ B) ⬝ᵥ (curlMatrix ι N *ᵥ B)) := by
  obtain ⟨A, hQ, hA⟩ := exists_torusBlockAverage_eq_pow_mul_sum_sq_curl_le (L := L) B
  have hle := (isLeast_blockForm_of_gradient (L := L) (N := N) ho ho'
    (curl_eq_zero_of_curlMatrix_mulVec_eq_zero (M := L * N))
    (curlMatrix_mulVec_gradient (M := L * N)) B).2 ⟨_, hQ, rfl⟩
  dsimp only at hle
  rw [dotProduct_curlMatrix_mulVec_self] at hle
  rw [dotProduct_curlMatrix_mulVec_self]
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hA

/-! ### The block-averaged Landau-gauge propagator -/

omit [NeZero N] in
/-- The curl is bounded by the field: `‖curl B‖² ≤ 16 d ‖B‖²`. -/
theorem sum_sq_curl_le {M : ℕ} [NeZero M] (B : LatticeLink (ι → ZMod M) ι → ℝ) :
    ∑ p, curl (Pi.single · 1) B p ^ 2 ≤ 16 * Fintype.card ι * ∑ l, B l ^ 2 := by
  set S : ι → ℝ := fun κ ↦ ∑ x, B ⟨x, κ⟩ ^ 2
  have hS : ∑ l, B l ^ 2 = ∑ κ, S κ := by
    rw [← LatticeLink.equivProd.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
    rfl
  have htr : ∀ (κ : ι) (e : ι → ZMod M), ∑ x, B ⟨x + e, κ⟩ ^ 2 = S κ := fun κ e ↦
    Equiv.sum_comp (Equiv.addRight e) (fun x ↦ B ⟨x, κ⟩ ^ 2)
  have hpt : ∀ a b c d : ℝ, (a + b - c - d) ^ 2 ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :=
    fun a b c d ↦ by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (a + d), sq_nonneg (b + c),
        sq_nonneg (b + d), sq_nonneg (c - d)]
  have hpair : ∀ (μ ν : ι) (h : μ < ν),
      ∑ x, curl (Pi.single · 1) B ⟨x, μ, ν, h⟩ ^ 2 ≤ 8 * (S μ + S ν) := fun μ ν h ↦ by
    calc ∑ x, curl (Pi.single · 1) B ⟨x, μ, ν, h⟩ ^ 2
        ≤ ∑ x, 4 * (B ⟨x, μ⟩ ^ 2 + B ⟨x + Pi.single μ 1, ν⟩ ^ 2 +
            B ⟨x + Pi.single ν 1, μ⟩ ^ 2 + B ⟨x, ν⟩ ^ 2) :=
          sum_le_sum fun x _ ↦ by rw [curl_apply]; exact hpt _ _ _ _
      _ = 8 * (S μ + S ν) := by
          rw [← mul_sum]
          simp only [sum_add_distrib, htr]
          ring
  have hS0 : ∀ κ, 0 ≤ S κ := fun κ ↦ sum_nonneg fun x _ ↦ sq_nonneg _
  rw [sum_latticePlaquette_eq, hS]
  calc ∑ q : {q : ι × ι // q.1 < q.2}, ∑ x, curl (Pi.single · 1) B ⟨x, q.1.1, q.1.2, q.2⟩ ^ 2
      ≤ ∑ q : {q : ι × ι // q.1 < q.2}, 8 * (S q.1.1 + S q.1.2) :=
        sum_le_sum fun q _ ↦ hpair _ _ q.2
    _ = ∑ q ∈ univ.filter (fun q : ι × ι ↦ q.1 < q.2), 8 * (S q.1 + S q.2) :=
        (sum_subtype _ (fun q ↦ by simp) (fun q : ι × ι ↦ 8 * (S q.1 + S q.2))).symm
    _ ≤ ∑ q : ι × ι, 8 * (S q.1 + S q.2) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ ↦ by
          have := hS0 q.1
          have := hS0 q.2
          positivity
    _ = 16 * Fintype.card ι * ∑ κ, S κ := by
        rw [Fintype.sum_prod_type]
        simp only [mul_add, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
        ring

/-- **The block-averaged Landau-gauge propagator is bounded below**: for `a > 0`,
`L ^ 4 ‖B‖² ≤ (a L ^ 4 + 16 d (π / 2) ^ (2 d + 4) L ^ d) ⟨B, Q G Q* B⟩`, `G = 𝒜_a⁻¹`. In `d = 4`,
`Q G Q* ≥ (a + 64 (π / 2) ^ 12)⁻¹`, uniformly in `L` and `N`. -/
theorem pow_mul_dotProduct_le_mul_dotProduct_landau {a : ℝ} (ha : 0 < a)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    (L : ℝ) ^ 4 * (B ⬝ᵥ B) ≤
      (a * L ^ 4 + 16 * Fintype.card ι * (Real.pi / 2) ^ (2 * Fintype.card ι + 4) *
          L ^ Fintype.card ι) *
        (B ⬝ᵥ ((blockAverageMatrix ι L N * (landauForm ι L N a)⁻¹ *
          (blockAverageMatrix ι L N)ᵀ) *ᵥ B)) := by
  set S := blockAverageMatrix ι L N * (landauForm ι L N a)⁻¹ * (blockAverageMatrix ι L N)ᵀ
  have hS : S.PosDef :=
    (posDef_landauForm (ι := ι) (L := L) (N := N) ha).inv.mul_mul_transpose_same
      injective_vecMul_blockAverageMatrix
  set C : ℝ := (Real.pi / 2) ^ (2 * Fintype.card ι + 4)
  set Λ : ℝ := a * L ^ 4 + 16 * Fintype.card ι * C * L ^ Fintype.card ι
  have hLpos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hP : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
  have hΛ : 0 < Λ := by positivity
  -- the effective form is bounded above: `L ^ 4 ⟨v, S⁻¹ v⟩ ≤ Λ ‖v‖²`
  have hK : ∀ v : LatticeLink (ι → ZMod N) ι → ℝ, (L : ℝ) ^ 4 * (v ⬝ᵥ (S⁻¹ *ᵥ v)) ≤ Λ * (v ⬝ᵥ v) :=
    fun v ↦ by
      obtain ⟨A, hQ, hA⟩ := exists_torusBlockAverage_eq_pow_mul_sum_sq_curl_le (L := L) v
      have hle := (isLeast_landau (ι := ι) (L := L) (N := N) ha v).2 ⟨A, hQ, rfl⟩
      dsimp only at hle
      rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        at hle
      have hcurl : curl (Pi.single · 1) A ⬝ᵥ curl (Pi.single · 1) A =
          ∑ p, curl (Pi.single · 1) A p ^ 2 := sum_congr rfl fun p _ ↦ (sq _).symm
      have hvv : ∑ l, v l ^ 2 = v ⬝ᵥ v := sum_congr rfl fun l _ ↦ sq _
      have h16 := sum_sq_curl_le v
      rw [hvv] at h16
      rw [hcurl] at hle
      have hC : 0 ≤ C := by positivity
      have hLd : (0 : ℝ) ≤ (L : ℝ) ^ Fintype.card ι := by positivity
      have h1 : (L : ℝ) ^ 4 * (v ⬝ᵥ (S⁻¹ *ᵥ v) - a * (v ⬝ᵥ v)) ≤
          C * (L : ℝ) ^ Fintype.card ι * ∑ p, curl (Pi.single · 1) v p ^ 2 :=
        (mul_le_mul_of_nonneg_left hle hP.le).trans hA
      have h2 := mul_le_mul_of_nonneg_left h16 (mul_nonneg hC hLd)
      simp only [Λ]
      nlinarith
  have h := mul_re_dotProduct_le_mul_re_dotProduct_inv_mulVec hS.inv.isHermitian
    hS.inv.posSemidef.dotProduct_mulVec_nonneg hS.inv.isUnit hP hΛ (fun v ↦ by simpa using hK v) B
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det S).1 hS.isUnit)] at h
  simpa using h

/-- **The block-averaged propagator in axial gauge is bounded below**: with `D = curl ∘ E`,
`T = Q ∘ E` (`E` the extension by zero from the links off the axial trees) and
`S = T (Dᵀ D + Tᵀ T)⁻¹ Tᵀ`, `L ^ 4 ‖B‖² ≤ (L ^ 4 + 16 d (π / 2) ^ (2 d + 4) L ^ d) ⟨B, S B⟩`.
`S⁻¹ - 1` is the effective form (`effectiveForm`), bounded above by the upper bound of CMP 95
(1.67). In `d = 4`, `S ≥ (1 + 64 (π / 2) ^ 12)⁻¹`, uniformly in `L` and `N`. -/
theorem pow_mul_dotProduct_le_mul_dotProduct_axial (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    (L : ℝ) ^ 4 * (B ⬝ᵥ B) ≤
      ((L : ℝ) ^ 4 + 16 * Fintype.card ι * (Real.pi / 2) ^ (2 * Fintype.card ι + 4) *
          L ^ Fintype.card ι) *
        (B ⬝ᵥ ((axialBlockAverage L N o *
          ((curlMatrix ι (L * N) * axialExtendMatrix L N o)ᵀ *
              (curlMatrix ι (L * N) * axialExtendMatrix L N o) +
            (axialBlockAverage L N o)ᵀ * axialBlockAverage L N o)⁻¹ *
          (axialBlockAverage L N o)ᵀ) *ᵥ B)) := by
  set D := curlMatrix ι (L * N) * axialExtendMatrix L N o
  set T := axialBlockAverage L N o
  have hD := curl_eq_zero_of_curlMatrix_mulVec_eq_zero (ι := ι) (M := L * N)
  have hM : (Dᵀ * D + Tᵀ * T).PosDef :=
    posDef_transpose_mul_add_transpose_mul (axial_nondegenerate ho ho' hD)
  set S := T * (Dᵀ * D + Tᵀ * T)⁻¹ * Tᵀ
  have hS : S.PosDef := hM.inv.mul_mul_transpose_same injective_vecMul_axialBlockAverage
  set C : ℝ := (Real.pi / 2) ^ (2 * Fintype.card ι + 4)
  set Λ : ℝ := L ^ 4 + 16 * Fintype.card ι * C * L ^ Fintype.card ι
  have hLpos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hP : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
  have hΛ : 0 < Λ := by positivity
  have hK : ∀ v : LatticeLink (ι → ZMod N) ι → ℝ, (L : ℝ) ^ 4 * (v ⬝ᵥ (S⁻¹ *ᵥ v)) ≤ Λ * (v ⬝ᵥ v) :=
    fun v ↦ by
      have he := dotProduct_mulVec_effectiveForm_eq (L := L) (N := N) ho ho' hD v
      rw [effectiveForm, sub_mulVec, one_mulVec, dotProduct_sub] at he
      have hup := pow_mul_blockForm_le_mul_dotProduct_curlMatrix (L := L) ho ho' v
      have h16 := sum_sq_curl_le v
      have hvv : ∑ l, v l ^ 2 = v ⬝ᵥ v := sum_congr rfl fun l _ ↦ sq _
      rw [hvv, ← dotProduct_curlMatrix_mulVec_self] at h16
      have hC : 0 ≤ C := by positivity
      have hLd : (0 : ℝ) ≤ (L : ℝ) ^ Fintype.card ι := by positivity
      have h2 := mul_le_mul_of_nonneg_left h16 (mul_nonneg hC hLd)
      simp only [Λ]
      nlinarith
  have h := mul_re_dotProduct_le_mul_re_dotProduct_inv_mulVec hS.inv.isHermitian
    hS.inv.posSemidef.dotProduct_mulVec_nonneg hS.inv.isUnit hP hΛ (fun v ↦ by simpa using hK v) B
  rw [nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det S).1 hS.isUnit)] at h
  simpa using h

/-- **The `k`-step block-averaged propagator is bounded below**: with `𝒜_k = Kᵀ K`,
`K = iterBlockForm k (curl)` (the effective form after `k` steps, `isLeast_iterBlockForm`) and
`a > 0`, `L ^ (4 k) ‖B‖² ≤ (a L ^ (4 k) + 16 d (π / 2) ^ (2 d + 4) L ^ (d k)) ⟨B, (𝒜_k + a)⁻¹ B⟩`.
For `k = 1`, `inv_sub_smul_eq_effectiveForm` identifies `(Q G Q*)⁻¹ - a` in Landau gauge with the
axial effective form, whose quadratic form is `‖K B‖²`. In `d = 4` the bound reads
`(𝒜_k + a)⁻¹ ≥ (a + 64 (π / 2) ^ 12)⁻¹`, uniformly in `k`, `L` and `N`. -/
theorem pow_mul_dotProduct_le_mul_dotProduct_inv_iterBlockForm (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (k : ℕ) {a : ℝ} (ha : 0 < a) (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    (L : ℝ) ^ (4 * k) * (B ⬝ᵥ B) ≤
      (a * (L : ℝ) ^ (4 * k) + 16 * Fintype.card ι * (Real.pi / 2) ^ (2 * Fintype.card ι + 4) *
          (L : ℝ) ^ (Fintype.card ι * k)) *
        (B ⬝ᵥ (((iterBlockForm L N o k (curlMatrix ι (torusSize L N k)))ᵀ *
          iterBlockForm L N o k (curlMatrix ι (torusSize L N k)) + a • 1)⁻¹ *ᵥ B)) := by
  set K := iterBlockForm L N o k (curlMatrix ι (torusSize L N k))
  set Mk := Kᵀ * K + a • (1 : Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod N) ι) ℝ)
  set C : ℝ := (Real.pi / 2) ^ (2 * Fintype.card ι + 4)
  set Λ : ℝ := a * (L : ℝ) ^ (4 * k) + 16 * Fintype.card ι * C * (L : ℝ) ^ (Fintype.card ι * k)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hP : (0 : ℝ) < (L : ℝ) ^ (4 * k) := by positivity
  have hΛ : 0 < Λ := by positivity
  have hform : ∀ v, v ⬝ᵥ (Mk *ᵥ v) = (K *ᵥ v) ⬝ᵥ (K *ᵥ v) + a * (v ⬝ᵥ v) := fun v ↦ by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hK0 : ∀ v, 0 ≤ (K *ᵥ v) ⬝ᵥ (K *ᵥ v) := fun v ↦ by
    simpa using dotProduct_star_self_nonneg (K *ᵥ v)
  have hv0 : ∀ v : LatticeLink (ι → ZMod N) ι → ℝ, 0 ≤ v ⬝ᵥ v := fun v ↦ by
    simpa using dotProduct_star_self_nonneg v
  have hH : Mk.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_mul,
      transpose_transpose, transpose_smul, transpose_one]
  have hpos : ∀ v, 0 ≤ RCLike.re (star v ⬝ᵥ (Mk *ᵥ v)) := fun v ↦ by
    simp only [star_trivial, RCLike.re_to_real, hform]
    have := hK0 v
    have := hv0 v
    positivity
  have hU : IsUnit Mk := isUnit_of_mul_re_dotProduct_le ha fun v ↦ by
    simp only [star_trivial, RCLike.re_to_real, hform]
    linarith [hK0 v]
  have hle : ∀ v, (L : ℝ) ^ (4 * k) * RCLike.re (star v ⬝ᵥ (Mk *ᵥ v)) ≤
      Λ * RCLike.re (star v ⬝ᵥ v) := fun v ↦ by
    simp only [star_trivial, RCLike.re_to_real, hform]
    have hup := pow_mul_iterBlockForm_le_pow_mul_dotProduct_curlMatrix (L := L) ho ho' k v
    have h16 := sum_sq_curl_le v
    have hvv : ∑ l, v l ^ 2 = v ⬝ᵥ v := sum_congr rfl fun l _ ↦ sq _
    rw [hvv, ← dotProduct_curlMatrix_mulVec_self] at h16
    have hC : 0 ≤ C := by positivity
    have hLd : (0 : ℝ) ≤ (L : ℝ) ^ (Fintype.card ι * k) := by positivity
    have h2 := mul_le_mul_of_nonneg_left h16 (mul_nonneg hC hLd)
    simp only [Λ]
    nlinarith
  have h := mul_re_dotProduct_le_mul_re_dotProduct_inv_mulVec hH hpos hU hP hΛ hle B
  simpa using h

end LatticeGauge.Abelian
