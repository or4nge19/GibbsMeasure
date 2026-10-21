/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Torus
public import GibbsMeasure.Model.LatticeGauge.LocalGreen

/-!
# The block average in momentum space and the block-averaged Green's function

Let the fine torus `(ℤ/LN)^ι` (`d = #ι` directions, unit spacing) be divided into the blocks of
side `L` of `torusBlockIndex`, the sites of the coarse torus `(ℤ/N)^ι`. A field `ψ` on the coarse
torus lifts to the fine torus as the function constant on the blocks, `Q'* ψ (x) = ψ(⌊x / L⌋)`
(`blockLift`). In momentum space (`ZMod.torusChar`), the coarse momentum `q` lifts to the fine
momentum `q` read in `(-N/2, N/2]` (`minimalLift`), and

* `torusChar_minimalLift_torusBlockSite`: on the site `L y + i` the fine character factorizes into
  the coarse character at `y` and the fine character at the position `i`;
* `fourierCoeff_blockLift`: the Fourier coefficient of `Q'* ψ` at `minimalLift q` is the conjugate
  block symbol `blockSymbol q = ∑_{i ∈ box} e_q(i)` times the coarse coefficient of `ψ` at `q`;
* `norm_blockSymbol_ge`: `|blockSymbol q| ≥ (2 L / π) ^ d`, because the box sums are geometric
  sums `|∑_{t < L} e^{i t θ}| = |sin (L θ / 2)| / |sin (θ / 2)|` with `|L θ| ≤ π`;
* `sq_mul_sum_norm_zmod_minimalLift_sub_one_sq_le`: the lattice Laplacian at `minimalLift q`,
  times `L ^ 2`, is at most `d π ^ 2`.

## Main results

Let `B` be a Hermitian invertible matrix on the fine torus with nonnegative quadratic form bounded
by that of `L ^ 2 (-Δ) + a`, `a > 0`, i.e.
`Re ⟨χ, B χ⟩ ≤ L ^ 2 ∑_x ∑_μ |χ(x + e μ) - χ(x)| ^ 2 + a ∑ |χ| ^ 2` (for instance
`L ^ 2 (-Δ) + a P`, `P` the block average). Then, with `c = (2 / π) ^ (2 d) / (d π ^ 2 + a)`:

* `mul_sum_norm_sq_le_re_star_dotProduct_inv_mulVec_blockLift`:
  `L ^ d c ‖ψ‖² ≤ Re ⟨Q'* ψ, B⁻¹ Q'* ψ⟩`. On the lattice of spacing `1 / L` (fine norms
  `L ^ (-d) ∑`) this is `Q' B⁻¹ Q'* ≥ c`, uniformly in `L` and `N`.
* `mul_sq_sum_norm_sq_le_re_star_dotProduct_inv_mulVec_blockLift`:
  `L ^ d c ^ 2 ‖ψ‖² ≤ ‖B⁻¹ Q'* ψ‖²`, i.e. `Q' B⁻² Q'* ≥ c ^ 2` on the lattice of spacing
  `1 / L`.

The proof is the variational principle `2 Re ⟨χ, f⟩ - Re ⟨χ, B χ⟩ ≤ Re ⟨f, B⁻¹ f⟩`
(`Matrix.two_mul_re_dotProduct_sub_le_re_dotProduct_inv_mulVec`) with the test function
`χ = ∑_q c_q e_{minimalLift q}`, `c_q` the optimal coefficient of each plane wave; the plane waves
are orthogonal and diagonalize the lattice differences, and Parseval on the coarse torus gives
`‖ψ‖`.

## Conventions

`Q'` here is the block mean, whose adjoint for the fine norm `L ^ (-d) ∑` is the lift
`blockLift`, as in CMP 95 (1.20). The abelian block average of
`GibbsMeasure.Model.LatticeGauge.Abelian.BlockAverage` (the double-contour average of the
carrier) intertwines the gradients with the restriction to the block centres instead
(`LatticeGauge.Abelian.torusBlockAverage_gradient`); the bounds here are statements about `B⁻¹`
on the fields constant on the blocks, for every `B` with the stated form bounds, and do not
involve the gauge-field average. The vector bound `Q G Q* ≥ c` for the double-contour `Q` in Landau
gauge is `LatticeGauge.Abelian.pow_mul_dotProduct_le_mul_dotProduct_landau`, proved from the upper
bound of the effective Maxwell form.

## References

* T. Bałaban, *Propagators and renormalization transformations for lattice gauge theories. I*,
  Comm. Math. Phys. 95 (1984), §E, the bounds on `Q'_k G'_k Q'_k*` and `Q'_k G'^2_k Q'_k*`
  (p. 26), proved there by the same symbol analysis.
-/

@[expose] public section

open Finset Matrix ZMod

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L N : ℕ} [NeZero L] [NeZero N]

/-! ### Lifts from the coarse torus -/

variable (L N) in
/-- The lift `Q'* ψ (x) = ψ(⌊x / L⌋)` of a field on the coarse torus to the fine torus, constant on
the blocks. -/
def blockLift {R : Type*} (ψ : (ι → ZMod N) → R) (x : ι → ZMod (L * N)) : R :=
  ψ (torusBlockIndex L N x)

variable (L N) in
/-- The lift of a coarse momentum `q`, read in `(-N/2, N/2]`, to a fine momentum. -/
def minimalLift (q : ι → ZMod N) : ι → ZMod (L * N) :=
  fun μ ↦ (((q μ).valMinAbs : ℤ) : ZMod (L * N))

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] in
/-- The coarse momentum is the fine momentum read modulo `N`. -/
theorem castHom_minimalLift (q : ι → ZMod N) (μ : ι) :
    ZMod.castHom (Dvd.intro_left L rfl : N ∣ L * N) (ZMod N) (minimalLift L N q μ) = q μ := by
  rw [minimalLift, map_intCast, ZMod.coe_valMinAbs]

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] in
theorem minimalLift_injective : Function.Injective (minimalLift (ι := ι) L N) := fun q q' h ↦ by
  funext μ
  rw [← castHom_minimalLift (L := L) q μ, ← castHom_minimalLift (L := L) q' μ, h]

omit [DecidableEq ι] in
/-- **The fine character at a block site** factorizes into the coarse character at the block and
the fine character at the position in the block. -/
theorem torusChar_minimalLift_torusBlockSite (q y : ι → ZMod N) (i : ι → Fin L) :
    torusChar (L * N) (minimalLift L N q) (torusBlockSite L N y i) = torusChar N q y *
      torusChar (L * N) (minimalLift L N q) (fun μ ↦ ((i μ : ℕ) : ZMod (L * N))) := by
  simp only [torusChar, ← prod_mul_distrib]
  refine prod_congr rfl fun μ _ ↦ ?_
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hsite : torusBlockSite L N y i μ = (((L * (y μ).val + i μ : ℕ) : ℤ) : ZMod (L * N)) := by
    simp [torusBlockSite]
  have hi : ((i μ : ℕ) : ZMod (L * N)) = (((i μ : ℕ) : ℤ) : ZMod (L * N)) := by simp
  rw [minimalLift, hsite, hi]
  set k : ℤ := (q μ).valMinAbs
  have hq : q μ = (k : ZMod N) := (ZMod.coe_valMinAbs (q μ)).symm
  set yv : ℕ := (y μ).val
  have hy : y μ = ((yv : ℤ) : ZMod N) := by simp [yv]
  clear_value k yv
  rw [hq, hy, AddChar.zmod_intCast, AddChar.zmod_intCast, AddChar.zmod_intCast,
    ← Circle.coe_mul, ← Circle.exp_add]
  congr 2
  push_cast
  field_simp

/-- The **block symbol** `∑_{i ∈ box} e_q(i)`: the Fourier symbol of the block sum. -/
noncomputable def blockSymbol (L N : ℕ) [NeZero L] [NeZero N] (q : ι → ZMod N) : ℂ :=
  ∑ i : ι → Fin L, torusChar (L * N) (minimalLift L N q) (fun μ ↦ ((i μ : ℕ) : ZMod (L * N)))

/-- **The Fourier coefficient of a lift**: `∑_x \bar e_{q}(x) Q'* ψ (x)` is the conjugate block
symbol times the coarse coefficient `∑_y \bar e_q(y) ψ(y)`. -/
theorem fourierCoeff_blockLift (ψ : (ι → ZMod N) → ℂ) (q : ι → ZMod N) :
    ∑ x, star (torusChar (L * N) (minimalLift L N q) x) * blockLift L N ψ x =
      star (blockSymbol L N q) * ∑ y, star (torusChar N q y) * ψ y := by
  rw [sum_eq_sum_sum_torusBlockSite, blockSymbol, star_sum, sum_mul_sum, sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun i _ ↦ ?_
  rw [blockLift, torusBlockIndex_torusBlockSite, torusChar_minimalLift_torusBlockSite, star_mul']
  ring

omit [DecidableEq ι] in
/-- The Laplacian of the fine lattice at `minimalLift q`, times `L ^ 2`, is at most `d π ^ 2`. -/
theorem sq_mul_sum_norm_zmod_minimalLift_sub_one_sq_le (q : ι → ZMod N) :
    (L : ℝ) ^ 2 * ∑ μ, ‖((AddChar.zmod (L * N) (minimalLift L N q μ) 1 : Circle) : ℂ) - 1‖ ^ 2 ≤
      Fintype.card ι * Real.pi ^ 2 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_neZero L
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have h1 : ∀ μ, ‖((AddChar.zmod (L * N) (minimalLift L N q μ) 1 : Circle) : ℂ) - 1‖ ≤
      Real.pi / L := fun μ ↦ by
    refine (norm_zmod_intCast_one_sub_one_le _).trans ?_
    have hk : |((q μ).valMinAbs : ℝ)| ≤ N / 2 := by
      have := ZMod.natAbs_valMinAbs_le (q μ)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]
      calc (((q μ).valMinAbs.natAbs : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by exact_mod_cast this
        _ ≤ N / 2 := Nat.cast_div_le
    push_cast
    calc 2 * Real.pi * |((q μ).valMinAbs : ℝ)| / (L * N) ≤ 2 * Real.pi * (N / 2) / (L * N) := by
          gcongr
      _ = Real.pi / L := by field_simp
  calc (L : ℝ) ^ 2 * ∑ μ, ‖((AddChar.zmod (L * N) (minimalLift L N q μ) 1 : Circle) : ℂ) - 1‖ ^ 2
      ≤ L ^ 2 * ∑ _μ : ι, (Real.pi / L) ^ 2 := by
        gcongr with μ
        exact h1 μ
    _ = Fintype.card ι * Real.pi ^ 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        field_simp

/-! ### The block symbol is bounded below -/

/-- **Jordan's inequality**: `(2 / π) |y| ≤ |sin y|` for `|y| ≤ π / 2`. -/
theorem two_div_pi_mul_abs_le_abs_sin {y : ℝ} (hy : |y| ≤ Real.pi / 2) :
    2 / Real.pi * |y| ≤ |Real.sin y| := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hy ⊢
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos]))]
    exact Real.mul_le_sin h hy
  · rw [abs_of_nonpos h] at hy ⊢
    rw [abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith [Real.pi_pos])),
      ← Real.sin_neg]
    exact Real.mul_le_sin (by linarith) hy

omit [Fintype ι] [DecidableEq ι] [NeZero L] [NeZero N] in
/-- **A box sum of a character**: if `2 L |k| ≤ M`, then `|∑_{t < L} e^{2πi k t / M}| ≥ 2 L / π`.
The sum is geometric, `|sin (L θ / 2)| / |sin (θ / 2)|` with `θ = 2π k / M`, `|L θ| ≤ π`. -/
theorem two_mul_div_pi_le_norm_sum_zmod {M : ℕ} [NeZero M] (k : ℤ) (hk : 2 * L * |(k : ℝ)| ≤ M) :
    2 * L / Real.pi ≤
      ‖∑ t : Fin L, ((AddChar.zmod M (k : ZMod M) ((t : ℕ) : ZMod M) : Circle) : ℂ)‖ := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_neZero M
  have hpi := Real.pi_pos
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    simp
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set θ : ℝ := 2 * Real.pi * k / M
  have hterm : ∀ t : ℕ, ((AddChar.zmod M (k : ZMod M) ((t : ℕ) : ZMod M) : Circle) : ℂ) =
      Complex.exp (θ * Complex.I) ^ t := fun t ↦ by
    rw [show ((t : ℕ) : ZMod M) = ((t : ℤ) : ZMod M) by simp, AddChar.zmod_intCast,
      Circle.coe_exp, ← Complex.exp_nat_mul]
    congr 1
    simp only [θ]
    push_cast
    ring
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ ((AddChar.zmod M (k : ZMod M) ((t : ℕ) : ZMod M) :
    Circle) : ℂ)) L]
  simp only [hterm]
  by_cases hk0 : k = 0
  · have hθ : θ = 0 := by simp [θ, hk0]
    simp only [hθ, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow, sum_const,
      card_range, nsmul_eq_mul, mul_one, Complex.norm_natCast]
    rw [div_le_iff₀ hpi]
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith [Real.two_le_pi]
  · have hk0' : (0 : ℝ) < |(k : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hk0)
    have hθ : |θ| = 2 * Real.pi * |(k : ℝ)| / M := by
      simp only [θ, abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hM, abs_two]
    have hθ0 : 0 < |θ| := by rw [hθ]; positivity
    have hLθ : L * |θ| ≤ Real.pi := by
      rw [hθ, mul_div_assoc', div_le_iff₀ hM]
      nlinarith
    set z := Complex.exp (θ * Complex.I)
    have hnorm : ∀ x : ℝ, ‖Complex.exp (x * Complex.I) - 1‖ = 2 * |Real.sin (x / 2)| := fun x ↦ by
      rw [mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_two,
        Real.norm_eq_abs]
    have hz1 : ‖z - 1‖ ≤ |θ| := by
      rw [hnorm]
      have := Real.abs_sin_le_abs (x := θ / 2)
      rw [abs_div, abs_two] at this
      linarith
    have hz1' : 0 < ‖z - 1‖ := by
      rw [hnorm]
      have h := two_div_pi_mul_abs_le_abs_sin (y := θ / 2) (by
        rw [abs_div, abs_two]
        nlinarith [hθ0.le])
      have : 0 < 2 / Real.pi * |θ / 2| := by
        rw [abs_div, abs_two]
        positivity
      linarith
    have hz : z ≠ 1 := fun h ↦ by simp [h] at hz1'
    have hzL : ‖z ^ L - 1‖ ≥ 2 / Real.pi * (L * |θ|) := by
      rw [← Complex.exp_nat_mul, show (L : ℂ) * (θ * Complex.I) = ((L * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, hnorm]
      have h := two_div_pi_mul_abs_le_abs_sin (y := L * θ / 2) (by
        rw [abs_div, abs_mul, abs_two, Nat.abs_cast]
        linarith)
      rw [abs_div, abs_mul, abs_two, Nat.abs_cast] at h
      linarith
    rw [geom_sum_eq hz, norm_div]
    calc 2 * L / Real.pi = 2 / Real.pi * (L * |θ|) / |θ| := by field_simp
      _ ≤ ‖z ^ L - 1‖ / |θ| := by gcongr
      _ ≤ ‖z ^ L - 1‖ / ‖z - 1‖ := by gcongr

/-- **The block symbol is bounded below**: `|blockSymbol q| ≥ (2 L / π) ^ d`. -/
theorem norm_blockSymbol_ge (q : ι → ZMod N) :
    (2 * L / Real.pi) ^ Fintype.card ι ≤ ‖blockSymbol L N q‖ := by
  classical
  have hprod : blockSymbol L N q = ∏ μ, ∑ t : Fin L,
      ((AddChar.zmod (L * N) (minimalLift L N q μ) ((t : ℕ) : ZMod (L * N)) : Circle) : ℂ) := by
    rw [Fintype.prod_sum (fun μ (t : Fin L) ↦
      ((AddChar.zmod (L * N) (minimalLift L N q μ) ((t : ℕ) : ZMod (L * N)) : Circle) : ℂ))]
    rfl
  rw [hprod, norm_prod, ← card_univ, ← prod_const]
  refine prod_le_prod₀ (fun μ _ ↦ by positivity) fun μ _ ↦ ?_
  refine two_mul_div_pi_le_norm_sum_zmod _ ?_
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hk : |((q μ).valMinAbs : ℝ)| ≤ N / 2 := by
    have := ZMod.natAbs_valMinAbs_le (q μ)
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    calc (((q μ).valMinAbs.natAbs : ℕ) : ℝ) ≤ ((N / 2 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ N / 2 := Nat.cast_div_le
  push_cast
  nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]

/-! ### The block-averaged Green's function -/

/-- **The block-averaged Green's function is bounded below.** Let `B` be Hermitian, invertible,
with nonnegative quadratic form at most that of `L ^ 2 (-Δ) + a`, `a > 0`. Then
`L ^ d c ‖ψ‖² ≤ Re ⟨Q'* ψ, B⁻¹ Q'* ψ⟩` with `c = (2 / π) ^ (2 d) / (d π ^ 2 + a)`. -/
theorem mul_sum_norm_sq_le_re_star_dotProduct_inv_mulVec_blockLift
    {B : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℂ} (hH : B.IsHermitian)
    (hpos : ∀ v, 0 ≤ RCLike.re (star v ⬝ᵥ (B *ᵥ v))) (hB : IsUnit B) {a : ℝ} (ha : 0 < a)
    (hup : ∀ χ, RCLike.re (star χ ⬝ᵥ (B *ᵥ χ)) ≤
      L ^ 2 * ∑ x, ∑ μ, ‖χ (x + Pi.single μ 1) - χ x‖ ^ 2 + a * ∑ x, ‖χ x‖ ^ 2)
    (ψ : (ι → ZMod N) → ℂ) :
    (L : ℝ) ^ Fintype.card ι * ((2 / Real.pi) ^ (2 * Fintype.card ι) /
        (Fintype.card ι * Real.pi ^ 2 + a)) * ∑ y, ‖ψ y‖ ^ 2 ≤
      RCLike.re (star (blockLift L N ψ) ⬝ᵥ (B⁻¹ *ᵥ blockLift L N ψ)) := by
  set d := Fintype.card ι
  set f := blockLift L N ψ
  set P := minimalLift (ι := ι) L N
  have hP : Set.InjOn P (univ : Finset (ι → ZMod N)) := minimalLift_injective.injOn
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_neZero L
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hMd : (0 : ℝ) < ((L * N : ℕ) : ℝ) ^ d := by
    have : (0 : ℝ) < ((L * N : ℕ) : ℝ) := by push_cast; positivity
    positivity
  set F : (ι → ZMod N) → ℂ := fun q ↦ ∑ x, star (torusChar (L * N) (P q) x) * f x
  set ζ : (ι → ZMod N) → ι → ℂ := fun q μ ↦ ((AddChar.zmod (L * N) (P q μ) 1 : Circle) : ℂ)
  set Λ : (ι → ZMod N) → ℝ := fun q ↦ ∑ μ, ‖ζ q μ - 1‖ ^ 2
  set κ : (ι → ZMod N) → ℝ := fun q ↦ L ^ 2 * Λ q + a
  have hκ : ∀ q, 0 < κ q := fun q ↦ by
    have : 0 ≤ Λ q := sum_nonneg fun μ _ ↦ by positivity
    simp only [κ]
    positivity
  have hκle : ∀ q, κ q ≤ d * Real.pi ^ 2 + a := fun q ↦ by
    have := sq_mul_sum_norm_zmod_minimalLift_sub_one_sq_le (L := L) (N := N) q
    simp only [κ, Λ, ζ, P]
    linarith
  set r : (ι → ZMod N) → ℝ := fun q ↦ ((L * N : ℕ) : ℝ) ^ d * κ q
  have hr : ∀ q, 0 < r q := fun q ↦ mul_pos hMd (hκ q)
  set c : (ι → ZMod N) → ℂ := fun q ↦ F q / (r q : ℂ)
  set χ : (ι → ZMod (L * N)) → ℂ := fun x ↦ ∑ q, c q * torusChar (L * N) (P q) x
  -- the pairing with the lift
  have hpair : RCLike.re (star χ ⬝ᵥ f) = ∑ q, ‖F q‖ ^ 2 / r q := by
    have h1 : star χ ⬝ᵥ f = ∑ q, star (c q) * F q := by
      simp only [dotProduct, Pi.star_apply, χ, star_sum, star_mul', sum_mul, F, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun q _ ↦ sum_congr rfl fun x _ ↦ by ring
    rw [h1, map_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    simp only [c, star_div₀, RCLike.star_def, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_div]
    exact Complex.ofReal_re _
  -- the norm and the energy of the test function
  have hχ : ∑ x, ‖χ x‖ ^ 2 = ((L * N : ℕ) : ℝ) ^ d * ∑ q, ‖c q‖ ^ 2 :=
    sum_norm_sq_sum_mul_torusChar univ P hP c
  have hE : ∑ x, ∑ μ, ‖χ (x + Pi.single μ 1) - χ x‖ ^ 2 =
      ((L * N : ℕ) : ℝ) ^ d * ∑ q, ‖c q‖ ^ 2 * Λ q := by
    rw [sum_comm]
    have h : ∀ μ, ∑ x, ‖χ (x + Pi.single μ 1) - χ x‖ ^ 2 =
        ((L * N : ℕ) : ℝ) ^ d * ∑ q, ‖c q * (ζ q μ - 1)‖ ^ 2 := fun μ ↦ by
      have hdiff : ∀ x, χ (x + Pi.single μ 1) - χ x =
          ∑ q, c q * (ζ q μ - 1) * torusChar (L * N) (P q) x := fun x ↦ by
        simp only [χ, torusChar_add_single, ← sum_sub_distrib]
        exact sum_congr rfl fun q _ ↦ by ring
      simp only [hdiff]
      exact sum_norm_sq_sum_mul_torusChar univ P hP _
    simp only [h, ← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun q _ ↦ ?_
    simp only [Λ, mul_sum, norm_mul, mul_pow]
  have hcq : ∀ q, ‖c q‖ ^ 2 * r q = ‖F q‖ ^ 2 / r q := fun q ↦ by
    simp only [c, norm_div, Complex.norm_real, Real.norm_of_nonneg (hr q).le]
    field_simp
  have hquad : (L : ℝ) ^ 2 * ∑ x, ∑ μ, ‖χ (x + Pi.single μ 1) - χ x‖ ^ 2 +
      a * ∑ x, ‖χ x‖ ^ 2 = ∑ q, ‖F q‖ ^ 2 / r q := by
    rw [hE, hχ]
    simp only [← hcq, r, κ, mul_sum]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun q _ ↦ by ring
  -- the variational principle
  have hvar := two_mul_re_dotProduct_sub_le_re_dotProduct_inv_mulVec hH hpos hB χ f
  have key : ∑ q, ‖F q‖ ^ 2 / r q ≤ RCLike.re (star f ⬝ᵥ (B⁻¹ *ᵥ f)) := by
    have := hup χ
    linarith
  -- the coefficients of the lift
  have hF : ∀ q, (2 * L / Real.pi) ^ (2 * d) * ‖∑ y, star (torusChar N q y) * ψ y‖ ^ 2 ≤
      ‖F q‖ ^ 2 := fun q ↦ by
    have h := fourierCoeff_blockLift (L := L) ψ q
    simp only [F]
    rw [h, norm_mul, norm_star, mul_pow, pow_mul']
    gcongr
    exact norm_blockSymbol_ge q
  have hpars := sum_norm_sq_fourierCoeff (M := N) ψ
  refine le_trans ?_ key
  calc (L : ℝ) ^ d * ((2 / Real.pi) ^ (2 * d) / (d * Real.pi ^ 2 + a)) * ∑ y, ‖ψ y‖ ^ 2
      = ∑ q, (2 * L / Real.pi) ^ (2 * d) * ‖∑ y, star (torusChar N q y) * ψ y‖ ^ 2 /
          (((L * N : ℕ) : ℝ) ^ d * (d * Real.pi ^ 2 + a)) := by
        rw [← sum_div, ← mul_sum, hpars,
          show (2 * (L : ℝ) / Real.pi) = 2 / Real.pi * L by ring, mul_pow]
        push_cast
        rw [mul_pow (L : ℝ) N, two_mul, pow_add]
        field_simp
        simp only [d]
        ring
    _ ≤ ∑ q, ‖F q‖ ^ 2 / r q := by
        refine sum_le_sum fun q _ ↦ ?_
        calc (2 * L / Real.pi) ^ (2 * d) * ‖∑ y, star (torusChar N q y) * ψ y‖ ^ 2 /
              (((L * N : ℕ) : ℝ) ^ d * (d * Real.pi ^ 2 + a))
            ≤ ‖F q‖ ^ 2 / (((L * N : ℕ) : ℝ) ^ d * (d * Real.pi ^ 2 + a)) := by
              gcongr
              exact hF q
          _ ≤ ‖F q‖ ^ 2 / r q :=
              div_le_div_of_nonneg_left (by positivity) (hr q)
                (mul_le_mul_of_nonneg_left (hκle q) hMd.le)

/-- **The square of the block-averaged Green's function is bounded below**: under the hypotheses
of `mul_sum_norm_sq_le_re_star_dotProduct_inv_mulVec_blockLift`,
`L ^ d c ^ 2 ‖ψ‖² ≤ ‖B⁻¹ Q'* ψ‖²`. -/
theorem mul_sq_sum_norm_sq_le_re_star_dotProduct_inv_mulVec_blockLift
    {B : Matrix (ι → ZMod (L * N)) (ι → ZMod (L * N)) ℂ} (hH : B.IsHermitian)
    (hpos : ∀ v, 0 ≤ RCLike.re (star v ⬝ᵥ (B *ᵥ v))) (hB : IsUnit B) {a : ℝ} (ha : 0 < a)
    (hup : ∀ χ, RCLike.re (star χ ⬝ᵥ (B *ᵥ χ)) ≤
      L ^ 2 * ∑ x, ∑ μ, ‖χ (x + Pi.single μ 1) - χ x‖ ^ 2 + a * ∑ x, ‖χ x‖ ^ 2)
    (ψ : (ι → ZMod N) → ℂ) :
    (L : ℝ) ^ Fintype.card ι * ((2 / Real.pi) ^ (2 * Fintype.card ι) /
        (Fintype.card ι * Real.pi ^ 2 + a)) ^ 2 * ∑ y, ‖ψ y‖ ^ 2 ≤
      RCLike.re (star (B⁻¹ *ᵥ blockLift L N ψ) ⬝ᵥ (B⁻¹ *ᵥ blockLift L N ψ)) := by
  set c₀ := (2 / Real.pi) ^ (2 * Fintype.card ι) / (Fintype.card ι * Real.pi ^ 2 + a)
  set S := ∑ y, ‖ψ y‖ ^ 2
  set f := blockLift L N ψ
  set g := B⁻¹ *ᵥ f
  have hc₀ : 0 ≤ c₀ := by positivity
  have hS : 0 ≤ S := by positivity
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := by
    have : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_neZero L
    positivity
  have h1 := mul_sum_norm_sq_le_re_star_dotProduct_inv_mulVec_blockLift hH hpos hB ha hup ψ
  have hff : RCLike.re (star f ⬝ᵥ f) = (L : ℝ) ^ Fintype.card ι * S := by
    rw [re_star_dotProduct_self, sum_eq_sum_sum_torusBlockSite]
    simp only [f, blockLift, torusBlockIndex_torusBlockSite, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, S, mul_sum]
    push_cast
    rfl
  have hgg : 0 ≤ RCLike.re (star g ⬝ᵥ g) := by
    rw [re_star_dotProduct_self]
    positivity
  have hcs : RCLike.re (star f ⬝ᵥ g) ≤
      Real.sqrt (RCLike.re (star f ⬝ᵥ f)) * Real.sqrt (RCLike.re (star g ⬝ᵥ g)) :=
    (RCLike.re_le_norm _).trans (norm_star_dotProduct_le f g)
  rw [hff] at hcs
  have h2 : ((L : ℝ) ^ Fintype.card ι * c₀ * S) ^ 2 ≤
      (L : ℝ) ^ Fintype.card ι * S * RCLike.re (star g ⬝ᵥ g) := by
    have h3 : 0 ≤ (L : ℝ) ^ Fintype.card ι * c₀ * S := by positivity
    calc ((L : ℝ) ^ Fintype.card ι * c₀ * S) ^ 2
        ≤ (Real.sqrt ((L : ℝ) ^ Fintype.card ι * S) * Real.sqrt (RCLike.re (star g ⬝ᵥ g))) ^ 2 :=
          pow_le_pow_left₀ h3 (h1.trans hcs) 2
      _ = (L : ℝ) ^ Fintype.card ι * S * RCLike.re (star g ⬝ᵥ g) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hgg]
  rcases eq_or_lt_of_le hS with hS0 | hS0
  · rw [← hS0, mul_zero]
    exact hgg
  · have h4 : (L : ℝ) ^ Fintype.card ι * S * ((L : ℝ) ^ Fintype.card ι * c₀ ^ 2 * S) ≤
        (L : ℝ) ^ Fintype.card ι * S * RCLike.re (star g ⬝ᵥ g) := by
      nlinarith
    exact le_of_mul_le_mul_left h4 (by positivity)

end LatticeGauge
