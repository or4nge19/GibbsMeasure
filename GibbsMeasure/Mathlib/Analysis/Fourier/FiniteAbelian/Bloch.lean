/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Torus
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticConvolution

/-!
# The Bloch decomposition on the discrete torus

A matrix `T` on the fields `(ι → ZMod M) × m → ℂ` of the discrete torus `(ℤ/M)^ι` with fibre `m`
is **torus invariant** (`Matrix.IsTorusInvariant`) if it commutes with the translations of the
sites. The characters `e_p = ZMod.torusChar M p` then diagonalize `T` fibrewise: on the **Bloch
waves** `w_p(c) = (x, i) ↦ e_p(x) c_i` (`ZMod.blochWave`) it acts by its **Bloch symbol**
`T̂_p = ∑_x \bar e_p(x) T (x, ·) (0, ·)` (`Matrix.blochSymbol`), a matrix on the fibre. This file
owns the torus-invariant matrices, their Bloch symbols, the passage of quadratic-form inequalities
between a torus and the fibres, and the periodization of the finitely supported reduced kernels
of `MagneticKernel` to the tori, whose Bloch symbols are the symbols `MagneticKernel.symb` at the
momenta `2π p / M`.

## Main results

* `Matrix.IsTorusInvariant.add`, `.sub`, `.neg`, `.smul`, `.mul`, `.conjTranspose`, `.inv`,
  `Matrix.isTorusInvariant_zero`, `Matrix.isTorusInvariant_one`: closure of torus invariance;
  `Matrix.isTorusInvariant_iff_submatrix`: invariance under the translations `torusShift`.
* `Matrix.IsTorusInvariant.blochSymbol_mul`, `Matrix.blochSymbol_add`, `Matrix.blochSymbol_smul`,
  `Matrix.blochSymbol_one`, `Matrix.IsTorusInvariant.blochSymbol_conjTranspose`,
  `Matrix.IsTorusInvariant.blochSymbol_inv`: the Bloch symbol is multiplicative, linear, unital
  and compatible with adjoints and inverses; `Matrix.IsTorusInvariant.ext_blochSymbol`: an
  invariant matrix is determined by its Bloch symbols.
* `Matrix.IsTorusInvariant.mulVec_blochWave`: `T w_p(c) = w_p(T̂_p c)`;
  `Matrix.IsTorusInvariant.blochCoeff_mulVec`: `(T v)^_p = T̂_p v̂_p` for the Bloch coefficients
  `v̂_p = ∑_x \bar e_p(x) v(x, ·)` (`ZMod.blochCoeff`, linear: `ZMod.blochCoeff_add`, `_sub`,
  `_smul`, `_sum`); `ZMod.sum_blochWave_blochCoeff` (Fourier inversion),
  `ZMod.sum_star_blochCoeff_dotProduct` (Plancherel) and `ZMod.sum_sum_norm_blochCoeff_sq`
  (Parseval);
  `ZMod.star_blochWave_dotProduct_blochWave`: Bloch waves of distinct momenta are orthogonal.
* `Matrix.IsTorusInvariant.forall_mul_re_dotProduct_mulVec_le_iff` (**the Bloch transfer of
  quadratic-form inequalities**): for invariant `S`, `T`,
  `γ Re ⟨v, S v⟩ ≤ Re ⟨v, T v⟩` for every field `v` iff
  `γ Re ⟨c, Ŝ_p c⟩ ≤ Re ⟨c, T̂_p c⟩` for every momentum `p` and every `c`.
* `MagneticKernel.periodize`: the periodization `∑_{v ≡ x - y} k(v)` of a reduced kernel;
  `MagneticKernel.blochSymbol_periodize`: its Bloch symbol at `p` is `symb k (2π p / M)`, for
  every `M`; `MagneticKernel.periodize_wconv_one`: periodization takes the convolution to the
  product.
* `Continuous.nonneg_of_forall_torusMomentum`: a continuous `2π`-periodic function nonnegative at
  the momenta `2π p / M` of every torus is nonnegative (on `[0, 2π)^ι` without periodicity:
  `Continuous.nonneg_of_forall_torusMomentum_of_mem_Ico`);
  `Matrix.mul_re_dotProduct_mulVec_le_of_forall_torusMomentum`: the same for quadratic-form
  inequalities between periodic matrix-valued functions.
* `MagneticKernel.forall_mul_re_dotProduct_periodize_mulVec_le_iff`: for reduced kernels,
  `γ Re ⟨v, S_M v⟩ ≤ Re ⟨v, T_M v⟩` on every torus iff `γ Re ⟨c, k̂_S(κ) c⟩ ≤ Re ⟨c, k̂_T(κ) c⟩`
  at every momentum `κ`.

Searched: Mathlib at the pin has no Bloch or Floquet decomposition (no occurrence of either name);
`Matrix.circulant` is the scalar case, a matrix on `G` with entries in a ring, and the carrier's
`Mathlib/Analysis/Fourier/FiniteAbelian/Circulant.lean` computes its determinant. Here the fibres
`m`, `m'` are part of the index type, and the quadratic forms are those of
`Mathlib/Analysis/Matrix/Coercive.lean`.

## References

* [CA] *Theorem 0: complete account*, §10.6, Definition (admissible infrared families) and the
  proof of the trace-norm inequalities: the Bloch–Floquet decomposition over the dual of the
  lattice, here on the finite tori `(ℤ/M)^ι`.
-/

@[expose] public section

open Finset Complex
open scoped Matrix Real

namespace Matrix

variable {ι : Type*} {M : ℕ} {m m' m'' α : Type*}

/-! ### Torus-invariant matrices -/

/-- A matrix on the fields of the discrete torus `(ℤ/M)^ι` with fibres `m`, `m'` is **torus
invariant** if it commutes with the translations: `T (x + z, i) (y + z, j) = T (x, i) (y, j)`. -/
def IsTorusInvariant (T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') α) : Prop :=
  ∀ x y z i j, T (x + z, i) (y + z, j) = T (x, i) (y, j)

namespace IsTorusInvariant

/-- A torus-invariant matrix is determined by its column at `0`:
`T (x, i) (y, j) = T (x - y, i) (0, j)`. -/
theorem apply_eq {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') α}
    (hT : T.IsTorusInvariant) (x y : ι → ZMod M) (i : m) (j : m') :
    T (x, i) (y, j) = T (x - y, i) (0, j) := by
  have h := hT (x - y) 0 y i j
  rwa [sub_add_cancel, zero_add] at h

theorem add [Add α] {T S : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') α}
    (hT : T.IsTorusInvariant) (hS : S.IsTorusInvariant) : (T + S).IsTorusInvariant :=
  fun x y z i j ↦ by simp only [Matrix.add_apply, hT x y z i j, hS x y z i j]

theorem sub [Sub α] {T S : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') α}
    (hT : T.IsTorusInvariant) (hS : S.IsTorusInvariant) : (T - S).IsTorusInvariant :=
  fun x y z i j ↦ by simp only [Matrix.sub_apply, hT x y z i j, hS x y z i j]

theorem neg [Neg α] {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') α}
    (hT : T.IsTorusInvariant) : (-T).IsTorusInvariant :=
  fun x y z i j ↦ by simp only [Matrix.neg_apply, hT x y z i j]

theorem smul {R : Type*} [SMul R α] {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') α}
    (hT : T.IsTorusInvariant) (r : R) : (r • T).IsTorusInvariant :=
  fun x y z i j ↦ by simp only [Matrix.smul_apply, hT x y z i j]

theorem conjTranspose [Star α] {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') α}
    (hT : T.IsTorusInvariant) : Tᴴ.IsTorusInvariant :=
  fun x y z i j ↦ by simp only [conjTranspose_apply, hT y x z j i]

theorem mul [Fintype ι] [DecidableEq ι] [NeZero M] [Fintype m'] [NonUnitalNonAssocSemiring α]
    {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') α}
    {S : Matrix ((ι → ZMod M) × m') ((ι → ZMod M) × m'') α}
    (hT : T.IsTorusInvariant) (hS : S.IsTorusInvariant) : (T * S).IsTorusInvariant := by
  intro x y z i j
  simp only [Matrix.mul_apply]
  refine (Fintype.sum_equiv ((Equiv.addRight z).prodCongr (Equiv.refl m')) _ _
    fun ⟨w, k⟩ ↦ ?_).symm
  change _ = T (x + z, i) (w + z, k) * S (w + z, k) (y + z, j)
  rw [hT x w z i k, hS w y z k j]

end IsTorusInvariant

theorem isTorusInvariant_zero [Zero α] :
    (0 : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') α).IsTorusInvariant :=
  fun _ _ _ _ _ ↦ rfl

theorem isTorusInvariant_one [Fintype ι] [DecidableEq m] [Zero α] [One α] :
    (1 : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) α).IsTorusInvariant := by
  intro x y z i j
  simp only [Matrix.one_apply, Prod.mk.injEq, add_left_inj]

/-- The translation `(x, i) ↦ (x + z, i)` of the sites, an equivalence. -/
def torusShift (m : Type*) (z : ι → ZMod M) : (ι → ZMod M) × m ≃ (ι → ZMod M) × m :=
  (Equiv.addRight z).prodCongr (Equiv.refl m)

@[simp]
theorem torusShift_apply (z x : ι → ZMod M) (i : m) : torusShift m z (x, i) = (x + z, i) :=
  rfl

/-- Torus invariance is invariance under the translations `torusShift`. -/
theorem isTorusInvariant_iff_submatrix {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') α} :
    T.IsTorusInvariant ↔ ∀ z, T.submatrix (torusShift m z) (torusShift m' z) = T := by
  refine ⟨fun hT z ↦ ?_, fun h x y z i j ↦ ?_⟩
  · ext ⟨x, i⟩ ⟨y, j⟩
    exact hT x y z i j
  · exact congrFun (congrFun (h z) (x, i)) (y, j)

/-- **The inverse of a torus-invariant matrix is torus invariant.** -/
theorem IsTorusInvariant.inv [Fintype ι] [DecidableEq ι] [NeZero M] [Fintype m] [DecidableEq m]
    [CommRing α] {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) α} (hT : T.IsTorusInvariant) :
    T⁻¹.IsTorusInvariant := by
  rw [isTorusInvariant_iff_submatrix] at hT ⊢
  intro z
  rw [← inv_submatrix_equiv, hT z]

end Matrix

/-! ### Bloch waves and Bloch coefficients -/

namespace ZMod

variable {ι : Type*} [Fintype ι] {M : ℕ} [NeZero M] {m : Type*}

/-- `\bar e_p(x) e_p(x) = 1`. -/
theorem star_torusChar_mul_self (p x : ι → ZMod M) :
    star (torusChar M p x) * torusChar M p x = 1 := by
  rw [RCLike.star_def, mul_comm, RCLike.mul_conj, norm_torusChar]
  simp

/-- **The Bloch wave** of momentum `p` and polarization `c`: `(x, i) ↦ e_p(x) c_i`. -/
noncomputable def blochWave (p : ι → ZMod M) (c : m → ℂ) : (ι → ZMod M) × m → ℂ :=
  fun xi ↦ torusChar M p xi.1 * c xi.2

@[simp]
theorem blochWave_apply (p : ι → ZMod M) (c : m → ℂ) (x : ι → ZMod M) (i : m) :
    blochWave p c (x, i) = torusChar M p x * c i :=
  rfl

variable [DecidableEq ι]

/-- **The Bloch coefficient** `v̂_p i = ∑_x \bar e_p(x) v(x, i)` of a field at the momentum `p`. -/
noncomputable def blochCoeff (v : (ι → ZMod M) × m → ℂ) (p : ι → ZMod M) : m → ℂ :=
  fun i ↦ ∑ x, star (torusChar M p x) * v (x, i)

theorem blochCoeff_apply (v : (ι → ZMod M) × m → ℂ) (p : ι → ZMod M) (i : m) :
    blochCoeff v p i = ∑ x, star (torusChar M p x) * v (x, i) :=
  rfl

theorem blochCoeff_add (v w : (ι → ZMod M) × m → ℂ) (p : ι → ZMod M) :
    blochCoeff (v + w) p = blochCoeff v p + blochCoeff w p := by
  funext i
  simp only [blochCoeff_apply, Pi.add_apply, mul_add, sum_add_distrib]

theorem blochCoeff_sub (v w : (ι → ZMod M) × m → ℂ) (p : ι → ZMod M) :
    blochCoeff (v - w) p = blochCoeff v p - blochCoeff w p := by
  funext i
  simp only [blochCoeff_apply, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem blochCoeff_smul (c : ℂ) (v : (ι → ZMod M) × m → ℂ) (p : ι → ZMod M) :
    blochCoeff (c • v) p = c • blochCoeff v p := by
  funext i
  simp only [blochCoeff_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

theorem blochCoeff_sum {β : Type*} (t : Finset β) (v : β → (ι → ZMod M) × m → ℂ)
    (p : ι → ZMod M) : blochCoeff (∑ j ∈ t, v j) p = ∑ j ∈ t, blochCoeff (v j) p := by
  funext i
  simp only [blochCoeff_apply, Finset.sum_apply, mul_sum]
  exact sum_comm

/-- **Parseval for fields**: `∑_p ‖v̂_p‖² = M^d ‖v‖²`. -/
theorem sum_sum_norm_blochCoeff_sq [Fintype m] (v : (ι → ZMod M) × m → ℂ) :
    ∑ p, ∑ i, ‖blochCoeff v p i‖ ^ 2 = (M : ℝ) ^ Fintype.card ι * ∑ a, ‖v a‖ ^ 2 := by
  have h (i : m) := sum_norm_sq_fourierCoeff (fun x ↦ v (x, i))
  simp only [blochCoeff_apply]
  rw [Finset.sum_comm]
  simp only [h]
  rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]

/-- **Orthogonality of Bloch waves**: `⟨w_p(c), w_q(d)⟩ = M^d ⟨c, d⟩` if `p = q`, and `0`
otherwise. -/
theorem star_blochWave_dotProduct_blochWave [Fintype m] (p q : ι → ZMod M) (c d : m → ℂ) :
    star (blochWave p c) ⬝ᵥ blochWave q d =
      if p = q then (M : ℂ) ^ Fintype.card ι * (star c ⬝ᵥ d) else 0 := by
  have h : star (blochWave p c) ⬝ᵥ blochWave q d =
      (∑ x, star (torusChar M p x) * torusChar M q x) * (star c ⬝ᵥ d) := by
    simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, blochWave_apply, star_mul',
      sum_mul_sum]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun i _ ↦ by ring
  rw [h, sum_star_torusChar_mul_torusChar]
  split_ifs <;> simp

/-- **Fourier inversion for fields**: `∑_p w_p(v̂_p) = M^d v`. -/
theorem sum_blochWave_blochCoeff (v : (ι → ZMod M) × m → ℂ) :
    ∑ p, blochWave p (blochCoeff v p) = (M : ℂ) ^ Fintype.card ι • v := by
  funext ⟨x, i⟩
  simp only [Finset.sum_apply, blochWave_apply, blochCoeff_apply, Pi.smul_apply, smul_eq_mul]
  rw [← sum_fourierCoeff_mul_torusChar (fun y ↦ v (y, i)) x]
  exact sum_congr rfl fun p _ ↦ mul_comm _ _

/-- **Plancherel for fields**: `∑_p ⟨v̂_p, ŵ_p⟩ = M^d ⟨v, w⟩`. -/
theorem sum_star_blochCoeff_dotProduct [Fintype m] (v w : (ι → ZMod M) × m → ℂ) :
    ∑ p, star (blochCoeff v p) ⬝ᵥ blochCoeff w p =
      (M : ℂ) ^ Fintype.card ι * (star v ⬝ᵥ w) := by
  have h (i : m) (x : ι → ZMod M) :
      ∑ p, blochCoeff w p i * torusChar M p x = M ^ Fintype.card ι * w (x, i) :=
    sum_fourierCoeff_mul_torusChar (fun y ↦ w (y, i)) x
  calc ∑ p, star (blochCoeff v p) ⬝ᵥ blochCoeff w p
      = ∑ i, ∑ x, star (v (x, i)) * ∑ p, blochCoeff w p i * torusChar M p x := by
        simp only [dotProduct, Pi.star_apply, blochCoeff_apply v, star_sum, star_mul', star_star,
          sum_mul, mul_sum]
        refine sum_comm.trans (sum_congr rfl fun i _ ↦ sum_comm.trans
          (sum_congr rfl fun x _ ↦ sum_congr rfl fun p _ ↦ by ring))
    _ = (M : ℂ) ^ Fintype.card ι * (star v ⬝ᵥ w) := by
        simp only [h, dotProduct, Pi.star_apply, Fintype.sum_prod_type, mul_sum]
        exact sum_comm.trans (sum_congr rfl fun x _ ↦ sum_congr rfl fun i _ ↦ by ring)

end ZMod

/-! ### The Bloch symbol -/

namespace Matrix

open ZMod

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M] {m m' m'' : Type*}

/-- **The Bloch symbol** of a matrix on the fields of the torus `(ℤ/M)^ι` at the momentum `p`:
the Fourier transform `T̂_p = ∑_x \bar e_p(x) T (x, ·) (0, ·)` of its column at `0`, with the sign
convention of `MagneticKernel.symb` (`MagneticKernel.blochSymbol_periodize`). -/
noncomputable def blochSymbol (T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ)
    (p : ι → ZMod M) : Matrix m m' ℂ :=
  of fun i j ↦ ∑ x, star (torusChar M p x) * T (x, i) (0, j)

theorem blochSymbol_apply (T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ)
    (p : ι → ZMod M) (i : m) (j : m') :
    T.blochSymbol p i j = ∑ x, star (torusChar M p x) * T (x, i) (0, j) :=
  rfl

theorem blochSymbol_add (T S : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ)
    (p : ι → ZMod M) : (T + S).blochSymbol p = T.blochSymbol p + S.blochSymbol p := by
  ext i j
  simp [blochSymbol_apply, mul_add, sum_add_distrib]

theorem blochSymbol_sub (T S : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ)
    (p : ι → ZMod M) : (T - S).blochSymbol p = T.blochSymbol p - S.blochSymbol p := by
  ext i j
  simp [blochSymbol_apply, mul_sub, sum_sub_distrib]

theorem blochSymbol_neg (T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ)
    (p : ι → ZMod M) : (-T).blochSymbol p = -T.blochSymbol p := by
  ext i j
  simp [blochSymbol_apply]

theorem blochSymbol_smul (z : ℂ) (T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ)
    (p : ι → ZMod M) : (z • T).blochSymbol p = z • T.blochSymbol p := by
  ext i j
  simp only [blochSymbol_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

@[simp]
theorem blochSymbol_zero (p : ι → ZMod M) :
    (0 : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ).blochSymbol p = 0 := by
  ext i j
  simp [blochSymbol_apply]

@[simp]
theorem blochSymbol_one [DecidableEq m] (p : ι → ZMod M) :
    (1 : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ).blochSymbol p = 1 := by
  ext i j
  rw [blochSymbol_apply, sum_eq_single 0 fun x _ hx ↦ by simp [hx]]
  · simp [Matrix.one_apply]
  · simp

namespace IsTorusInvariant

variable {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ}

/-- The Fourier transform of the column of a torus-invariant matrix at `y`:
`∑_x \bar e_p(x) T (x, i) (y, j) = \bar e_p(y) T̂_p i j`. -/
theorem sum_star_torusChar_mul_apply (hT : T.IsTorusInvariant) (p y : ι → ZMod M) (i : m)
    (j : m') : ∑ x, star (torusChar M p x) * T (x, i) (y, j) =
      star (torusChar M p y) * T.blochSymbol p i j := by
  rw [blochSymbol_apply, mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x ↦ ?_
  have h := torusChar_add_right p (x - y) y
  rw [sub_add_cancel] at h
  rw [Equiv.subRight_apply, hT.apply_eq x y i j, h, star_mul']
  ring

/-- The row of a torus-invariant matrix on a character:
`∑_y T (x, i) (y, j) e_p(y) = e_p(x) T̂_p i j`. -/
theorem sum_apply_mul_torusChar (hT : T.IsTorusInvariant) (p x : ι → ZMod M) (i : m)
    (j : m') : ∑ y, T (x, i) (y, j) * torusChar M p y =
      torusChar M p x * T.blochSymbol p i j := by
  rw [blochSymbol_apply, mul_sum]
  refine Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y ↦ ?_
  have h := torusChar_add_right p (x - y) y
  rw [sub_add_cancel] at h
  rw [Equiv.subLeft_apply, hT.apply_eq x y i j, h]
  linear_combination (-(T (x - y, i) (0, j)) * torusChar M p y) *
    star_torusChar_mul_self p (x - y)

/-- **A torus-invariant matrix acts on the Bloch waves of momentum `p` by its Bloch symbol**:
`T w_p(c) = w_p(T̂_p c)`. -/
theorem mulVec_blochWave [Fintype m'] (hT : T.IsTorusInvariant) (p : ι → ZMod M)
    (c : m' → ℂ) : T *ᵥ blochWave p c = blochWave p (T.blochSymbol p *ᵥ c) := by
  funext ⟨x, i⟩
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, blochWave_apply, mul_sum]
  refine sum_comm.trans (sum_congr rfl fun j _ ↦ ?_)
  rw [← mul_assoc, ← hT.sum_apply_mul_torusChar, sum_mul]
  exact sum_congr rfl fun y _ ↦ by ring

/-- **The Bloch coefficients diagonalize a torus-invariant matrix**:
`(T v)^_p = T̂_p v̂_p`. -/
theorem blochCoeff_mulVec [Fintype m'] (hT : T.IsTorusInvariant)
    (v : (ι → ZMod M) × m' → ℂ) (p : ι → ZMod M) :
    blochCoeff (T *ᵥ v) p = T.blochSymbol p *ᵥ blochCoeff v p := by
  funext i
  calc blochCoeff (T *ᵥ v) p i
      = ∑ y, ∑ j, (∑ x, star (torusChar M p x) * T (x, i) (y, j)) * v (y, j) := by
        simp only [blochCoeff_apply, mulVec, dotProduct, Fintype.sum_prod_type, mul_sum, sum_mul]
        exact sum_comm.trans (sum_congr rfl fun y _ ↦ sum_comm.trans
          (sum_congr rfl fun j _ ↦ sum_congr rfl fun x _ ↦ by ring))
    _ = (T.blochSymbol p *ᵥ blochCoeff v p) i := by
        simp only [hT.sum_star_torusChar_mul_apply, mulVec, dotProduct, blochCoeff_apply,
          mul_sum]
        exact sum_comm.trans (sum_congr rfl fun j _ ↦ sum_congr rfl fun y _ ↦ by ring)

/-- **The Bloch symbol of a product** with a torus-invariant left factor is the product of the
Bloch symbols. -/
theorem blochSymbol_mul [Fintype m'] (hT : T.IsTorusInvariant)
    (S : Matrix ((ι → ZMod M) × m') ((ι → ZMod M) × m'') ℂ) (p : ι → ZMod M) :
    (T * S).blochSymbol p = T.blochSymbol p * S.blochSymbol p := by
  ext i j
  calc (T * S).blochSymbol p i j
      = ∑ y, ∑ k, (∑ x, star (torusChar M p x) * T (x, i) (y, k)) * S (y, k) (0, j) := by
        simp only [blochSymbol_apply, Matrix.mul_apply, Fintype.sum_prod_type, mul_sum, sum_mul]
        exact sum_comm.trans (sum_congr rfl fun y _ ↦ sum_comm.trans
          (sum_congr rfl fun k _ ↦ sum_congr rfl fun x _ ↦ by ring))
    _ = (T.blochSymbol p * S.blochSymbol p) i j := by
        simp only [hT.sum_star_torusChar_mul_apply, Matrix.mul_apply, blochSymbol_apply S, mul_sum]
        exact sum_comm.trans (sum_congr rfl fun k _ ↦ sum_congr rfl fun y _ ↦ by ring)

/-- **The Bloch symbol of the adjoint** of a torus-invariant matrix is the adjoint of the Bloch
symbol. -/
theorem blochSymbol_conjTranspose (hT : T.IsTorusInvariant) (p : ι → ZMod M) :
    Tᴴ.blochSymbol p = (T.blochSymbol p)ᴴ := by
  ext i j
  have h := hT.sum_apply_mul_torusChar p 0 j i
  rw [torusChar_zero_right, one_mul] at h
  rw [blochSymbol_apply, conjTranspose_apply, ← h, star_sum]
  exact sum_congr rfl fun x _ ↦ by rw [conjTranspose_apply, star_mul', mul_comm]

/-- **A torus-invariant matrix is determined by its Bloch symbols.** -/
theorem ext_blochSymbol {S : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ}
    (hT : T.IsTorusInvariant) (hS : S.IsTorusInvariant)
    (h : ∀ p, T.blochSymbol p = S.blochSymbol p) : T = S := by
  have h0 (x : ι → ZMod M) (i : m) (j : m') : T (x, i) (0, j) = S (x, i) (0, j) := by
    have hT' := sum_fourierCoeff_mul_torusChar (fun y ↦ T (y, i) (0, j)) x
    have hS' := sum_fourierCoeff_mul_torusChar (fun y ↦ S (y, i) (0, j)) x
    simp only [← blochSymbol_apply, h] at hT' hS'
    exact mul_left_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne M))) (hT'.symm.trans hS')
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [hT.apply_eq, hS.apply_eq, h0]

end IsTorusInvariant

section Square

variable [Fintype m] [DecidableEq m] {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ}

/-- The Bloch symbols of an invertible torus-invariant matrix are invertible. -/
theorem IsTorusInvariant.isUnit_det_blochSymbol (hT : T.IsTorusInvariant) (hdet : IsUnit T.det)
    (p : ι → ZMod M) : IsUnit (T.blochSymbol p).det :=
  isUnit_det_of_right_inverse (B := T⁻¹.blochSymbol p) <| by
    rw [← hT.blochSymbol_mul, mul_nonsing_inv T hdet, blochSymbol_one]

/-- **The Bloch symbol of the inverse** of an invertible torus-invariant matrix is the inverse of
the Bloch symbol. -/
theorem IsTorusInvariant.blochSymbol_inv (hT : T.IsTorusInvariant) (hdet : IsUnit T.det)
    (p : ι → ZMod M) : T⁻¹.blochSymbol p = (T.blochSymbol p)⁻¹ :=
  (inv_eq_right_inv <| by rw [← hT.blochSymbol_mul, mul_nonsing_inv T hdet, blochSymbol_one]).symm

end Square

/-! ### Quadratic forms -/

section QuadraticForm

variable [Fintype m]

/-- **The form of a torus-invariant matrix between Bloch waves**: `⟨w_p(c), T w_q(d)⟩` is
`M^d ⟨c, T̂_q d⟩` if `p = q`, and `0` otherwise. -/
theorem IsTorusInvariant.star_blochWave_dotProduct_mulVec_blochWave [Fintype m']
    {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ} (hT : T.IsTorusInvariant)
    (p q : ι → ZMod M) (c : m → ℂ) (d : m' → ℂ) :
    star (blochWave p c) ⬝ᵥ (T *ᵥ blochWave q d) =
      if p = q then (M : ℂ) ^ Fintype.card ι * (star c ⬝ᵥ (T.blochSymbol q *ᵥ d)) else 0 := by
  rw [hT.mulVec_blochWave, star_blochWave_dotProduct_blochWave]

/-- `⟨w_p(c), T w_p(c)⟩ = M^d ⟨c, T̂_p c⟩`. -/
theorem IsTorusInvariant.star_blochWave_dotProduct_mulVec_blochWave_self
    {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ} (hT : T.IsTorusInvariant)
    (p : ι → ZMod M) (c : m → ℂ) :
    star (blochWave p c) ⬝ᵥ (T *ᵥ blochWave p c) =
      (M : ℂ) ^ Fintype.card ι * (star c ⬝ᵥ (T.blochSymbol p *ᵥ c)) := by
  rw [hT.star_blochWave_dotProduct_mulVec_blochWave, ite_eq_left rfl]

/-- **Plancherel for a torus-invariant matrix**: `M^d ⟨v, T w⟩ = ∑_p ⟨v̂_p, T̂_p ŵ_p⟩`. -/
theorem IsTorusInvariant.pow_mul_star_dotProduct_mulVec [Fintype m']
    {T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ} (hT : T.IsTorusInvariant)
    (v : (ι → ZMod M) × m → ℂ) (w : (ι → ZMod M) × m' → ℂ) :
    (M : ℂ) ^ Fintype.card ι * (star v ⬝ᵥ (T *ᵥ w)) =
      ∑ p, star (blochCoeff v p) ⬝ᵥ (T.blochSymbol p *ᵥ blochCoeff w p) := by
  rw [← sum_star_blochCoeff_dotProduct]
  simp only [hT.blochCoeff_mulVec]

variable {S T : Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m) ℂ} {γ : ℝ}

/-- **Quadratic-form inequalities pass to the Bloch symbols**: if
`γ Re ⟨v, S v⟩ ≤ Re ⟨v, T v⟩` for every field `v`, then `γ Re ⟨c, Ŝ_p c⟩ ≤ Re ⟨c, T̂_p c⟩` for
every momentum `p` and every `c`. -/
theorem IsTorusInvariant.mul_re_dotProduct_blochSymbol_mulVec_le (hS : S.IsTorusInvariant)
    (hT : T.IsTorusInvariant)
    (h : ∀ v, γ * RCLike.re (star v ⬝ᵥ (S *ᵥ v)) ≤ RCLike.re (star v ⬝ᵥ (T *ᵥ v)))
    (p : ι → ZMod M) (c : m → ℂ) :
    γ * RCLike.re (star c ⬝ᵥ (S.blochSymbol p *ᵥ c)) ≤
      RCLike.re (star c ⬝ᵥ (T.blochSymbol p *ᵥ c)) := by
  have e (z : ℂ) : RCLike.re ((M : ℂ) ^ Fintype.card ι * z) =
      (M : ℝ) ^ Fintype.card ι * RCLike.re z := by
    rw [RCLike.re_to_complex, RCLike.re_to_complex, ← Complex.re_ofReal_mul]
    push_cast
    rfl
  have hv := h (blochWave p c)
  rw [hS.star_blochWave_dotProduct_mulVec_blochWave_self,
    hT.star_blochWave_dotProduct_mulVec_blochWave_self, e, e, mul_left_comm] at hv
  exact le_of_mul_le_mul_left hv (pow_pos (Nat.cast_pos.2 (NeZero.pos M)) _)

/-- **Quadratic-form inequalities follow from the Bloch symbols**: if
`γ Re ⟨c, Ŝ_p c⟩ ≤ Re ⟨c, T̂_p c⟩` for every momentum `p` and every `c`, then
`γ Re ⟨v, S v⟩ ≤ Re ⟨v, T v⟩` for every field `v`. -/
theorem IsTorusInvariant.mul_re_dotProduct_mulVec_le_of_blochSymbol (hS : S.IsTorusInvariant)
    (hT : T.IsTorusInvariant)
    (h : ∀ p c, γ * RCLike.re (star c ⬝ᵥ (S.blochSymbol p *ᵥ c)) ≤
      RCLike.re (star c ⬝ᵥ (T.blochSymbol p *ᵥ c)))
    (v : (ι → ZMod M) × m → ℂ) :
    γ * RCLike.re (star v ⬝ᵥ (S *ᵥ v)) ≤ RCLike.re (star v ⬝ᵥ (T *ᵥ v)) := by
  have e (z : ℂ) : RCLike.re ((M : ℂ) ^ Fintype.card ι * z) =
      (M : ℝ) ^ Fintype.card ι * RCLike.re z := by
    rw [RCLike.re_to_complex, RCLike.re_to_complex, ← Complex.re_ofReal_mul]
    push_cast
    rfl
  have hS' := congrArg RCLike.re (hS.pow_mul_star_dotProduct_mulVec v v)
  have hT' := congrArg RCLike.re (hT.pow_mul_star_dotProduct_mulVec v v)
  rw [e, map_sum] at hS' hT'
  refine le_of_mul_le_mul_left ?_ (pow_pos (Nat.cast_pos.2 (NeZero.pos M)) (Fintype.card ι))
  rw [mul_left_comm, hS', hT', mul_sum]
  exact sum_le_sum fun p _ ↦ h p _

/-- **The Bloch decomposition of quadratic-form inequalities**: for torus-invariant `S`, `T`,
`γ Re ⟨v, S v⟩ ≤ Re ⟨v, T v⟩` for every field `v` iff `γ Re ⟨c, Ŝ_p c⟩ ≤ Re ⟨c, T̂_p c⟩` for
every momentum `p` and every `c`. -/
theorem IsTorusInvariant.forall_mul_re_dotProduct_mulVec_le_iff (hS : S.IsTorusInvariant)
    (hT : T.IsTorusInvariant) :
    (∀ v, γ * RCLike.re (star v ⬝ᵥ (S *ᵥ v)) ≤ RCLike.re (star v ⬝ᵥ (T *ᵥ v))) ↔
      ∀ p c, γ * RCLike.re (star c ⬝ᵥ (S.blochSymbol p *ᵥ c)) ≤
        RCLike.re (star c ⬝ᵥ (T.blochSymbol p *ᵥ c)) :=
  ⟨hS.mul_re_dotProduct_blochSymbol_mulVec_le hT, hS.mul_re_dotProduct_mulVec_le_of_blochSymbol hT⟩

end QuadraticForm

end Matrix

/-! ### Periodization of finitely supported reduced kernels -/

namespace MagneticKernel

open Matrix ZMod

variable {ι : Type*} [Fintype ι] {M : ℕ} {m m' : Type*}

/-- **The periodization** of a finitely supported reduced kernel `k` on `ℤ^ι` to the torus
`(ℤ/M)^ι`: the matrix with entries `∑_{v ≡ x - y mod M} k(v) i j`. -/
noncomputable def periodize (M : ℕ) (k : (ι → ℤ) →₀ Matrix m m' ℂ) :
    Matrix ((ι → ZMod M) × m) ((ι → ZMod M) × m') ℂ :=
  of fun xi yj ↦ ∑ v ∈ k.support with (fun a ↦ (v a : ZMod M)) = xi.1 - yj.1, k v xi.2 yj.2

theorem periodize_apply (k : (ι → ℤ) →₀ Matrix m m' ℂ) (x y : ι → ZMod M) (i : m) (j : m') :
    periodize M k (x, i) (y, j) =
      ∑ v ∈ k.support with (fun a ↦ (v a : ZMod M)) = x - y, k v i j :=
  rfl

/-- The periodization of a reduced kernel is torus invariant. -/
theorem isTorusInvariant_periodize (k : (ι → ℤ) →₀ Matrix m m' ℂ) :
    (periodize M k).IsTorusInvariant := by
  intro x y z i j
  simp only [periodize_apply, add_sub_add_right_eq_sub]

variable [NeZero M]

/-- On the image of `v ∈ ℤ^ι` in the torus, `\bar e_p(v) = e^{-iκ·v}` at the momentum
`κ = 2π p / M`. -/
theorem star_torusChar_intCast (p : ι → ZMod M) (v : ι → ℤ) :
    star (torusChar M p fun a ↦ (v a : ZMod M)) =
      exp (-(dotInt (fun a ↦ 2 * π * (p a).val / M) v : ℂ) * I) := by
  have h : torusChar M p (fun a ↦ (v a : ZMod M)) =
      exp ((dotInt (fun a ↦ 2 * π * (p a).val / M) v : ℂ) * I) := by
    simp only [torusChar, dotInt]
    rw [Complex.ofReal_sum, sum_mul, Complex.exp_sum]
    refine prod_congr rfl fun μ _ ↦ ?_
    conv_lhs => rw [← natCast_zmod_val (p μ), ← Int.cast_natCast]
    rw [AddChar.zmod_intCast, Circle.coe_exp]
    congr 1
    push_cast
    ring
  rw [h, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem sum_star_torusChar_mul_periodize_apply [DecidableEq ι]
    (k : (ι → ℤ) →₀ Matrix m m' ℂ) (p : ι → ZMod M) (i : m) (j : m') :
    ∑ x, star (torusChar M p x) * periodize M k (x, i) (0, j) =
      ∑ v ∈ k.support, star (torusChar M p fun a ↦ (v a : ZMod M)) * k v i j := by
  simp only [periodize_apply, sub_zero, mul_sum]
  rw [← sum_fiberwise k.support (fun v a ↦ (v a : ZMod M))]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun v hv ↦ ?_
  rw [(mem_filter.1 hv).2]

/-- **The Bloch symbol of a periodized kernel** is the symbol `∑_v e^{-iκ·v} k(v)` at the
momentum `κ = 2π p / M`. -/
theorem blochSymbol_periodize_eq_sum [DecidableEq ι] (k : (ι → ℤ) →₀ Matrix m m' ℂ)
    (p : ι → ZMod M) : (periodize M k).blochSymbol p =
      ∑ v ∈ k.support, monoSymbol v (k v) (fun a ↦ 2 * π * (p a).val / M) := by
  ext i j
  rw [blochSymbol_apply, sum_star_torusChar_mul_periodize_apply, Matrix.sum_apply]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [star_torusChar_intCast, monoSymbol, Matrix.smul_apply, smul_eq_mul]

/-- **The Bloch symbol of a periodized kernel** is the symbol `MagneticKernel.symb` at the
momentum `κ = 2π p / M`, for every `M`. -/
theorem blochSymbol_periodize [DecidableEq ι] {n : Type*} (k : (ι → ℤ) →₀ Matrix n n ℂ)
    (p : ι → ZMod M) :
    (periodize M k).blochSymbol p = symb k (fun a ↦ 2 * π * (p a).val / M) :=
  blochSymbol_periodize_eq_sum k p

/-- **Periodization respects products**: the periodization of the convolution `k ⋆ l` is the
product of the periodizations. -/
theorem periodize_wconv_one [DecidableEq ι] {n : Type*} [Fintype n]
    (k l : (ι → ℤ) →₀ Matrix n n ℂ) :
    periodize M (wconv 1 k l) = periodize M k * periodize M l := by
  refine (isTorusInvariant_periodize _).ext_blochSymbol
    ((isTorusInvariant_periodize k).mul (isTorusInvariant_periodize l)) fun p ↦ ?_
  rw [(isTorusInvariant_periodize k).blochSymbol_mul, blochSymbol_periodize, blochSymbol_periodize,
    blochSymbol_periodize, symb_wconv, symb, symbOn, symb, symbOn, sum_mul_sum]
  simp only [Pi.one_apply, one_smul]

end MagneticKernel

/-! ### Density of the torus momenta -/

namespace Continuous

variable {ι : Type*}

/-- **The torus momenta are dense in the Brillouin zone**: a continuous function on `ℝ^ι` that is
nonnegative at the momenta `2π p / M` of every torus `(ℤ/M)^ι` is nonnegative on `[0, 2π)^ι`. -/
theorem nonneg_of_forall_torusMomentum_of_mem_Ico {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    (h : ∀ (M : ℕ) [NeZero M] (p : ι → ZMod M), 0 ≤ f fun a ↦ 2 * π * (p a).val / M)
    {κ : ι → ℝ} (hκ : ∀ a, κ a ∈ Set.Ico 0 (2 * π)) : 0 ≤ f κ := by
  have hπ : 0 < 2 * π := Real.two_pi_pos
  let q : ℕ → ι → ℕ := fun N a ↦ ⌊κ a * (N + 1) / (2 * π)⌋₊
  have hy (N : ℕ) (a : ι) : 0 ≤ κ a * (N + 1) / (2 * π) :=
    div_nonneg (mul_nonneg (hκ a).1 (by positivity)) hπ.le
  have hq (N : ℕ) (a : ι) : q N a < N + 1 := by
    have h1 : κ a * (N + 1) / (2 * π) < ((N + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ hπ]
      push_cast
      nlinarith [(hκ a).2]
    exact (Nat.floor_lt (hy N a)).2 h1
  have hlim : Filter.Tendsto (fun N : ℕ ↦ fun a ↦ 2 * π * (q N a : ℝ) / ((N : ℝ) + 1))
      Filter.atTop (nhds κ) := by
    refine tendsto_pi_nhds.2 fun a ↦ ?_
    have hlow : Filter.Tendsto (fun N : ℕ ↦ κ a - 2 * π * (1 / ((N : ℝ) + 1))) Filter.atTop
        (nhds (κ a)) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
        (2 * π))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun N ↦ ?_)
      fun N ↦ ?_
    · have h1 : κ a * (N + 1) / (2 * π) < (q N a : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [div_lt_iff₀ hπ] at h1
      change κ a - 2 * π * (1 / ((N : ℝ) + 1)) ≤ 2 * π * (q N a : ℝ) / ((N : ℝ) + 1)
      rw [mul_one_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
      linarith
    · have h1 : (q N a : ℝ) ≤ κ a * (N + 1) / (2 * π) := Nat.floor_le (hy N a)
      rw [le_div_iff₀ hπ] at h1
      change 2 * π * (q N a : ℝ) / ((N : ℝ) + 1) ≤ κ a
      rw [div_le_iff₀ (by positivity)]
      linarith
  refine ge_of_tendsto' ((hf.tendsto κ).comp hlim) fun N ↦ ?_
  have h' := h (N + 1) fun a ↦ (q N a : ZMod (N + 1))
  simp only [ZMod.val_natCast_of_lt (hq N _)] at h'
  simpa using h'

/-- **The torus momenta determine periodic continuous functions**: a continuous `2π`-periodic
function on `ℝ^ι` that is nonnegative at the momenta `2π p / M` of every torus `(ℤ/M)^ι` is
nonnegative. -/
theorem nonneg_of_forall_torusMomentum [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Continuous f)
    (hper : ∀ (a : ι) (κ : ι → ℝ), f (κ + Pi.single a (2 * π)) = f κ)
    (h : ∀ (M : ℕ) [NeZero M] (p : ι → ZMod M), 0 ≤ f fun a ↦ 2 * π * (p a).val / M)
    (κ : ι → ℝ) : 0 ≤ f κ := by
  have := Fintype.ofFinite ι
  have hπ : 0 < 2 * π := Real.two_pi_pos
  have hp : Function.Periodic f (∑ a, toIcoDiv hπ 0 (κ a) • Pi.single a (2 * π)) :=
    Finset.sum_induction _ (Function.Periodic f) (fun _ _ h₁ h₂ ↦ h₁.add_period h₂)
      (fun x ↦ by rw [add_zero]) fun a _ ↦ Function.Periodic.zsmul (hper a) _
  have hκ : κ = (fun a ↦ toIcoMod hπ 0 (κ a)) +
      ∑ a, toIcoDiv hπ 0 (κ a) • Pi.single a (2 * π) := by
    funext b
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite,
      smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [toIcoMod_add_toIcoDiv_zsmul]
  rw [hκ, hp]
  exact hf.nonneg_of_forall_torusMomentum_of_mem_Ico h fun a ↦ by
    simpa using toIcoMod_mem_Ico hπ 0 (κ a)

end Continuous

namespace Matrix

variable {ι : Type*} [Finite ι] [DecidableEq ι] {m : Type*} [Fintype m]

/-- **Quadratic-form inequalities of periodic symbols from the torus momenta**: if
`κ ↦ Re ⟨c, A(κ) c⟩` and `κ ↦ Re ⟨c, B(κ) c⟩` are continuous for every `c`, `A` and `B` are
`2π`-periodic, and `γ Re ⟨c, B(κ) c⟩ ≤ Re ⟨c, A(κ) c⟩` at the momenta `κ = 2π p / M` of every
torus, then it holds at every `κ`. -/
theorem mul_re_dotProduct_mulVec_le_of_forall_torusMomentum {A B : (ι → ℝ) → Matrix m m ℂ}
    {γ : ℝ} (hA : ∀ c, Continuous fun κ ↦ RCLike.re (star c ⬝ᵥ (A κ *ᵥ c)))
    (hB : ∀ c, Continuous fun κ ↦ RCLike.re (star c ⬝ᵥ (B κ *ᵥ c)))
    (hpA : ∀ (a : ι) (κ : ι → ℝ), A (κ + Pi.single a (2 * π)) = A κ)
    (hpB : ∀ (a : ι) (κ : ι → ℝ), B (κ + Pi.single a (2 * π)) = B κ)
    (h : ∀ (M : ℕ) [NeZero M] (p : ι → ZMod M) (c : m → ℂ),
      γ * RCLike.re (star c ⬝ᵥ (B (fun a ↦ 2 * π * (p a).val / M) *ᵥ c)) ≤
        RCLike.re (star c ⬝ᵥ (A (fun a ↦ 2 * π * (p a).val / M) *ᵥ c)))
    (κ : ι → ℝ) (c : m → ℂ) :
    γ * RCLike.re (star c ⬝ᵥ (B κ *ᵥ c)) ≤ RCLike.re (star c ⬝ᵥ (A κ *ᵥ c)) :=
  sub_nonneg.1 <| ((hA c).sub (continuous_const.mul (hB c))).nonneg_of_forall_torusMomentum
    (fun a κ ↦ by simp only [Pi.sub_apply, Pi.mul_apply, hpA, hpB])
    (fun M _ p ↦ sub_nonneg.2 (h M p c)) κ

end Matrix

namespace MagneticKernel

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n]

omit [Fintype n] in
/-- The symbol of a finitely supported reduced kernel is `2π`-periodic in each coordinate. -/
theorem symb_add_single_two_pi (k : (ι → ℤ) →₀ Matrix n n ℂ) (a : ι) (κ : ι → ℝ) :
    symb k (κ + Pi.single a (2 * π)) = symb k κ :=
  sum_congr rfl fun v _ ↦ monoSymbol_add_single_two_pi v (k v) a κ

/-- **Quadratic-form inequalities of symbols from the tori**: if
`γ Re ⟨v, S_M v⟩ ≤ Re ⟨v, T_M v⟩` for the periodizations `S_M`, `T_M` of `k_S`, `k_T` on every
torus `(ℤ/M)^ι`, then `γ Re ⟨c, k̂_S(κ) c⟩ ≤ Re ⟨c, k̂_T(κ) c⟩` at every momentum `κ`. -/
theorem mul_re_dotProduct_symb_mulVec_le {kS kT : (ι → ℤ) →₀ Matrix n n ℂ} {γ : ℝ}
    (h : ∀ (M : ℕ) [NeZero M] (v : (ι → ZMod M) × n → ℂ),
      γ * RCLike.re (star v ⬝ᵥ (periodize M kS *ᵥ v)) ≤
        RCLike.re (star v ⬝ᵥ (periodize M kT *ᵥ v)))
    (κ : ι → ℝ) (c : n → ℂ) :
    γ * RCLike.re (star c ⬝ᵥ (symb kS κ *ᵥ c)) ≤ RCLike.re (star c ⬝ᵥ (symb kT κ *ᵥ c)) := by
  have hcont (k : (ι → ℤ) →₀ Matrix n n ℂ) (c : n → ℂ) :
      Continuous fun κ ↦ RCLike.re (star c ⬝ᵥ (symb k κ *ᵥ c)) := by
    have : Continuous (symb k) :=
      continuous_finsetSum _ fun v _ ↦ continuous_monoSymbol v (k v)
    fun_prop
  refine mul_re_dotProduct_mulVec_le_of_forall_torusMomentum (hcont kT) (hcont kS)
    (symb_add_single_two_pi kT) (symb_add_single_two_pi kS) (fun M _ p c ↦ ?_) κ c
  rw [← blochSymbol_periodize, ← blochSymbol_periodize]
  exact (isTorusInvariant_periodize kS).mul_re_dotProduct_blochSymbol_mulVec_le
    (isTorusInvariant_periodize kT) (h M) p c

/-- **Quadratic-form inequalities on the tori from the symbols**: if
`γ Re ⟨c, k̂_S(κ) c⟩ ≤ Re ⟨c, k̂_T(κ) c⟩` at every momentum `κ`, then
`γ Re ⟨v, S_M v⟩ ≤ Re ⟨v, T_M v⟩` for the periodizations on every torus `(ℤ/M)^ι`. -/
theorem mul_re_dotProduct_periodize_mulVec_le {kS kT : (ι → ℤ) →₀ Matrix n n ℂ} {γ : ℝ}
    (h : ∀ κ c, γ * RCLike.re (star c ⬝ᵥ (symb kS κ *ᵥ c)) ≤
      RCLike.re (star c ⬝ᵥ (symb kT κ *ᵥ c)))
    (M : ℕ) [NeZero M] (v : (ι → ZMod M) × n → ℂ) :
    γ * RCLike.re (star v ⬝ᵥ (periodize M kS *ᵥ v)) ≤
      RCLike.re (star v ⬝ᵥ (periodize M kT *ᵥ v)) :=
  (isTorusInvariant_periodize kS).mul_re_dotProduct_mulVec_le_of_blochSymbol
    (isTorusInvariant_periodize kT) (fun p c ↦ by
      rw [blochSymbol_periodize, blochSymbol_periodize]
      exact h _ c) v

/-- **The Bloch transfer for reduced kernels**: `γ Re ⟨v, S_M v⟩ ≤ Re ⟨v, T_M v⟩` for the
periodizations on every torus iff `γ Re ⟨c, k̂_S(κ) c⟩ ≤ Re ⟨c, k̂_T(κ) c⟩` at every momentum. -/
theorem forall_mul_re_dotProduct_periodize_mulVec_le_iff {kS kT : (ι → ℤ) →₀ Matrix n n ℂ}
    {γ : ℝ} :
    (∀ (M : ℕ) [NeZero M] (v : (ι → ZMod M) × n → ℂ),
      γ * RCLike.re (star v ⬝ᵥ (periodize M kS *ᵥ v)) ≤
        RCLike.re (star v ⬝ᵥ (periodize M kT *ᵥ v))) ↔
      ∀ κ c, γ * RCLike.re (star c ⬝ᵥ (symb kS κ *ᵥ c)) ≤
        RCLike.re (star c ⬝ᵥ (symb kT κ *ᵥ c)) :=
  ⟨mul_re_dotProduct_symb_mulVec_le, fun h M _ ↦ mul_re_dotProduct_periodize_mulVec_le h M⟩

end MagneticKernel
