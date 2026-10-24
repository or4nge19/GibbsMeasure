/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.BlockBloch

/-!
# Block-periodic stencils are periodized reduced kernels

A block-periodic operator from the fine torus `(ℤ/ℓN)^ι` to the coarse torus `(ℤ/N)^ι` given
by a finite **stencil** `G : ℤ^ι →₀ Matrix m κ ℂ`, `(T A)(z, i) = ∑_X G(X)_{ij} A(ℓ z + X, j)`
(`MagneticKernel.stencilMatrix`, action `MagneticKernel.stencilMatrix_mulVec`), read on the block
chart `x = ℓ y + r` of its columns (`ZMod.fineEquiv`), is the periodization
(`MagneticKernel.periodize`) of the reduced kernel of the coarse lattice
`v ↦ ((i, (r, j)) ↦ G(r - ℓ v)_{ij})` (`MagneticKernel.blockKernel`), for every `N`
(`MagneticKernel.periodize_blockKernel`). Hence its Bloch symbols at the coarse momenta `p` are
the symbol of `blockKernel ℓ G` at `2π p / N` (`MagneticKernel.blochSymbol_periodize_eq_sum`),
uniformly in the torus: the finite tori and the lattice `ℤ^ι` carry one symbol. A fine-to-fine
block-periodic operator is the case `m = (ℤ/ℓ)^ι × m'` with rows on the block chart.

* `ZMod.natCast_mul_val_add_intCast_eq_iff`: `ℓ z + X ≡ ℓ y + r (mod ℓN)` iff `X mod ℓ = r`
  and `-⌊X/ℓ⌋ ≡ z - y (mod N)`.
* `MagneticKernel.sum_sum_single_mul`: stencils given as finite sums of single positions.
-/

@[expose] public section

open Finset Matrix ZMod Complex

namespace ZMod

variable {ℓ N : ℕ} [NeZero ℓ] [NeZero N]

/-- **The block chart of an integer position**: `ℓ z + X ≡ ℓ y + r` in `ℤ/ℓN` iff
`X mod ℓ = r` and `-⌊X / ℓ⌋ ≡ z - y` in `ℤ/N`. -/
theorem natCast_mul_val_add_intCast_eq_iff (z y : ZMod N) (r : ZMod ℓ) (X : ℤ) :
    ((ℓ * z.val : ℕ) : ZMod (ℓ * N)) + (X : ZMod (ℓ * N)) = (blockEquiv ℓ N).symm (y, r) ↔
      X % ℓ = r.val ∧ ((-(X / ℓ) : ℤ) : ZMod N) = z - y := by
  have hℓ : (0 : ℤ) < ℓ := by exact_mod_cast NeZero.pos ℓ
  have hr := r.val_lt
  have hX : X % ℓ + ℓ * (X / ℓ) = X := by linarith [Int.emod_add_ediv_mul X ℓ]
  have hs0 := Int.emod_nonneg X hℓ.ne'
  have hsl := Int.emod_lt_of_pos X hℓ
  rw [blockEquiv_symm_apply, show ((ℓ * z.val : ℕ) : ZMod (ℓ * N)) + (X : ZMod (ℓ * N)) =
      (((ℓ * z.val : ℕ) : ℤ) + X : ℤ) by push_cast; ring,
    show ((ℓ * y.val + r.val : ℕ) : ZMod (ℓ * N)) = (((ℓ * y.val + r.val : ℕ) : ℤ) : ZMod (ℓ * N))
      by push_cast; ring, intCast_eq_intCast_iff_dvd_sub]
  have hz : z - y = (((z.val : ℤ) - y.val : ℤ) : ZMod N) := by push_cast; simp
  rw [hz, intCast_eq_intCast_iff_dvd_sub]
  push_cast
  constructor
  · rintro ⟨c, hc⟩
    have hdiv : (ℓ : ℤ) ∣ (r.val : ℤ) - X % ℓ := ⟨c * N - y.val + z.val + X / ℓ, by
      linear_combination hc - hX⟩
    have hrs : X % ℓ = r.val := by
      obtain ⟨e, he⟩ := hdiv
      have : e = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · nlinarith
        · nlinarith
      rw [this, mul_zero] at he
      linarith
    refine ⟨hrs, ⟨-c, ?_⟩⟩
    have h2 : (ℓ : ℤ) * (y.val - z.val - X / ℓ) = ℓ * (N * c) := by
      linear_combination hc - hX + hrs
    have h3 := mul_left_cancel₀ hℓ.ne' h2
    linear_combination -h3
  · rintro ⟨hrs, c, hc⟩
    refine ⟨-c, ?_⟩
    linear_combination (-(ℓ : ℤ)) * hc + hX - hrs

/-- The integer position `r - ℓ v`, `0 ≤ r < ℓ`, has quotient `-v` and remainder `r`. -/
theorem intCast_val_sub_mul_ediv (r : ZMod ℓ) (v : ℤ) : ((r.val : ℤ) - ℓ * v) / ℓ = -v := by
  have hℓ : (ℓ : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_ediv_left _ _ hℓ,
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast r.val_lt), zero_add]

theorem intCast_val_sub_mul_emod (r : ZMod ℓ) (v : ℤ) : ((r.val : ℤ) - ℓ * v) % ℓ = r.val := by
  rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast r.val_lt)]

end ZMod

namespace MagneticKernel

variable {ι : Type*} [Fintype ι] {ℓ N : ℕ} [NeZero ℓ] [NeZero N] {m κ : Type*}

variable (ℓ) in
/-- **The block kernel of a stencil**: the reduced kernel of the coarse lattice `ℓ ℤ^ι` with
target fibre `(ℤ/ℓ)^ι × κ`, `v ↦ ((i, (r, j)) ↦ G(r - ℓ v)_{ij})`, of the stencil
`G : ℤ^ι →₀ Matrix m κ ℂ` from a coarse site to the fine positions relative to its corner. -/
noncomputable def blockKernel (G : (ι → ℤ) →₀ Matrix m κ ℂ) :
    (ι → ℤ) →₀ Matrix m ((ι → ZMod ℓ) × κ) ℂ :=
  Finsupp.onFinset (G.support.image fun X a ↦ -(X a / ℓ))
    (fun v ↦ of fun i rj ↦ G (fun a ↦ ((rj.1 a).val : ℤ) - ℓ * v a) i rj.2) (by
      intro v hv
      classical
      obtain ⟨i, ⟨r, j⟩, h⟩ : ∃ (i : m) (rj : (ι → ZMod ℓ) × κ),
          G (fun a ↦ ((rj.1 a).val : ℤ) - ℓ * v a) i rj.2 ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hv (Matrix.ext fun i rj ↦ hc i rj)
      refine mem_image.2 ⟨_, Finsupp.mem_support_iff.2 fun h0 ↦ h (by rw [h0]; rfl), ?_⟩
      funext a
      rw [ZMod.intCast_val_sub_mul_ediv, neg_neg])

theorem blockKernel_apply (G : (ι → ℤ) →₀ Matrix m κ ℂ) (v : ι → ℤ) (i : m)
    (r : ι → ZMod ℓ) (j : κ) :
    blockKernel ℓ G v i (r, j) = G (fun a ↦ ((r a).val : ℤ) - ℓ * v a) i j :=
  rfl

variable (ℓ N) in
/-- **The block-periodic operator of a stencil** on the torus `(ℤ/ℓN)^ι`, with rows on the coarse
torus `(ℤ/N)^ι`: `(T A)(z, i) = ∑_X G(X)_{ij} A(ℓ z + X, j)`. -/
noncomputable def stencilMatrix (G : (ι → ℤ) →₀ Matrix m κ ℂ) :
    Matrix ((ι → ZMod N) × m) ((ι → ZMod (ℓ * N)) × κ) ℂ :=
  of fun zi xj ↦ ∑ X ∈ G.support with
    (fun a ↦ ((ℓ * (zi.1 a).val : ℕ) : ZMod (ℓ * N)) + (X a : ZMod (ℓ * N))) = xj.1,
      G X zi.2 xj.2

omit [NeZero ℓ] [NeZero N] in
theorem stencilMatrix_apply (G : (ι → ℤ) →₀ Matrix m κ ℂ) (z : ι → ZMod N) (i : m)
    (x : ι → ZMod (ℓ * N)) (j : κ) :
    stencilMatrix ℓ N G (z, i) (x, j) = ∑ X ∈ G.support with
      (fun a ↦ ((ℓ * (z a).val : ℕ) : ZMod (ℓ * N)) + (X a : ZMod (ℓ * N))) = x, G X i j :=
  rfl

/-- **A block-periodic stencil is the periodization of its block kernel**: read on the block
chart of its columns, the operator of `G` on `(ℤ/ℓN)^ι` is the periodization to `(ℤ/N)^ι` of
`blockKernel ℓ G`, for every `N`. -/
theorem periodize_blockKernel (G : (ι → ℤ) →₀ Matrix m κ ℂ) :
    periodize N (blockKernel ℓ G) =
      (stencilMatrix ℓ N G).submatrix id (ZMod.fineEquiv ℓ N ι κ).symm := by
  ext ⟨z, i⟩ ⟨y, ⟨r, j⟩⟩
  rw [periodize_apply, submatrix_apply, id, ZMod.fineEquiv_symm_apply, stencilMatrix_apply]
  have hcond (X : ι → ℤ) :
      (fun a ↦ ((ℓ * (z a).val : ℕ) : ZMod (ℓ * N)) + (X a : ZMod (ℓ * N))) =
        (ZMod.piBlockEquiv ℓ N ι).symm (y, r) ↔
      (∀ a, X a % ℓ = (r a).val) ∧ (fun a ↦ ((-(X a / ℓ) : ℤ) : ZMod N)) = z - y := by
    simp only [funext_iff, ZMod.piBlockEquiv_symm_apply, ZMod.natCast_mul_val_add_intCast_eq_iff,
      Pi.sub_apply]
    exact forall_and
  refine Finset.sum_bij_ne_zero (fun v _ _ a ↦ ((r a).val : ℤ) - ℓ * v a) ?_ ?_ ?_ ?_
  · intro v hv hne
    rw [mem_filter] at hv ⊢
    refine ⟨Finsupp.mem_support_iff.2 fun h0 ↦ hne (by rw [blockKernel_apply, h0]; rfl),
      (hcond _).2 ⟨fun a ↦ ZMod.intCast_val_sub_mul_emod _ _, ?_⟩⟩
    rw [← hv.2]
    funext a
    rw [ZMod.intCast_val_sub_mul_ediv, neg_neg]
  · intro v _ _ v' _ _ h
    have hℓ : (ℓ : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
    funext a
    have := congrFun h a
    exact mul_left_cancel₀ hℓ (by linarith)
  · intro X hX hne
    rw [mem_filter, hcond] at hX
    have hXe (a : ι) : X a = ((r a).val : ℤ) - ℓ * (-(X a / ℓ)) := by
      have := Int.emod_add_ediv_mul (X a) ℓ
      rw [hX.2.1 a] at this
      linarith
    have hX' : (fun a ↦ ((r a).val : ℤ) - ℓ * (-(X a / ℓ))) = X := funext fun a ↦ (hXe a).symm
    refine ⟨fun a ↦ -(X a / ℓ), mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h0 ↦ hne ?_, ?_⟩,
      ?_, hX'⟩
    · have := congrFun (congrFun h0 i) (r, j)
      rwa [blockKernel_apply, hX'] at this
    · rw [← hX.2.2]
    · intro h0
      apply hne
      rwa [blockKernel_apply, hX'] at h0
  · intro v _ _
    rfl

/-- **The action of a stencil**: `(T w)(z, i) = ∑_X ∑_j G(X)_{ij} w(ℓ z + X, j)`. -/
theorem stencilMatrix_mulVec [Fintype κ] [DecidableEq ι] (G : (ι → ℤ) →₀ Matrix m κ ℂ)
    (w : (ι → ZMod (ℓ * N)) × κ → ℂ) (z : ι → ZMod N) (i : m) :
    (stencilMatrix ℓ N G *ᵥ w) (z, i) = G.sum fun X M ↦ ∑ j, M i j *
      w ((fun a ↦ ((ℓ * (z a).val : ℕ) : ZMod (ℓ * N)) + (X a : ZMod (ℓ * N))), j) := by
  classical
  set pos : (ι → ℤ) → ι → ZMod (ℓ * N) :=
    fun X a ↦ ((ℓ * (z a).val : ℕ) : ZMod (ℓ * N)) + (X a : ZMod (ℓ * N))
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, stencilMatrix_apply, Finsupp.sum,
    sum_filter, ite_mul, zero_mul, sum_mul]
  calc ∑ x, ∑ j, ∑ X ∈ G.support, (if pos X = x then G X i j * w (x, j) else 0)
      = ∑ j, ∑ X ∈ G.support, ∑ x, (if pos X = x then G X i j * w (x, j) else 0) := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ sum_comm
    _ = ∑ X ∈ G.support, ∑ j, G X i j * w (pos X, j) := by
        rw [sum_comm]
        exact sum_congr rfl fun X _ ↦ sum_congr rfl fun j _ ↦ by rw [sum_ite_eq]; simp

omit [Fintype ι] in
/-- **The stencil sum of a finite sum of single stencils**: for `G = ∑_b δ_{pos b} M_b`,
`∑_X ∑_j G(X)_{ij} f(X, j) = ∑_b ∑_j (M_b)_{ij} f(pos b, j)`. -/
theorem sum_sum_single_mul [Fintype κ] {β : Type*} (s : Finset β) (pos : β → ι → ℤ)
    (M : β → Matrix m κ ℂ) (i : m) (f : (ι → ℤ) → κ → ℂ) :
    (∑ b ∈ s, Finsupp.single (pos b) (M b)).sum (fun X A ↦ ∑ j, A i j * f X j) =
      ∑ b ∈ s, ∑ j, M b i j * f (pos b) j := by
  classical
  rw [← Finsupp.sum_finsetSum_index (fun X ↦ by simp)
    (fun X A B ↦ by simp [add_mul, Finset.sum_add_distrib])]
  exact sum_congr rfl fun b _ ↦ Finsupp.sum_single_index (by simp)

omit [Fintype ι] in
/-- `sum_sum_single_mul` with a scalar weight on the positions. -/
theorem sum_sum_single_mul_apply {β : Type*} (s : Finset β) (pos : β → ι → ℤ)
    (M : β → Matrix m κ ℂ) (i : m) (j : κ) (c : (ι → ℤ) → ℂ) :
    (∑ b ∈ s, Finsupp.single (pos b) (M b)).sum (fun X A ↦ c X * A i j) =
      ∑ b ∈ s, c (pos b) * M b i j := by
  classical
  rw [← Finsupp.sum_finsetSum_index (fun X ↦ by simp) (fun X A B ↦ by simp [mul_add])]
  exact sum_congr rfl fun b _ ↦ Finsupp.sum_single_index (by simp)

variable (ℓ) in
/-- **The symbol of the block kernel** of a stencil at the coarse momentum `K`,
`∑_v e^{-iK·v} k(v)`, `k = blockKernel ℓ G`. -/
noncomputable def blockKernelSymbol (G : (ι → ℤ) →₀ Matrix m κ ℂ) (K : ι → ℝ) :
    Matrix m ((ι → ZMod ℓ) × κ) ℂ :=
  ∑ v ∈ (blockKernel ℓ G).support, monoSymbol v (blockKernel ℓ G v) K

/-- **The symbol of a block kernel is the corner fold of its stencil**: at the coarse momentum
`K`, `(∑_v e^{-iK·v} k(v))_{i,(r,j)} = ∑_{X ≡ r (mod ℓ)} e^{iK·⌊X/ℓ⌋} G(X)_{ij}`. -/
theorem blockKernelSymbol_apply (G : (ι → ℤ) →₀ Matrix m κ ℂ) (K : ι → ℝ) (i : m)
    (r : ι → ZMod ℓ) (j : κ) :
    blockKernelSymbol ℓ G K i (r, j) =
      G.sum fun X A ↦ (if ∀ a, X a % ℓ = (r a).val then
        exp ((dotInt K (fun a ↦ X a / ℓ) : ℂ) * I) else 0) * A i j := by
  classical
  simp only [blockKernelSymbol, Matrix.sum_apply, monoSymbol, Matrix.smul_apply, smul_eq_mul,
    blockKernel_apply,
    Finsupp.sum, ite_mul, zero_mul]
  rw [← sum_filter]
  refine Finset.sum_bij_ne_zero (fun v _ _ a ↦ ((r a).val : ℤ) - ℓ * v a) ?_ ?_ ?_ ?_
  · intro v _ hne
    refine mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h0 ↦ hne ?_,
      fun a ↦ intCast_val_sub_mul_emod _ _⟩
    rw [h0, Matrix.zero_apply, mul_zero]
  · intro v _ _ v' _ _ h
    have hℓ : (ℓ : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
    funext a
    have := congrFun h a
    exact mul_left_cancel₀ hℓ (by linarith)
  · intro X hX hne
    rw [mem_filter] at hX
    have hXe (a : ι) : X a = ((r a).val : ℤ) - ℓ * (-(X a / ℓ)) := by
      have := Int.emod_add_ediv_mul (X a) ℓ
      rw [hX.2 a] at this
      linarith
    have hX' : (fun a ↦ ((r a).val : ℤ) - ℓ * (-(X a / ℓ))) = X := funext fun a ↦ (hXe a).symm
    refine ⟨fun a ↦ -(X a / ℓ), Finsupp.mem_support_iff.2 fun h0 ↦ hne ?_, ?_, hX'⟩
    · have := congrFun (congrFun h0 i) (r, j)
      rw [blockKernel_apply, hX'] at this
      rw [this, Matrix.zero_apply, mul_zero]
    · intro h0
      apply hne
      rw [hX'] at h0
      rw [← h0]
      congr 2
      simp only [dotInt, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, Complex.ofReal_neg,
        neg_neg]
  · intro v _ _
    congr 2
    simp only [dotInt, intCast_val_sub_mul_ediv, Int.cast_neg, mul_neg, Finset.sum_neg_distrib,
      Complex.ofReal_neg, neg_mul]

/-- The symbol of a block kernel is `2π`-periodic in each coordinate. -/
theorem blockKernelSymbol_add_single_two_pi [DecidableEq ι] (G : (ι → ℤ) →₀ Matrix m κ ℂ)
    (a : ι) (K : ι → ℝ) :
    blockKernelSymbol ℓ G (K + Pi.single a (2 * Real.pi)) = blockKernelSymbol ℓ G K :=
  sum_congr rfl fun v _ ↦ monoSymbol_add_single_two_pi v _ a K

theorem continuous_blockKernelSymbol (G : (ι → ℤ) →₀ Matrix m κ ℂ) :
    Continuous (blockKernelSymbol ℓ G) := by
  unfold blockKernelSymbol monoSymbol dotInt
  fun_prop

end MagneticKernel

namespace Matrix

variable {α : Type*} [Fintype α]

/-- **A real matrix on complex vectors**: `Re ⟨ψ, S ψ⟩ = ⟨Re ψ, S Re ψ⟩ + ⟨Im ψ, S Im ψ⟩`. -/
theorem re_star_dotProduct_map_ofReal_mulVec (S : Matrix α α ℝ) (ψ : α → ℂ) :
    RCLike.re (star ψ ⬝ᵥ (S.map Complex.ofRealHom *ᵥ ψ)) =
      (fun i ↦ (ψ i).re) ⬝ᵥ (S *ᵥ fun i ↦ (ψ i).re) +
        (fun i ↦ (ψ i).im) ⬝ᵥ (S *ᵥ fun i ↦ (ψ i).im) := by
  simp only [dotProduct, mulVec, map_apply, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
    RCLike.re_to_complex, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.ofRealHom_eq_coe, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
  ring

/-- **Real quadratic-form inequalities hold on complex vectors.** -/
theorem mul_re_star_dotProduct_map_ofReal_mulVec_le {S T : Matrix α α ℝ} {γ : ℝ}
    (h : ∀ x : α → ℝ, γ * (x ⬝ᵥ (S *ᵥ x)) ≤ x ⬝ᵥ (T *ᵥ x)) (ψ : α → ℂ) :
    γ * RCLike.re (star ψ ⬝ᵥ (S.map Complex.ofRealHom *ᵥ ψ)) ≤
      RCLike.re (star ψ ⬝ᵥ (T.map Complex.ofRealHom *ᵥ ψ)) := by
  rw [re_star_dotProduct_map_ofReal_mulVec, re_star_dotProduct_map_ofReal_mulVec, mul_add]
  exact add_le_add (h _) (h _)

end Matrix
