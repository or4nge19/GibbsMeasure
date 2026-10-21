/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.HilbertSchmidt
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Block operators on an orthogonal direct sum, and their traces

Maps `A : E → F` and `B : F → E` between two Hilbert spaces act on the orthogonal direct sum
`E ⊕ F` (`WithLp 2 (E × F)`) by the off-diagonal block operator `(x, y) ↦ (B y, A x)`
(`ContinuousLinearMap.blockOffDiag`). Products of off-diagonal blocks are diagonal blocks
`(x, y) ↦ (P x, Q y)` (`ContinuousLinearMap.blockDiag`, a monoid homomorphism in the pair). In the
Hilbert basis `(eᵢ, 0), (0, fₖ)` of the direct sum (`HilbertBasis.prod`), the Hilbert–Schmidt sum of
an off-diagonal block is the sum of those of its two blocks, and the trace of a diagonal block with
one vanishing block is the trace of the other. This is the reduction of an alternating chain
`E → F → E → ⋯` to one space, used for the trace Hölder inequality between different spaces.

## Main declarations

* `HilbertBasis.prod`: the Hilbert basis of `WithLp 2 (E × F)` from Hilbert bases of `E` and `F`.
* `ContinuousLinearMap.blockOffDiag`, `ContinuousLinearMap.blockDiag`, `blockDiagHom`,
  `blockOffDiag_mul_blockOffDiag`, `adjoint_blockOffDiag`.
* `ContinuousLinearMap.tsum_enorm_blockOffDiag_apply_sq`: the Hilbert–Schmidt sum of a block.
* `ContinuousLinearMap.tsum_inner_blockDiag_zero_left`, `tsum_inner_blockDiag_zero_right`.
-/

open scoped ENNReal InnerProductSpace

@[expose] public section

variable {𝕜 E F ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

namespace HilbertBasis

/-- A vector orthogonal to every member of a Hilbert basis is zero. -/
theorem eq_zero_of_forall_inner_eq_zero (b : HilbertBasis ι 𝕜 E) {x : E}
    (h : ∀ i, ⟪b i, x⟫_𝕜 = 0) : x = 0 := by
  refine b.repr.injective ?_
  rw [map_zero]
  ext i
  rw [HilbertBasis.repr_apply_apply, h i]
  rfl

variable [CompleteSpace E] [CompleteSpace F]

/-- The family `(eᵢ, 0), (0, fₖ)` in the `L²` product. -/
noncomputable def prodFamily (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    ι ⊕ κ → WithLp 2 (E × F) :=
  Sum.elim (fun i ↦ WithLp.toLp 2 (b i, 0)) fun k ↦ WithLp.toLp 2 (0, c k)

omit [CompleteSpace E] [CompleteSpace F] in
theorem orthonormal_prodFamily (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    Orthonormal 𝕜 (prodFamily b c) := by
  classical
  rw [orthonormal_iff_ite]
  rintro (i | k) (i' | k') <;>
    simp [prodFamily, orthonormal_iff_ite.1 b.orthonormal,
      orthonormal_iff_ite.1 c.orthonormal]

omit [CompleteSpace E] [CompleteSpace F] in
theorem orthogonal_span_prodFamily (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    (Submodule.span 𝕜 (Set.range (prodFamily b c)))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  have h : ∀ p, ⟪prodFamily b c p, x⟫_𝕜 = 0 := fun p ↦
    (Submodule.mem_orthogonal _ x).1 hx _ (Submodule.subset_span ⟨p, rfl⟩)
  have h1 : x.fst = 0 := b.eq_zero_of_forall_inner_eq_zero fun i ↦ by
    simpa [prodFamily] using h (Sum.inl i)
  have h2 : x.snd = 0 := c.eq_zero_of_forall_inner_eq_zero fun k ↦ by
    simpa [prodFamily] using h (Sum.inr k)
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simpa using h1
  · simpa using h2

/-- **The Hilbert basis `(eᵢ, 0), (0, fₖ)` of the orthogonal direct sum `E ⊕ F`.** -/
noncomputable def prod (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    HilbertBasis (ι ⊕ κ) 𝕜 (WithLp 2 (E × F)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_prodFamily b c) (orthogonal_span_prodFamily b c)

@[simp]
theorem prod_apply_inl (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (i : ι) :
    b.prod c (Sum.inl i) = WithLp.toLp 2 (b i, 0) := by
  simp [prod, prodFamily]

@[simp]
theorem prod_apply_inr (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) (k : κ) :
    b.prod c (Sum.inr k) = WithLp.toLp 2 (0, c k) := by
  simp [prod, prodFamily]

end HilbertBasis

namespace ContinuousLinearMap

/-- **The off-diagonal block operator** `(x, y) ↦ (B y, A x)` on `E ⊕ F`. -/
noncomputable def blockOffDiag (A : E →L[𝕜] F) (B : F →L[𝕜] E) :
    WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap ∘L
    ((B ∘L WithLp.sndL 2 𝕜 E F).prod (A ∘L WithLp.fstL 2 𝕜 E F))

@[simp]
theorem blockOffDiag_apply (A : E →L[𝕜] F) (B : F →L[𝕜] E) (x : WithLp 2 (E × F)) :
    blockOffDiag A B x = WithLp.toLp 2 (B x.snd, A x.fst) := by
  simp [blockOffDiag]

/-- **The diagonal block operator** `(x, y) ↦ (P x, Q y)` on `E ⊕ F`. -/
noncomputable def blockDiag (P : E →L[𝕜] E) (Q : F →L[𝕜] F) :
    WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F) :=
  (WithLp.prodContinuousLinearEquiv 2 𝕜 E F).symm.toContinuousLinearMap ∘L
    ((P ∘L WithLp.fstL 2 𝕜 E F).prod (Q ∘L WithLp.sndL 2 𝕜 E F))

@[simp]
theorem blockDiag_apply (P : E →L[𝕜] E) (Q : F →L[𝕜] F) (x : WithLp 2 (E × F)) :
    blockDiag P Q x = WithLp.toLp 2 (P x.fst, Q x.snd) := by
  simp [blockDiag]

theorem ext_withLp {T T' : WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F)}
    (h : ∀ x, (T x).fst = (T' x).fst ∧ (T x).snd = (T' x).snd) : T = T' := by
  ext x
  exact WithLp.ofLp_injective 2 (Prod.ext (h x).1 (h x).2)

/-- The diagonal blocks form a monoid homomorphism `(P, Q) ↦ blockDiag P Q`. -/
noncomputable def blockDiagHom :
    (E →L[𝕜] E) × (F →L[𝕜] F) →* (WithLp 2 (E × F) →L[𝕜] WithLp 2 (E × F)) where
  toFun p := blockDiag p.1 p.2
  map_one' := ext_withLp fun x ↦ by simp
  map_mul' p q := ext_withLp fun x ↦ by simp

@[simp]
theorem blockDiagHom_apply (p : (E →L[𝕜] E) × (F →L[𝕜] F)) :
    blockDiagHom p = blockDiag p.1 p.2 :=
  rfl

theorem blockDiag_mul_blockDiag (P P' : E →L[𝕜] E) (Q Q' : F →L[𝕜] F) :
    blockDiag P Q * blockDiag P' Q' = blockDiag (P * P') (Q * Q') :=
  (blockDiagHom.map_mul (P, Q) (P', Q')).symm

theorem blockDiag_pow (P : E →L[𝕜] E) (Q : F →L[𝕜] F) (n : ℕ) :
    blockDiag P Q ^ n = blockDiag (P ^ n) (Q ^ n) :=
  (blockDiagHom.map_pow (P, Q) n).symm

theorem list_prod_ofFn_blockDiag {N : ℕ} (P : Fin N → E →L[𝕜] E) (Q : Fin N → F →L[𝕜] F) :
    (List.ofFn fun j ↦ blockDiag (P j) (Q j)).prod =
      blockDiag (List.ofFn P).prod (List.ofFn Q).prod := by
  induction N with
  | zero => simpa using (blockDiagHom (𝕜 := 𝕜) (E := E) (F := F)).map_one.symm
  | succ N ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, blockDiag_mul_blockDiag, List.ofFn_succ,
      List.ofFn_succ, List.prod_cons, List.prod_cons]

/-- **Two off-diagonal blocks multiply to a diagonal block.** -/
theorem blockOffDiag_mul_blockOffDiag (A A' : E →L[𝕜] F) (B B' : F →L[𝕜] E) :
    blockOffDiag A B * blockOffDiag A' B' = blockDiag (B ∘L A') (A ∘L B') :=
  ext_withLp fun x ↦ by simp

/-- **The adjoint of an off-diagonal block** is the off-diagonal block of the adjoints. -/
theorem adjoint_blockOffDiag [CompleteSpace E] [CompleteSpace F] (A : E →L[𝕜] F)
    (B : F →L[𝕜] E) : adjoint (blockOffDiag A B) = blockOffDiag (adjoint B) (adjoint A) := by
  symm
  rw [eq_adjoint_iff]
  intro x y
  simp only [blockOffDiag_apply, WithLp.prod_inner_apply, adjoint_inner_left]
  rw [add_comm]
  rfl

/-- **The Hilbert–Schmidt sum of an off-diagonal block** is the sum of those of its blocks. -/
theorem tsum_enorm_blockOffDiag_apply_sq [CompleteSpace E] [CompleteSpace F] (A : E →L[𝕜] F)
    (B : F →L[𝕜] E) (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    ∑' p, ‖blockOffDiag A B (b.prod c p)‖ₑ ^ 2 =
      ∑' i, ‖A (b i)‖ₑ ^ 2 + ∑' k, ‖B (c k)‖ₑ ^ 2 := by
  have hn : ∀ x : E × F, ‖WithLp.toLp 2 x‖ₑ ^ 2 = ‖x.1‖ₑ ^ 2 + ‖x.2‖ₑ ^ 2 := fun x ↦ by
    simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
    rfl
  rw [ENNReal.summable.tsum_sum ENNReal.summable]
  simp [hn]

/-- **The trace of a diagonal block with a vanishing first block** is the trace of the second,
in the basis `HilbertBasis.prod`; no summability is needed. -/
theorem tsum_inner_blockDiag_zero_left [CompleteSpace E] [CompleteSpace F] (Q : F →L[𝕜] F)
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    ∑' p, ⟪b.prod c p, blockDiag 0 Q (b.prod c p)⟫_𝕜 = ∑' k, ⟪c k, Q (c k)⟫_𝕜 := by
  rw [← Sum.inr_injective.tsum_eq (f := fun p ↦ ⟪b.prod c p, blockDiag 0 Q (b.prod c p)⟫_𝕜)]
  · simp
  · rintro (i | k) h
    · simp at h
    · exact ⟨k, rfl⟩

/-- **The trace of a diagonal block with a vanishing second block** is the trace of the first. -/
theorem tsum_inner_blockDiag_zero_right [CompleteSpace E] [CompleteSpace F] (P : E →L[𝕜] E)
    (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    ∑' p, ⟪b.prod c p, blockDiag P 0 (b.prod c p)⟫_𝕜 = ∑' i, ⟪b i, P (b i)⟫_𝕜 := by
  rw [← Sum.inl_injective.tsum_eq (f := fun p ↦ ⟪b.prod c p, blockDiag P 0 (b.prod c p)⟫_𝕜)]
  · simp
  · rintro (i | k) h
    · exact ⟨i, rfl⟩
    · simp at h

end ContinuousLinearMap
