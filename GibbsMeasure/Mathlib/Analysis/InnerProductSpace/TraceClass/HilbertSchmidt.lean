/-
Copyright (c) 2026 Axiomatic AI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.MeanInequalities.Tsum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Hilbert–Schmidt sums and the cyclicity of the trace

For a bounded operator `S` between Hilbert spaces and a Hilbert basis `(eᵢ)` of its domain, the
**Hilbert–Schmidt sum** is `∑ᵢ ‖S eᵢ‖² ∈ [0, ∞]`; `S` is Hilbert–Schmidt when it is finite. By
Parseval in a second basis `(fⱼ)` it is `∑ᵢⱼ |⟪fⱼ, S eᵢ⟫|²`, so it equals `∑ⱼ ‖S⋆ fⱼ‖²` and does
not depend on the bases. For Hilbert–Schmidt `X`, `Y` the diagonal sums of `X Y` and `Y X` are
both the absolutely convergent double series `∑ᵢⱼ ⟪eᵢ, X fⱼ⟫ ⟪Y⋆ fⱼ, eᵢ⟫`: the trace is cyclic,
also through two spaces. The diagonal of `X Y` is bounded by Cauchy–Schwarz for
`⟪X⋆ eᵢ, Y eᵢ⟫`, and the diagonal of `S⋆ S` is `‖S eᵢ‖²`. All inequalities are stated in `ℝ≥0∞`,
with no summability hypotheses.

## Main declarations

* `HilbertBasis.tsum_enorm_inner_sq`: Parseval's identity in `ℝ≥0∞`.
* `ContinuousLinearMap.tsum_enorm_apply_sq_eq_adjoint`,
  `ContinuousLinearMap.tsum_enorm_apply_sq_eq`: the Hilbert–Schmidt sums are adjoint-invariant and
  basis-independent; `tsum_enorm_comp_apply_sq_le`, `tsum_enorm_apply_comp_sq_le`: they form a
  two-sided ideal.
* `ContinuousLinearMap.tsum_inner_comp_apply_comm`: `tr (X Y) = tr (Y X)` for Hilbert–Schmidt
  `X`, `Y`.
* `ContinuousLinearMap.enorm_tsum_inner_comp_apply_sq_le`: `|tr (X Y)|² ≤ ∑ ‖X⋆ eᵢ‖² ∑ ‖Y eᵢ‖²`;
  `ContinuousLinearMap.enorm_tsum_inner_adjoint_comp_apply`: `tr (S⋆ S) = ∑ ‖S eᵢ‖²`.

## Provenance

The Hilbert–Schmidt section of DeSitterObservers
`ToMathlib/Analysis/InnerProductSpace/TraceClass/Basic.lean` (`a049523`), ported verbatim; the
same staged Mathlib object, and both copies go when it is upstreamed. That approach follows
mathlib4 PR #44525 by T. J. Heeringa (the Hilbert–Schmidt sums of `√A` and Parseval in a second
basis). Added here: the trace Cauchy–Schwarz inequality and the diagonal of `S⋆ S`, the two
properties of the trace used by the trace Hölder inequality
(`Specification/ReflectionPositivity/TraceHolder.lean`).
-/

open scoped ENNReal InnerProductSpace

public section

section HilbertSchmidt

variable {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*}

theorem enorm_inner_le {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] (x y : E) :
    ‖⟪x, y⟫_𝕜‖ₑ ≤ ‖x‖ₑ * ‖y‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm x y)

theorem enorm_inner_symm {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (x y : E) : ‖⟪x, y⟫_𝕜‖ₑ = ‖⟪y, x⟫_𝕜‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

namespace HilbertBasis

/-- **Parseval's identity** `∑ ‖⟪e i, x⟫‖² = ‖x‖²`. -/
theorem hasSum_norm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    HasSum (fun i => ‖⟪b i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using h

/-- **Parseval's identity** in `ℝ≥0∞`. -/
theorem tsum_enorm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    ∑' i, ‖⟪b i, x⟫_𝕜‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  have h := b.hasSum_norm_inner_sq x
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable, h.tsum_eq]

end HilbertBasis

namespace ContinuousLinearMap

/-- The Hilbert–Schmidt sum of `A ∘ S` is at most `‖A‖²` times that of `S`. -/
theorem tsum_enorm_comp_apply_sq_le (A : F →L[𝕜] G) (S : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) :
    ∑' i, ‖(A ∘L S) (b i)‖ₑ ^ 2 ≤ ‖A‖ₑ ^ 2 * ∑' i, ‖S (b i)‖ₑ ^ 2 := by
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [← mul_pow]
  exact pow_le_pow_left' (A.le_opENorm _) 2

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

/-- **The Hilbert–Schmidt sum is invariant under the adjoint**: `∑ ‖S eᵢ‖² = ∑ ‖S⋆ fⱼ‖²`, both
being `∑ |⟪fⱼ, S eᵢ⟫|²`. -/
theorem tsum_enorm_apply_sq_eq_adjoint (S : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) :
    ∑' i, ‖S (b i)‖ₑ ^ 2 = ∑' j, ‖adjoint S (c j)‖ₑ ^ 2 := by
  calc ∑' i, ‖S (b i)‖ₑ ^ 2 = ∑' i, ∑' j, ‖⟪c j, S (b i)⟫_𝕜‖ₑ ^ 2 := by
        simp only [c.tsum_enorm_inner_sq]
    _ = ∑' j, ∑' i, ‖⟪b i, adjoint S (c j)⟫_𝕜‖ₑ ^ 2 := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun j => tsum_congr fun i => ?_
        rw [← adjoint_inner_left, enorm_inner_symm]
    _ = ∑' j, ‖adjoint S (c j)‖ₑ ^ 2 := by simp only [b.tsum_enorm_inner_sq]

/-- **The Hilbert–Schmidt sum does not depend on the Hilbert basis.** -/
theorem tsum_enorm_apply_sq_eq (S : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (b' : HilbertBasis κ 𝕜 E) :
    ∑' i, ‖S (b i)‖ₑ ^ 2 = ∑' j, ‖S (b' j)‖ₑ ^ 2 := by
  obtain ⟨w, c, -⟩ := exists_hilbertBasis 𝕜 F
  rw [tsum_enorm_apply_sq_eq_adjoint S b c, tsum_enorm_apply_sq_eq_adjoint S b' c]

/-- The Hilbert–Schmidt sum of `S ∘ C` is at most `‖C‖²` times that of `S`, in any bases. -/
theorem tsum_enorm_apply_comp_sq_le (S : F →L[𝕜] G) (C : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) :
    ∑' i, ‖(S ∘L C) (b i)‖ₑ ^ 2 ≤ ‖C‖ₑ ^ 2 * ∑' j, ‖S (c j)‖ₑ ^ 2 := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis 𝕜 G
  rw [tsum_enorm_apply_sq_eq_adjoint _ b d, tsum_enorm_apply_sq_eq_adjoint S c d, adjoint_comp,
    ← (adjoint (𝕜 := 𝕜) (E := E) (F := F)).enorm_map C]
  exact tsum_enorm_comp_apply_sq_le _ _ d

/-- **The operator norm is at most the Hilbert–Schmidt norm**:
`‖S x‖² = ∑ |⟪S⋆ fⱼ, x⟫|² ≤ (∑ ‖S⋆ fⱼ‖²) ‖x‖²`. -/
theorem enorm_apply_sq_le_tsum (S : E →L[𝕜] F) (b : HilbertBasis ι 𝕜 E) (x : E) :
    ‖S x‖ₑ ^ 2 ≤ (∑' i, ‖S (b i)‖ₑ ^ 2) * ‖x‖ₑ ^ 2 := by
  obtain ⟨w, c, -⟩ := exists_hilbertBasis 𝕜 F
  rw [tsum_enorm_apply_sq_eq_adjoint S b c, ← c.tsum_enorm_inner_sq, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← adjoint_inner_left, ← mul_pow]
  exact pow_le_pow_left' (enorm_inner_le _ _) 2

/-- **`tr (X Y) = tr (Y X)` for Hilbert–Schmidt `X`, `Y`, summability**: the diagonal of `X Y`
is absolutely summable, by Cauchy–Schwarz for `⟪X⋆ eᵢ, Y eᵢ⟫`. -/
theorem summable_inner_comp_apply {X : G →L[𝕜] E} {Y : E →L[𝕜] G} (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 G) (hX : ∑' k, ‖X (c k)‖ₑ ^ 2 ≠ ∞) (hY : ∑' i, ‖Y (b i)‖ₑ ^ 2 ≠ ∞) :
    Summable fun i => ⟪b i, (X ∘L Y) (b i)⟫_𝕜 := by
  refine Summable.of_enorm (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun i =>
    (enorm_inner_le (𝕜 := 𝕜) (adjoint X (b i)) (Y (b i))).trans_eq' ?_))
  · refine fun h => ?_
    have h2 := (ENNReal.tsum_mul_sq_le (fun i => ‖adjoint X (b i)‖ₑ) fun i => ‖Y (b i)‖ₑ)
    rw [h, ENNReal.top_pow two_ne_zero, ← tsum_enorm_apply_sq_eq_adjoint X c b] at h2
    exact ENNReal.mul_ne_top hX hY (top_le_iff.mp h2)
  · rw [comp_apply, adjoint_inner_left]

/-- **`tr (X Y) = tr (Y X)` for Hilbert–Schmidt `X : G → E` and `Y : E → G`**, as diagonal sums
in any Hilbert bases of `E` and `G`: both are `∑ᵢ ∑ₖ ⟪eᵢ, X fₖ⟫ ⟪Y⋆ fₖ, eᵢ⟫`, a double series
that converges absolutely by Cauchy–Schwarz. -/
theorem tsum_inner_comp_apply_comm {X : G →L[𝕜] E} {Y : E →L[𝕜] G} (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 G) (hX : ∑' k, ‖X (c k)‖ₑ ^ 2 ≠ ∞) (hY : ∑' i, ‖Y (b i)‖ₑ ^ 2 ≠ ∞) :
    ∑' i, ⟪b i, (X ∘L Y) (b i)⟫_𝕜 = ∑' k, ⟪c k, (Y ∘L X) (c k)⟫_𝕜 := by
  set f : ι → κ → 𝕜 := fun i k => ⟪b i, X (c k)⟫_𝕜 * ⟪adjoint Y (c k), b i⟫_𝕜
  have hl (i : ι) : ⟪b i, (X ∘L Y) (b i)⟫_𝕜 = ∑' k, f i k := by
    rw [comp_apply, ← adjoint_inner_left, ← c.tsum_inner_mul_inner]
    refine tsum_congr fun k => ?_
    rw [adjoint_inner_left, ← adjoint_inner_left Y]
  have hr (k : κ) : ⟪c k, (Y ∘L X) (c k)⟫_𝕜 = ∑' i, f i k := by
    rw [comp_apply, ← adjoint_inner_left, ← b.tsum_inner_mul_inner]
    exact tsum_congr fun i => mul_comm _ _
  have hf : Summable (Function.uncurry f) := by
    refine Summable.of_enorm fun h => ?_
    have h2 := ENNReal.tsum_mul_sq_le (fun p : ι × κ => ‖⟪b p.1, X (c p.2)⟫_𝕜‖ₑ)
      fun p => ‖⟪b p.1, adjoint Y (c p.2)⟫_𝕜‖ₑ
    have hle : ∑' p : ι × κ, ‖Function.uncurry f p‖ₑ ≤ ∑' p : ι × κ,
        ‖⟪b p.1, X (c p.2)⟫_𝕜‖ₑ * ‖⟪b p.1, adjoint Y (c p.2)⟫_𝕜‖ₑ :=
      ENNReal.tsum_le_tsum fun p => by
        rw [Function.uncurry_apply_pair, enorm_mul, enorm_inner_symm (adjoint Y (c p.2))]
    have e1 : ∑' p : ι × κ, ‖⟪b p.1, X (c p.2)⟫_𝕜‖ₑ ^ 2 = ∑' k, ‖X (c k)‖ₑ ^ 2 := by
      rw [ENNReal.tsum_prod (f := fun i k => ‖⟪b i, X (c k)⟫_𝕜‖ₑ ^ 2), ENNReal.tsum_comm]
      simp only [b.tsum_enorm_inner_sq]
    have e2 : ∑' p : ι × κ, ‖⟪b p.1, adjoint Y (c p.2)⟫_𝕜‖ₑ ^ 2 = ∑' i, ‖Y (b i)‖ₑ ^ 2 := by
      rw [ENNReal.tsum_prod (f := fun i k => ‖⟪b i, adjoint Y (c k)⟫_𝕜‖ₑ ^ 2),
        ENNReal.tsum_comm]
      simp only [b.tsum_enorm_inner_sq]
      exact (tsum_enorm_apply_sq_eq_adjoint Y b c).symm
    rw [h, top_le_iff] at hle
    rw [hle, ENNReal.top_pow two_ne_zero, e1, e2] at h2
    exact ENNReal.mul_ne_top hX hY (top_le_iff.mp h2)
  simp only [hl, hr]
  exact (hf.tsum_comm' (fun i => hf.prod_factor i) fun k => hf.prod_symm.prod_factor k).symm

/-! ### The two properties of the trace used by the trace Hölder inequality -/

/-- **Cauchy–Schwarz for the trace pairing**: `|tr (X Y)|² ≤ ∑ ‖X⋆ eᵢ‖² ∑ ‖Y eᵢ‖²`, with no
summability hypothesis (a non-summable diagonal has `tsum` zero). -/
theorem enorm_tsum_inner_comp_apply_sq_le (X : G →L[𝕜] E) (Y : E →L[𝕜] G)
    (b : HilbertBasis ι 𝕜 E) :
    ‖∑' i, ⟪b i, (X ∘L Y) (b i)⟫_𝕜‖ₑ ^ 2 ≤
      (∑' i, ‖adjoint X (b i)‖ₑ ^ 2) * ∑' i, ‖Y (b i)‖ₑ ^ 2 := by
  refine (pow_le_pow_left' (enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun i => ?_))
    2).trans (ENNReal.tsum_mul_sq_le (fun i => ‖adjoint X (b i)‖ₑ) fun i => ‖Y (b i)‖ₑ)
  rw [comp_apply, ← adjoint_inner_left]
  exact enorm_inner_le _ _

/-- **The diagonal of `S⋆ S` is `‖S eᵢ‖²`**: for Hilbert–Schmidt `S`, `tr (S⋆ S) = ∑ ‖S eᵢ‖²`. -/
theorem enorm_tsum_inner_adjoint_comp_apply {S : E →L[𝕜] F} (b : HilbertBasis ι 𝕜 E)
    (hS : ∑' i, ‖S (b i)‖ₑ ^ 2 ≠ ∞) :
    ‖∑' i, ⟪b i, (adjoint S ∘L S) (b i)⟫_𝕜‖ₑ = ∑' i, ‖S (b i)‖ₑ ^ 2 := by
  have hterm (i : ι) : ⟪b i, (adjoint S ∘L S) (b i)⟫_𝕜 = ((‖S (b i)‖ ^ 2 : ℝ) : 𝕜) := by
    rw [comp_apply, ← adjoint_inner_left, adjoint_adjoint, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hsum : Summable fun i => ‖S (b i)‖ ^ 2 := by
    have h : ∑' i, ENNReal.ofReal (‖S (b i)‖ ^ 2) ≠ ∞ := by
      refine ne_of_eq_of_ne (tsum_congr fun i => ?_) hS
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    exact (ENNReal.summable_toReal h).congr fun i => ENNReal.toReal_ofReal (by positivity)
  have hnn : 0 ≤ ∑' i, ‖S (b i)‖ ^ 2 := tsum_nonneg fun _ => by positivity
  simp only [hterm]
  rw [← RCLike.ofReal_tsum, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg hnn,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
  exact tsum_congr fun i => by rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

end ContinuousLinearMap

end HilbertSchmidt
