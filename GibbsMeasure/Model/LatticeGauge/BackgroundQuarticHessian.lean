/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundCubicCurl
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProdTaylorSecond
public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasuredAction
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.ParametricLine
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.QuadraticPolar
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSup
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.SelfAdjointComplexify
public import GibbsMeasure.Mathlib.LinearAlgebra.Multilinear.Complexification

/-!
# The Hessians of the quartic remainder and the cubic term of the Wilson action at a background

The second-order sibling of `BackgroundQuarticRemainder`: two marked directions of the quartic
remainder `V₄(Y) = ∑_{p ∈ P} τ (R₄(z_p(Y)) W_p)` and of the cubic term times plaquette factors
`∑_{p ∈ P} τ ((T₄ - T₃)(z_p(Y)) B_p)`, `z_p` the background generators of the boundary of `p`
(`backgroundGenerators`), `R₄ = ∏ exp - T₄` (`List.expProdTaylor`), on the finite field
space `LatticeLink X ι → selfAdjoint A`.

## Main statements

* `LatticeGauge.exists_clm_backgroundGenerators`: the background generators along a path are
  continuous linear maps of the field.
* `LatticeGauge.abs_fderiv_fderiv_quarticRemainder_le_seminorm`: for a continuous seminorm `ν`
  with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖` and `|τ a| ≤ ν a`,
  `|D²V₄(Y)[k][h]| ≤ ∑_p (∑_{l ∈ ∂p} ν (h l)) m_p(k) m_p(Y)² e^{m_p(Y)}/2`, `m_p = pathMass`
  (`List.seminorm_prod_exp_sub_expProdTaylor_sub_sub_le`, the two-marked-occurrence majorant of
  research note rs103 (5.1)), at backgrounds of any flux.
* `LatticeGauge.abs_fderiv_fderiv_quarticRemainder_single_le_seminorm`: the row at one link, on a
  finite lattice, for `‖Y(l)‖ ≤ u` and `‖k(l)‖ ≤ v` on every link,
  `|D²V₄(Y)[k][z δ_b]| ≤ 64 (d - 1) u² e^{4u} v ν z` (the incidence `2 (d - 1)`, four marked
  inputs per plaquette); for `U(n)`, `τ = re tr` and the trace norm
  `LatticeGauge.abs_fderiv_fderiv_reTrace_quarticRemainder_single_le`, independently of `n`.
* `LatticeGauge.abs_fderiv_fderiv_homogeneousTerm_mul_le_seminorm`: the part
  `P_{n+2} = T_{n+3} - T_{n+2}` of degree `n + 2` times plaquette factors `B_p`,
  `|D²(∑_p τ (P_{n+2}(z_p) B_p))(Y)[k][h]| ≤ ∑_p ‖B_p‖ (∑_{l ∈ ∂p} ν (h l)) m_p(k) m_p(Y)^n/n!`
  (`List.seminorm_expProdTaylor_succ_sub_sub_sub_le`, rs103 (5.3)); the cubic term `n = 1` is
  `LatticeGauge.abs_fderiv_fderiv_cubicTerm_mul_le_seminorm`; at `B_p = W_p - 1` with
  `‖W_p - 1‖ ≤ δ` the row is `32 (d - 1) δ u v ν z`
  (`LatticeGauge.abs_fderiv_fderiv_cubicTerm_mul_sub_one_single_le_seminorm`; `U(n)`, trace norm:
  `LatticeGauge.abs_fderiv_fderiv_reTrace_cubicTerm_mul_sub_one_single_le`). The quadratic term
  `n = 0` times `W_p - 1` has the field-independent entries `(∑_p #(b ∈ ∂p) #(b' ∈ ∂p) ‖W_p - 1‖)
  ‖w‖ ν z` (`LatticeGauge.abs_fderiv_fderiv_quadraticTerm_mul_sub_one_single_single_le_sum_
  seminorm`; `U(n)`: `_reTrace_quadraticTerm_…`), and at layer scales its measured force kernel
  is bounded by `8 (d - 1) χ³ α e^{ρ a₀}`
  (`LatticeGauge.isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_quadraticTerm_mul_sub_
  one`): the kernel of the raw curvature defect of rs103 (4.12). For a positive trace `τ`,
  `K(Y) - ∑_p Re τ (C_p²) = -2 ∑_p Re τ ((T₃ - T₂)(z_p(Y)) (W_p - 1)) = -D²q(0)[Y][Y]`
  (`LatticeGauge.backgroundHessian_sub_sum_covariantCurlC_eq`,
  `LatticeGauge.backgroundHessian_sub_sum_covariantCurlC_eq_neg_fderiv_fderiv`); at `re tr`
  (`LatticeGauge.reCLM_comp_tracePositiveLinearMap_eq_reTrace`,
  `LatticeGauge.backgroundHessian_reTrace_sub_sum_reTrace_covariantCurlC_eq`) and mesh `η`, the
  measured kernel of the force of `K - CᵗC` itself is bounded by `8 (d - 1) χ³ α e^{ρ a₀}`
  (`LatticeGauge.isKernelBounded_reTraceForce_scaled_backgroundHessian_sub_covariantCurlC`, the
  first line of rs103 (5.8) at scale ratio `χ`).
* The entries between two links (the value-to-force entries of rs103 (5.2), (5.4) at unit scale):
  `|D²V₄(Y)[w δ_{b'}][z δ_b]| ≤ N(b, b') 8 u² e^{4u} ‖w‖ ν z`
  (`LatticeGauge.abs_fderiv_fderiv_quarticRemainder_single_single_le_seminorm`) and
  `N(b, b') 4 δ u ‖w‖ ν z` for the cubic term times `W_p - 1`
  (`LatticeGauge.abs_fderiv_fderiv_cubicTerm_mul_sub_one_single_single_le_seminorm`; `U(n)`:
  `_reTrace_…_single_single_le`), `N(b, b') = ∑_p #(b ∈ ∂p) #(b' ∈ ∂p)`, which vanishes unless a
  plaquette contains both links, with `∑_{b'} N(b, b') = 8 (d - 1)`
  (`LatticeGauge.sum_sum_count_mul_count_pathLinks_squareWord`): summed over `b'` these give the
  rows `64 (d - 1) u² e^{4u}` and `32 (d - 1) δ u` entry by entry. They are corollaries of the
  plaquette-local entries `(∑_p #(b ∈ ∂p) #(b' ∈ ∂p) c_p) ‖w‖ ν z` with `c_p = m_p(Y)² e^{m_p(Y)}/2`
  and `c_p = ‖W_p - 1‖ m_p(Y)` (`_single_single_le_sum_seminorm`; `U(n)`: `_single_single_le_sum`).
* The measured value-to-force kernels: a bilinear form of Hermitian fields with plaquette-local
  entries `(∑_p #(b ∈ ∂p) #(b' ∈ ∂p) c_p) ‖w‖ ‖z‖₁` has a trace-dual force (`Matrix.reTraceForce`)
  whose operator-valued measured kernel (`Matrix.measuredKernelOfCLM`) is two-sided bounded
  (`Matrix.IsKernelBounded`) by `8 (d - 1) κ e^{ρ a₀}`, at any measure and normalizers whose
  forward and paired scale factors times `c_p` are at most `κ` on every plaquette, when links on a
  common plaquette have positions within `a₀`
  (`LatticeGauge.isKernelBounded_measuredKernelOfCLM_reTraceForce_of_abs_le`; the counting step
  for any kernel with such entries: `LatticeGauge.isKernelBounded_of_norm_le_sum_count_mul`, also
  used for the complex force in `HolomorphicRemainderHessian`); at unit scale
  (rs103 (5.2), (5.4) at `η = ℓ = 1`, `χ = 1`, unit measures and normalizers) this gives
  `64 (d - 1) u² e^{4u} e^{ρ a₀}` for the quartic remainder
  (`LatticeGauge.isKernelBounded_measuredKernelOfCLM_reTraceForce_quarticRemainder`) and
  `32 (d - 1) δ u e^{ρ a₀}` for the cubic term times `W_p - 1`
  (`LatticeGauge.isKernelBounded_measuredKernelOfCLM_reTraceForce_cubicTerm_mul_sub_one`). The
  position hypothesis holds on `ℤ^d` at `a₀ = 1` with the base sites in `ι → ℝ`
  (`LatticeGauge.dist_le_one_of_mem_pathLinks_squareWord`).
* The physical layer form (rs103 (5.2), (5.4)): for the action `S(a) = η^{d-4} V(η a)` at mesh
  `η` with the density pairing `η^d` (measure `η^d`, value normalizer `ℓ`, force normalizer `ℓ³`,
  paired normalizers interchanged; `D²S(a) = η^{d-2} D²V(η a)`,
  `fderiv_fderiv_const_smul_comp_smul`), plaquette-local entries with `ℓ_b³ ℓ_{b'}⁻¹ η⁻² c_p ≤ κ`
  give `8 (d - 1) κ e^{ρ a₀}`
  (`LatticeGauge.isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_of_abs_le`); for link
  scales `η ≤ ℓ_b`, `ℓ_b ≤ χ ℓ_{b'}` on a plaquette and a field `‖a_b‖ ≤ r / ℓ_b` this is
  `64 (d - 1) χ³ r² e^{4r} e^{ρ a₀}` for the quartic remainder
  (`LatticeGauge.isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_quarticRemainder`) and,
  for `‖W_p - 1‖ ℓ_p² ≤ α η²` at the smallest scale of `p`, `32 (d - 1) χ³ α r e^{ρ a₀}` for the
  cubic term times `W_p - 1`
  (`LatticeGauge.isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_cubicTerm_mul_sub_one`).
  The tower instance (`χ = L`, `a₀ = 2`, rs103 (5.8)) is
  `GibbsMeasure.Model.LatticeGauge.TruncatedResponseHessian`.
* The flat-trace cubic `F(Y) = ∑_{p ∈ P} τ ((T₄ - T₃)(z_p(Y)))` is homogeneous of degree three
  and `C^k` (`LatticeGauge.sum_flatCubicTerm_smul`, `LatticeGauge.contDiff_sum_flatCubicTerm`);
  for `U(n)` its trace-dual force `G_b(Y) = (Matrix.reTraceGradient (DF(Y)))(b)` is homogeneous
  of degree two (`LatticeGauge.reTraceGradient_fderiv_sum_flatCubicTerm_smul`) and, on a full
  star at scale `s`, `‖G_b(Y)‖ ≤ (22 + 32 κ)(d - 1) s⁻³ q(Y)²` for any seminorm `q` dominating the
  stencil reads (`LatticeGauge.norm_reTraceGradient_fderiv_sum_flatCubicTerm_le`), so its Hessian
  in force form has `‖(reTraceForce (D²F(a)) u)(b)‖ ≤ 4 (22 + 32 κ)(d - 1) s⁻³ q(a) q(u)`
  (`LatticeGauge.norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le`, the real form of rs103
  (5.5) for the flat cubic). The covariant jet norm `max (s sup ‖Y‖, s² sup ‖∇_W Y‖)`
  (`LatticeGauge.covariantGradScaling`) is a witness:
  `LatticeGauge.norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_covariantGradScaling`
  (`4 (22 + 32 κ)(d - 1) s⁻³ ‖a‖ ‖u‖`, for any jet weights dominating `s`, `s²` on the stencil
  reads at `b`, the form a multiscale instance needs) and its constant-weight radius form
  `_le_of_scale`. Multiplying both weights by `c > 0` multiplies the jet norm by `c`
  (`LatticeGauge.norm_ofFun_covariantGradScaling_const_mul`): the physical jet norm at mesh `η`.
  A link all of whose plaquettes are in `P` is on a full star
  (`LatticeGauge.symmPlaquette_indicator_eq_of_forall_mem`); at any other (boundary) row the
  crude bound `32 (d - 1) A U` holds when the stencil reads are at most `A`, `U`
  (`LatticeGauge.norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_of_forall_norm_le`;
  complexified `128 (d - 1)`, `LatticeGauge.norm_complexify_iteratedFDeriv_reTraceGradient_fderiv_
  sum_flatCubicTerm_le_of_one_le`).
* **The complexified flat-trace cubic Hessian** (rs103 (5.5), (5.6) at one scale): the real
  Hessian force is the bilinear map `D²G_b(0)`
  (`LatticeGauge.iteratedFDeriv_two_reTraceGradient_fderiv_sum_flatCubicTerm_zero_apply`); its
  `ℂ`-bilinear extension `H^ℂ` to complex matrix fields along the fieldwise real and imaginary
  parts (`MultilinearMap.complexify`) takes the real values at Hermitian fields
  (`LatticeGauge.complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_ofReal`) and
  obeys `‖H^ℂ(z, w)‖ ≤ 16 (22 + 32 κ)(d - 1) s⁻³ ‖z‖ ‖w‖` in the complex covariant jet norm
  (`LatticeGauge.norm_complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_le`,
  radius form `_le_of_scale`), the jet norms of the fieldwise real and imaginary parts being at
  most that of the field (`LatticeGauge.norm_ofFun_realPart_le_covariantGradScaling`,
  `LatticeGauge.norm_ofFun_imaginaryPart_le_covariantGradScaling`). The constant `16` is sharper
  than rs103's `24`. At mesh `η` the physical force of `η^{d-4} F(η ·)` is `η⁻¹` times the
  lattice force, so its complexified Hessian is `η⁻¹ H^ℂ`
  (`LatticeGauge.iteratedFDeriv_two_reTraceGradient_fderiv_scaled_sum_flatCubicTerm_zero`,
  `LatticeGauge.complexify_iteratedFDeriv_reTraceGradient_fderiv_scaled_sum_flatCubicTerm`).

This is auxiliary toward the Hessian bound CMP 102b (189) (T. Bałaban, CMP 102 (1985), 277; the
quartic piece `Q₄` of research note rs103 (5.2), the curvature-cubic piece `Q_{3,curv}` of (5.4)
and the flat-cubic step of (5.5), real and complexified at one scale), NOT the source statement:
the multiscale instance on the layers of a truncated response tower and the raw (5.9) sum are in
`GibbsMeasure.Model.LatticeGauge.TruncatedResponseHessian`; the nonlocal factors and the source
chart (Divergences row CMP102b-P4-C4) are not proved here.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

section Generators

variable [AddGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- **The background generators are continuous linear in the field**: along a path, the
background generators of `Y` are `M.map (· Y)` for a list `M` of continuous linear maps
`(LatticeLink X ι → selfAdjoint A) →L[ℝ] A`. -/
theorem exists_clm_backgroundGenerators (x : X) (w : List (ι × Bool)) :
    ∃ M : List ((LatticeLink X ι → selfAdjoint A) →L[ℝ] A),
      ∀ Y, backgroundGenerators e W Y x w = M.map (· Y) := by
  induction w generalizing x with
  | nil => exact ⟨[], fun _ ↦ rfl⟩
  | cons s w ih =>
    obtain ⟨M, hM⟩ := ih (stepTarget e x s)
    let j : selfAdjoint A →L[ℝ] A := (selfAdjoint.submodule ℝ A).subtypeL
    obtain ⟨μ, _ | _⟩ := s
    · refine ⟨(Complex.I • -((unitaryConj (W ⟨x - e μ, μ⟩)⁻¹).comp (j.comp
        (ContinuousLinearMap.proj ⟨x - e μ, μ⟩)))) :: M.map fun f ↦
          (unitaryConj (stepTransport e W x (μ, false) : unitary A)).comp f, fun Y ↦ ?_⟩
      simp only [backgroundGenerators, hM, List.map_cons, List.map_map]
      rfl
    · refine ⟨(Complex.I • j.comp (ContinuousLinearMap.proj ⟨x, μ⟩)) :: M.map fun f ↦
          (unitaryConj (stepTransport e W x (μ, true) : unitary A)).comp f, fun Y ↦ ?_⟩
      simp only [backgroundGenerators, hM, List.map_cons, List.map_map]
      rfl

/-- The background generators of `c Y` are `c` times those of `Y`. -/
theorem backgroundGenerators_smul (c : ℝ) (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) :
    backgroundGenerators e W (c • Y) x w = (backgroundGenerators e W Y x w).map (c • ·) := by
  obtain ⟨M, hM⟩ := exists_clm_backgroundGenerators e W x w
  rw [hM, hM, List.map_map]
  exact List.map_congr_left fun f _ ↦ f.map_smul c Y

/-- **The covariant jet scaling** of link fields with values in `A` (T. Bałaban's configuration
norm `max {|Y|_{(-1)}, |∇_W Y|_{(-2)}}`, CMP 102 (1985), 277, (43), with arbitrary weights):
value weights `w > 0` on the links, weights `w' ≥ 0` on the pairs `(l, ν)`, and the forward
covariant difference `(∇_ν Y)(l) = W(x, ν) Y(x + e_ν, μ) W(x, ν)⋆ - Y(l)`, `l = (x, μ)`, as
derivative; `ScaledSup (covariantGradScaling …)` carries the norm
`max (sup_l w_l ‖Y(l)‖, sup_{l, ν} w'_{l, ν} ‖(∇_ν Y)(l)‖)`. -/
noncomputable def covariantGradScaling (w : LatticeLink X ι → ℝ) (hw : ∀ l, 0 < w l)
    (w' : LatticeLink X ι × ι → ℝ) (hw' : ∀ k, 0 ≤ w' k) :
    ScaledSupData ℂ (LatticeLink X ι) (LatticeLink X ι × ι) A where
  weight := w
  weight_pos := hw
  derWeight := w'
  derWeight_nonneg := hw'
  der := LinearMap.pi fun k : LatticeLink X ι × ι ↦
    (Unitary.conjStarAlgAut ℂ A (W ⟨k.1.site, k.2⟩)).toAlgEquiv.toLinearMap ∘ₗ
      LinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink X ι ↦ A) ⟨k.1.site + e k.2, k.1.dir⟩ -
    LinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink X ι ↦ A) k.1

/-- The covariant jet norm bounds the weighted values. -/
theorem weight_mul_norm_le_covariantGradScaling [Fintype X] [Fintype ι]
    {w : LatticeLink X ι → ℝ} (hw : ∀ l, 0 < w l) {w' : LatticeLink X ι × ι → ℝ}
    (hw' : ∀ k, 0 ≤ w' k) (Y : LatticeLink X ι → A) (l : LatticeLink X ι) :
    w l * ‖Y l‖ ≤ ‖ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') Y‖ :=
  ScaledSup.weight_mul_norm_le (ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') Y) l

/-- The covariant jet norm bounds the weighted covariant differences. -/
theorem derWeight_mul_norm_le_covariantGradScaling [Fintype X] [Fintype ι]
    {w : LatticeLink X ι → ℝ} (hw : ∀ l, 0 < w l) {w' : LatticeLink X ι × ι → ℝ}
    (hw' : ∀ k, 0 ≤ w' k) (Y : LatticeLink X ι → A) (l : LatticeLink X ι) (ν : ι) :
    w' (l, ν) * ‖unitaryConj (W ⟨l.site, ν⟩) (Y ⟨l.site + e ν, l.dir⟩) - Y l‖ ≤
      ‖ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') Y‖ :=
  ScaledSup.derWeight_mul_norm_le (ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') Y)
    (l, ν)

/-- **Scaling the weights scales the covariant jet norm**: for `c > 0`, the covariant jet norm
with weights `c w`, `c w'` is `c` times the one with weights `w`, `w'`. At `c = η` and the layer
weights `L^{j(l)}`, `L^{2 j(l)}` it is the physical jet norm
`max (sup_l ℓ_l ‖Y(l)‖, sup_{l, ν} ℓ_l² ‖η⁻¹ (∇_ν Y)(l)‖)`, `ℓ_l = η L^{j(l)}`. -/
theorem norm_ofFun_covariantGradScaling_const_mul [Fintype X] [Fintype ι] {c : ℝ} (hc : 0 < c)
    {w : LatticeLink X ι → ℝ} (hw : ∀ l, 0 < w l) {w' : LatticeLink X ι × ι → ℝ}
    (hw' : ∀ k, 0 ≤ w' k) (Y : LatticeLink X ι → A) :
    ‖ScaledSup.ofFun (covariantGradScaling e W (fun l ↦ c * w l) (fun l ↦ mul_pos hc (hw l))
        (fun k ↦ c * w' k) fun k ↦ mul_nonneg hc.le (hw' k)) Y‖ =
      c * ‖ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') Y‖ := by
  refine le_antisymm ?_ ?_
  · rw [ScaledSup.norm_le_iff (by positivity)]
    refine ⟨fun l ↦ ?_, fun k ↦ ?_⟩
    · change c * w l * ‖Y l‖ ≤ _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ScaledSup.weight_mul_norm_le
        (ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') Y) l) hc.le
    · change c * w' k * ‖(covariantGradScaling e W w hw w' hw').der Y k‖ ≤ _
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ScaledSup.derWeight_mul_norm_le
        (ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') Y) k) hc.le
  · rw [← le_div_iff₀' hc, ScaledSup.norm_le_iff (by positivity)]
    refine ⟨fun l ↦ ?_, fun k ↦ ?_⟩
    · rw [le_div_iff₀' hc, ← mul_assoc]
      exact ScaledSup.weight_mul_norm_le (ScaledSup.ofFun (covariantGradScaling e W
        (fun l ↦ c * w l) (fun l ↦ mul_pos hc (hw l)) (fun k ↦ c * w' k)
          fun k ↦ mul_nonneg hc.le (hw' k)) Y) l
    · rw [le_div_iff₀' hc, ← mul_assoc]
      exact ScaledSup.derWeight_mul_norm_le (ScaledSup.ofFun (covariantGradScaling e W
        (fun l ↦ c * w l) (fun l ↦ mul_pos hc (hw l)) (fun k ↦ c * w' k)
          fun k ↦ mul_nonneg hc.le (hw' k)) Y) k

open ComplexStarModule in
/-- **The covariant jet norm of the fieldwise real part**: `‖ℜ Y‖ ≤ ‖Y‖` in the norm of
`covariantGradScaling` (`‖ℜ a‖ ≤ ‖a‖`, and unitary conjugation commutes with `ℜ`,
`map_realPart`). -/
theorem norm_ofFun_realPart_le_covariantGradScaling [Fintype X] [Fintype ι]
    {w : LatticeLink X ι → ℝ} (hw : ∀ l, 0 < w l) {w' : LatticeLink X ι × ι → ℝ}
    (hw' : ∀ k, 0 ≤ w' k) (Y : LatticeLink X ι → A) :
    ‖ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') fun l ↦ (ℜ (Y l) : A)‖ ≤
      ‖ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') Y‖ := by
  rw [ScaledSup.norm_le_iff (norm_nonneg _)]
  refine ⟨fun l ↦ (mul_le_mul_of_nonneg_left (norm_coe_realPart_le (Y l)) (hw l).le).trans
    (weight_mul_norm_le_covariantGradScaling e W hw hw' Y l), fun k ↦ ?_⟩
  have h : (covariantGradScaling e W w hw w' hw').der
      (ScaledSup.toFun (ScaledSup.ofFun (covariantGradScaling e W w hw w' hw')
        fun l ↦ (ℜ (Y l) : A))) k =
      (ℜ ((covariantGradScaling e W w hw w' hw').der Y k) : A) := by
    change Unitary.conjStarAlgAut ℂ A (W ⟨k.1.site, k.2⟩) (ℜ (Y ⟨k.1.site + e k.2, k.1.dir⟩) : A) -
        (ℜ (Y k.1) : A) = (ℜ (Unitary.conjStarAlgAut ℂ A (W ⟨k.1.site, k.2⟩)
          (Y ⟨k.1.site + e k.2, k.1.dir⟩) - Y k.1) : A)
    rw [map_realPart, map_sub, AddSubgroup.coe_sub]
  rw [h]
  exact (mul_le_mul_of_nonneg_left (norm_coe_realPart_le _) (hw' k)).trans
    (ScaledSup.derWeight_mul_norm_le
      (ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') Y) k)

open ComplexStarModule in
/-- **The covariant jet norm of the fieldwise imaginary part**: `‖ℑ Y‖ ≤ ‖Y‖` in the norm of
`covariantGradScaling`. -/
theorem norm_ofFun_imaginaryPart_le_covariantGradScaling [Fintype X] [Fintype ι]
    {w : LatticeLink X ι → ℝ} (hw : ∀ l, 0 < w l) {w' : LatticeLink X ι × ι → ℝ}
    (hw' : ∀ k, 0 ≤ w' k) (Y : LatticeLink X ι → A) :
    ‖ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') fun l ↦ (ℑ (Y l) : A)‖ ≤
      ‖ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') Y‖ := by
  rw [ScaledSup.norm_le_iff (norm_nonneg _)]
  refine ⟨fun l ↦ (mul_le_mul_of_nonneg_left (norm_coe_imaginaryPart_le (Y l)) (hw l).le).trans
    (weight_mul_norm_le_covariantGradScaling e W hw hw' Y l), fun k ↦ ?_⟩
  have h : (covariantGradScaling e W w hw w' hw').der
      (ScaledSup.toFun (ScaledSup.ofFun (covariantGradScaling e W w hw w' hw')
        fun l ↦ (ℑ (Y l) : A))) k =
      (ℑ ((covariantGradScaling e W w hw w' hw').der Y k) : A) := by
    change Unitary.conjStarAlgAut ℂ A (W ⟨k.1.site, k.2⟩) (ℑ (Y ⟨k.1.site + e k.2, k.1.dir⟩) : A) -
        (ℑ (Y k.1) : A) = (ℑ (Unitary.conjStarAlgAut ℂ A (W ⟨k.1.site, k.2⟩)
          (Y ⟨k.1.site + e k.2, k.1.dir⟩) - Y k.1) : A)
    rw [map_imaginaryPart, map_sub, AddSubgroup.coe_sub]
  rw [h]
  exact (mul_le_mul_of_nonneg_left (norm_coe_imaginaryPart_le _) (hw' k)).trans
    (ScaledSup.derWeight_mul_norm_le
      (ScaledSup.ofFun (covariantGradScaling e W w hw w' hw') Y) k)

end Generators

section Remainder

variable [AddCommGroup X] [LinearOrder ι] (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- **The Hessian of the quartic remainder of the Wilson action at a background, in a
trace-dual seminorm** (two marked directions, research note rs103 (5.1); auxiliary toward
CMP 102b (189), NOT the source statement): on a finite lattice, for a continuous seminorm `ν`
with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`, a functional `τ` with `|τ a| ≤ ν a`, a plaquette
set `P` and a background `W` of any flux,
`|D²V₄(Y)[k][h]| ≤ ∑_{p ∈ P} (∑_{l ∈ ∂p} ν (h l)) m_p(k) m_p(Y)² e^{m_p(Y)}/2`,
`V₄(Y) = ∑_{p ∈ P} τ (R₄(z_p(Y)) W_p)`, `m_p = pathMass` the operator-norm mass on `∂p`. -/
theorem abs_fderiv_fderiv_quarticRemainder_le_seminorm [Finite X] [Finite ι]
    {ν : Seminorm ℂ A} (hν : Continuous ν) (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a)
    (P : Finset (LatticePlaquette X ι)) (Y h k : LatticeLink X ι → selfAdjoint A) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p ∈ P,
        τ ((((backgroundGenerators e W Z p.site (squareWord p)).map exp).prod -
          List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p))) *
            ((plaquetteHolonomy e W p : unitary A) : A))) Y k h| ≤
      ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum *
        pathMass e k p.site (squareWord p) * (pathMass e Y p.site (squareWord p) ^ 2 *
          Real.exp (pathMass e Y p.site (squareWord p)) / 2) := by
  cases nonempty_fintype X
  cases nonempty_fintype ι
  have hR : 0 ≤ ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum *
      pathMass e k p.site (squareWord p) * (pathMass e Y p.site (squareWord p) ^ 2 *
        Real.exp (pathMass e Y p.site (squareWord p)) / 2) :=
    Finset.sum_nonneg fun p _ ↦ by
      have := pathMass_nonneg e Y p.site (squareWord p)
      have := pathMass_nonneg e k p.site (squareWord p)
      have : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum :=
        List.sum_nonneg fun a ha ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
          exact apply_nonneg ν _
      positivity
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h0 : (fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p ∈ P,
        τ ((((backgroundGenerators e W Z p.site (squareWord p)).map exp).prod -
          List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p))) *
            ((plaquetteHolonomy e W p : unitary A) : A))) = fun _ ↦ 0 :=
      funext fun Z ↦ Finset.sum_eq_zero fun p _ ↦ by
        rw [Subsingleton.elim (_ * _ : A) 0, map_zero]
    rw [h0]
    simpa using hR
  choose M hM using fun p : LatticePlaquette X ι ↦
    exists_clm_backgroundGenerators e W p.site (squareWord p)
  have hm (p : LatticePlaquette X ι) (Z : LatticeLink X ι → selfAdjoint A) :
      ((M p).map fun ℓ ↦ ‖ℓ Z‖).sum = pathMass e Z p.site (squareWord p) := by
    rw [pathMass_eq, ← sum_norm_backgroundGenerators e W, hM, List.map_map]
    rfl
  have hmν (p : LatticePlaquette X ι) : ((M p).map fun ℓ ↦ ν (ℓ h)).sum ≤
      ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum := by
    refine le_of_eq_of_le ?_ (sum_seminorm_backgroundGenerators_le e W hl hr h _ _)
    rw [hM, List.map_map]
    rfl
  have hW (p : LatticePlaquette X ι) : ‖((plaquetteHolonomy e W p : unitary A) : A)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial A with hA | hA
    · simp [Subsingleton.elim ((plaquetteHolonomy e W p : unitary A) : A) 0]
    · exact (CStarRing.norm_coe_unitary _).le
  simp only [hM]
  have hCp := fun p ↦ List.contDiff_prod_exp_sub_expProdTaylor_clm (𝕜 := ℝ) (k := 2)
    (E := LatticeLink X ι → selfAdjoint A) 4 (M p)
  have hC : ContDiff ℝ 2 fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p ∈ P,
      τ (((((M p).map (· Z)).map exp).prod - List.expProdTaylor 4 ((M p).map (· Z))) *
        ((plaquetteHolonomy e W p : unitary A) : A)) :=
    ContDiff.sum fun p _ ↦ τ.contDiff.comp ((hCp p).mul contDiff_const)
  rw [← Real.norm_eq_abs]
  refine ((hC.differentiable (by norm_num)).seminorm_fderiv_fderiv_apply_le_of_le
    ((hC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) Y) h k
      (ν := normSeminorm ℝ ℝ) continuous_norm
    (Φ := fun s t ↦ ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum *
      pathMass e k p.site (squareWord p) *
        (Real.exp (pathMass e Y p.site (squareWord p) + s * pathMass e h p.site (squareWord p) +
            t * pathMass e k p.site (squareWord p)) -
          ∑ j ∈ Finset.range 2, (pathMass e Y p.site (squareWord p) +
            s * pathMass e h p.site (squareWord p) + t * pathMass e k p.site (squareWord p)) ^ j /
              j.factorial)) ?_ ?_ ?_).trans ?_
  · exact fun t ↦ Continuous.continuousAt (continuous_finsetSum _ fun p _ ↦
      continuous_const.mul ((Real.continuous_exp.comp (by fun_prop)).sub (by fun_prop)))
  · exact Continuous.continuousAt (continuous_finsetSum _ fun p _ ↦
      continuous_const.mul ((Real.continuous_exp.comp (by fun_prop)).sub (by fun_prop)))
  · intro s hs t ht
    rw [coe_normSeminorm, Real.norm_eq_abs, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [← map_sub, ← map_sub, ← map_sub, ← sub_mul, ← sub_mul, ← sub_mul]
    have hΔ := List.seminorm_prod_exp_sub_expProdTaylor_sub_sub_le (ν.restrictScalars ℝ) hν hl hr
      2 ((M p).map fun ℓ ↦ (ℓ Y, s • ℓ h, t • ℓ k))
    simp only [List.map_map, Function.comp_def, norm_smul, map_smul_eq_mul,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le, List.sum_map_add,
      List.sum_map_mul_left] at hΔ
    simp only [Seminorm.coe_restrictScalars] at hΔ
    simp only [map_add, map_smul, List.map_map, Function.comp_def] at hΔ ⊢
    rw [hm, hm, hm] at hΔ
    have h0 := pathMass_nonneg e k p.site (squareWord p)
    refine (hτ _).trans ((hr _ _).trans ((mul_le_mul_of_nonneg_left (hW p)
      (apply_nonneg ν _)).trans ?_))
    rw [mul_one]
    refine hΔ.trans ?_
    have hσ : 0 ≤ pathMass e Y p.site (squareWord p) + s * pathMass e h p.site (squareWord p) +
        t * pathMass e k p.site (squareWord p) := by
      have := pathMass_nonneg e Y p.site (squareWord p)
      have := pathMass_nonneg e h p.site (squareWord p)
      positivity
    have hρ0 : (0 : ℝ) ≤ Real.exp 0 - ∑ j ∈ Finset.range 2, (0 : ℝ) ^ j / j.factorial := by
      simp [Finset.sum_range_succ]
    have hρ := hρ0.trans (Real.exp_sub_sum_range_le_of_le 2 le_rfl hσ)
    calc _ = s * (t * (((M p).map fun ℓ ↦ ν (ℓ h)).sum * pathMass e k p.site (squareWord p) *
          (Real.exp (pathMass e Y p.site (squareWord p) + s * pathMass e h p.site (squareWord p) +
            t * pathMass e k p.site (squareWord p)) -
          ∑ j ∈ Finset.range 2, (pathMass e Y p.site (squareWord p) +
            s * pathMass e h p.site (squareWord p) + t * pathMass e k p.site (squareWord p)) ^ j /
              j.factorial))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hmν p) h0) hρ) ht.le) hs.le
  · simp only [zero_mul, add_zero]
    refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
      ((Real.exp_sub_sum_range_le_pow_mul_exp 2
        (pathMass_nonneg e Y p.site (squareWord p))).trans_eq (by norm_num [Nat.factorial]))
      (mul_nonneg (List.sum_nonneg fun a ha ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
          exact apply_nonneg ν _) (pathMass_nonneg e k p.site (squareWord p)))

/-- **The Hessian row of the quartic remainder at one link, in a trace-dual seminorm** (the
quartic piece of research note rs103 (5.2) at unit scale; auxiliary toward CMP 102b (189), NOT
the source statement): on a finite lattice, for `ν`, `τ` as in
`abs_fderiv_fderiv_quarticRemainder_le_seminorm`, a field with `‖Y(l)‖ ≤ u`, a direction with
`‖k(l)‖ ≤ v` on every link and a background of any flux,
`|D²V₄(Y)[k][z δ_b]| ≤ 64 (d - 1) u² e^{4u} v ν z`: `2 (d - 1)` plaquettes through `b`
(`sum_count_pathLinks_squareWord`), four marked inputs `m_p(k) ≤ 4 v`, `m_p(Y)² e^{m_p(Y)}/2 ≤
8 u² e^{4u}`. -/
theorem abs_fderiv_fderiv_quarticRemainder_single_le_seminorm [Fintype X] [DecidableEq X]
    [Fintype ι] {ν : Seminorm ℂ A} (hν : Continuous ν) (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a)
    {Y k : LatticeLink X ι → selfAdjoint A} {u v : ℝ} (hY : ∀ l, ‖(Y l : A)‖ ≤ u)
    (hk : ∀ l, ‖(k l : A)‖ ≤ v) (b : LatticeLink X ι) (z : selfAdjoint A) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p,
        τ ((((backgroundGenerators e W Z p.site (squareWord p)).map exp).prod -
          List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p))) *
            ((plaquetteHolonomy e W p : unitary A) : A))) Y k
        (Pi.single b z : LatticeLink X ι → selfAdjoint A)| ≤
      64 * ((Fintype.card ι - 1 : ℕ) : ℝ) * u ^ 2 * Real.exp (4 * u) * v * ν (z : A) := by
  refine (abs_fderiv_fderiv_quarticRemainder_le_seminorm e W hν hl hr τ hτ Finset.univ Y
    (Pi.single b z : LatticeLink X ι → selfAdjoint A) k).trans ?_
  have hu : 0 ≤ u := (norm_nonneg _).trans (hY b)
  have hv : 0 ≤ v := (norm_nonneg _).trans (hk b)
  have hp (p : LatticePlaquette X ι) : ((pathLinks e p.site (squareWord p)).map fun l ↦
      ν ((Pi.single b z : LatticeLink X ι → selfAdjoint A) l : A)).sum *
      pathMass e k p.site (squareWord p) * (pathMass e Y p.site (squareWord p) ^ 2 *
        Real.exp (pathMass e Y p.site (squareWord p)) / 2) ≤
        ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) *
          (4 * v * ((4 * u) ^ 2 * Real.exp (4 * u) / 2)) := by
    rw [sum_seminorm_single]
    have h0 := pathMass_nonneg e Y p.site (squareWord p)
    have h4 := pathMass_squareWord_le e hY p
    have hk0 := pathMass_nonneg e k p.site (squareWord p)
    have hk4 := pathMass_squareWord_le e hk p
    have h3 : pathMass e Y p.site (squareWord p) ^ 2 *
        Real.exp (pathMass e Y p.site (squareWord p)) / 2 ≤ (4 * u) ^ 2 * Real.exp (4 * u) / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ h0 h4 2)
        (Real.exp_le_exp.2 h4) (Real.exp_pos _).le (by positivity)) (by norm_num)
    have hc : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) :=
      mul_nonneg (Nat.cast_nonneg _) (apply_nonneg ν _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hk4 h3 (by positivity) (by positivity)) hc
  refine (Finset.sum_le_sum fun p _ ↦ hp p).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, sum_count_pathLinks_squareWord]
  push_cast
  ring

/-- **The Hessian of a homogeneous part of the Wilson term times plaquette factors, in a
trace-dual seminorm** (two marked directions, the marked-word majorant of research note rs103
(5.3) at any degree; auxiliary toward CMP 102b (189), NOT the source statement): on a finite
lattice, for a seminorm `ν` (not necessarily continuous) with `ν (a h) ≤ ‖a‖ ν h`,
`ν (h b) ≤ ν h ‖b‖`, a functional `τ` with `|τ a| ≤ ν a`, a plaquette set `P`, factors `B_p` and a
background `W` of any flux, with `P_{n+2} = T_{n+3} - T_{n+2}` the part of degree `n + 2`
(`List.expProdTaylor`),
`|D²(∑_{p ∈ P} τ (P_{n+2}(z_p(Y)) B_p))(Y)[k][h]| ≤
  ∑_{p ∈ P} ‖B_p‖ (∑_{l ∈ ∂p} ν (h l)) m_p(k) m_p(Y)^n/n!`, `m_p = pathMass`
(`List.seminorm_expProdTaylor_succ_sub_sub_sub_le`). The cubic term is `n = 1`
(`abs_fderiv_fderiv_cubicTerm_mul_le_seminorm`), the quadratic term `n = 0`. -/
theorem abs_fderiv_fderiv_homogeneousTerm_mul_le_seminorm [Finite X] [Finite ι] (n : ℕ)
    {ν : Seminorm ℂ A} (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a)
    (P : Finset (LatticePlaquette X ι)) (B : LatticePlaquette X ι → A)
    (Y h k : LatticeLink X ι → selfAdjoint A) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p ∈ P,
        τ ((List.expProdTaylor (n + 3) (backgroundGenerators e W Z p.site (squareWord p)) -
          List.expProdTaylor (n + 2) (backgroundGenerators e W Z p.site (squareWord p))) *
            B p)) Y k h| ≤
      ∑ p ∈ P, ‖B p‖ * ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum *
        pathMass e k p.site (squareWord p) *
          (pathMass e Y p.site (squareWord p) ^ n / n.factorial) := by
  cases nonempty_fintype X
  cases nonempty_fintype ι
  have hR : 0 ≤ ∑ p ∈ P, ‖B p‖ * ((pathLinks e p.site (squareWord p)).map fun l ↦
      ν (h l : A)).sum * pathMass e k p.site (squareWord p) *
        (pathMass e Y p.site (squareWord p) ^ n / n.factorial) :=
    Finset.sum_nonneg fun p _ ↦ by
      have := pathMass_nonneg e Y p.site (squareWord p)
      have := pathMass_nonneg e k p.site (squareWord p)
      have : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum :=
        List.sum_nonneg fun a ha ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
          exact apply_nonneg ν _
      positivity
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h0 : (fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p ∈ P,
        τ ((List.expProdTaylor (n + 3) (backgroundGenerators e W Z p.site (squareWord p)) -
          List.expProdTaylor (n + 2) (backgroundGenerators e W Z p.site (squareWord p))) * B p)) =
        fun _ ↦ 0 :=
      funext fun Z ↦ Finset.sum_eq_zero fun p _ ↦ by
        rw [Subsingleton.elim (_ * _ : A) 0, map_zero]
    rw [h0]
    simpa using hR
  choose M hM using fun p : LatticePlaquette X ι ↦
    exists_clm_backgroundGenerators e W p.site (squareWord p)
  have hm (p : LatticePlaquette X ι) (Z : LatticeLink X ι → selfAdjoint A) :
      ((M p).map fun ℓ ↦ ‖ℓ Z‖).sum = pathMass e Z p.site (squareWord p) := by
    rw [pathMass_eq, ← sum_norm_backgroundGenerators e W, hM, List.map_map]
    rfl
  have hmν (p : LatticePlaquette X ι) : ((M p).map fun ℓ ↦ ν (ℓ h)).sum ≤
      ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum := by
    refine le_of_eq_of_le ?_ (sum_seminorm_backgroundGenerators_le e W hl hr h _ _)
    rw [hM, List.map_map]
    rfl
  simp only [hM]
  have hCp := fun p ↦ (List.contDiff_expProdTaylor_clm (𝕜 := ℝ) (k := 2)
    (E := LatticeLink X ι → selfAdjoint A) (n + 3) (M p)).sub
      (List.contDiff_expProdTaylor_clm (𝕜 := ℝ) (k := 2) (E := LatticeLink X ι → selfAdjoint A)
        (n + 2) (M p))
  have hC : ContDiff ℝ 2 fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p ∈ P,
      τ ((List.expProdTaylor (n + 3) ((M p).map (· Z)) -
        List.expProdTaylor (n + 2) ((M p).map (· Z))) * B p) :=
    ContDiff.sum fun p _ ↦ τ.contDiff.comp ((hCp p).mul contDiff_const)
  rw [← Real.norm_eq_abs]
  refine ((hC.differentiable (by norm_num)).seminorm_fderiv_fderiv_apply_le_of_le
    ((hC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) Y) h k
      (ν := normSeminorm ℝ ℝ) continuous_norm
    (Φ := fun s t ↦ ∑ p ∈ P, ‖B p‖ *
      ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum *
        pathMass e k p.site (squareWord p) *
          ((pathMass e Y p.site (squareWord p) + s * pathMass e h p.site (squareWord p) +
            t * pathMass e k p.site (squareWord p)) ^ n / n.factorial)) ?_ ?_ ?_).trans_eq ?_
  · exact fun t ↦ Continuous.continuousAt (continuous_finsetSum _ fun p _ ↦
      continuous_const.mul ((((continuous_const.add (continuous_id.mul continuous_const)).add
        continuous_const).pow n).div_const _))
  · exact Continuous.continuousAt (continuous_finsetSum _ fun p _ ↦
      continuous_const.mul ((((continuous_const.add continuous_const).add
        (continuous_id.mul continuous_const)).pow n).div_const _))
  · intro s hs t ht
    rw [coe_normSeminorm, Real.norm_eq_abs, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [← map_sub, ← map_sub, ← map_sub, ← sub_mul, ← sub_mul, ← sub_mul]
    have hΔ := List.seminorm_expProdTaylor_succ_sub_sub_sub_le (ν.restrictScalars ℝ) hl hr
      n ((M p).map fun ℓ ↦ (ℓ Y, s • ℓ h, t • ℓ k))
    simp only [List.map_map, Function.comp_def, norm_smul, map_smul_eq_mul,
      Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le, List.sum_map_add,
      List.sum_map_mul_left] at hΔ
    simp only [Seminorm.coe_restrictScalars] at hΔ
    simp only [map_add, map_smul] at hΔ ⊢
    rw [hm, hm, hm] at hΔ
    have h0 := pathMass_nonneg e k p.site (squareWord p)
    have hσ : 0 ≤ pathMass e Y p.site (squareWord p) + s * pathMass e h p.site (squareWord p) +
        t * pathMass e k p.site (squareWord p) := by
      have := pathMass_nonneg e Y p.site (squareWord p)
      have := pathMass_nonneg e h p.site (squareWord p)
      positivity
    have hσn : 0 ≤ (pathMass e Y p.site (squareWord p) + s * pathMass e h p.site (squareWord p) +
        t * pathMass e k p.site (squareWord p)) ^ n / n.factorial := by positivity
    refine (hτ _).trans ((hr _ _).trans ?_)
    calc _ ≤ s * ((M p).map fun ℓ ↦ ν (ℓ h)).sum * (t * pathMass e k p.site (squareWord p)) *
          ((pathMass e Y p.site (squareWord p) + s * pathMass e h p.site (squareWord p) +
            t * pathMass e k p.site (squareWord p)) ^ n / n.factorial) * ‖B p‖ :=
          mul_le_mul_of_nonneg_right hΔ (norm_nonneg _)
      _ = s * (t * (‖B p‖ * ((M p).map fun ℓ ↦ ν (ℓ h)).sum *
          pathMass e k p.site (squareWord p) *
          ((pathMass e Y p.site (squareWord p) + s * pathMass e h p.site (squareWord p) +
            t * pathMass e k p.site (squareWord p)) ^ n / n.factorial))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmν p) (norm_nonneg _)) h0)
          hσn) ht.le) hs.le
  · simp only [zero_mul, add_zero]

/-- **The Hessian of the cubic Wilson term times plaquette factors, in a trace-dual seminorm**
(two marked directions, the marked-word cubic majorant of research note rs103 (5.3); auxiliary
toward CMP 102b (189), NOT the source statement): on a finite lattice, for a seminorm `ν` (not
necessarily continuous) with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`, a functional `τ` with
`|τ a| ≤ ν a`, a plaquette set `P`, factors `B_p` and a background `W` of any flux, with
`T₄ - T₃` the cubic part (`List.expProdTaylor`),
`|D²(∑_{p ∈ P} τ ((T₄ - T₃)(z_p(Y)) B_p))(Y)[k][h]| ≤
  ∑_{p ∈ P} ‖B_p‖ (∑_{l ∈ ∂p} ν (h l)) m_p(k) m_p(Y)`, `m_p = pathMass`
(`abs_fderiv_fderiv_homogeneousTerm_mul_le_seminorm` at `n = 1`). -/
theorem abs_fderiv_fderiv_cubicTerm_mul_le_seminorm [Finite X] [Finite ι]
    {ν : Seminorm ℂ A} (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a)
    (P : Finset (LatticePlaquette X ι)) (B : LatticePlaquette X ι → A)
    (Y h k : LatticeLink X ι → selfAdjoint A) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p ∈ P,
        τ ((List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p))) * B p)) Y k h| ≤
      ∑ p ∈ P, ‖B p‖ * ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum *
        pathMass e k p.site (squareWord p) * pathMass e Y p.site (squareWord p) := by
  have h1 := abs_fderiv_fderiv_homogeneousTerm_mul_le_seminorm e W 1 hl hr τ hτ P B Y h k
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
  exact h1

/-- **The Hessian row of the cubic Wilson term times the background defect at one link, in a
trace-dual seminorm** (the curvature-cubic piece of research note rs103 (5.4) at unit scale;
auxiliary toward CMP 102b (189), NOT the source statement): on a finite lattice, for `ν`, `τ` as
in `abs_fderiv_fderiv_cubicTerm_mul_le_seminorm`, a field with `‖Y(l)‖ ≤ u`, a direction with
`‖k(l)‖ ≤ v` on every link and a background with `‖W_p - 1‖ ≤ δ` on every plaquette,
`|D²(∑_p τ ((T₄ - T₃)(z_p) (W_p - 1)))(Y)[k][z δ_b]| ≤ 32 (d - 1) δ u v ν z`: `2 (d - 1)`
plaquettes through `b` (`sum_count_pathLinks_squareWord`), `m_p(k) ≤ 4 v`, `m_p(Y) ≤ 4 u`. -/
theorem abs_fderiv_fderiv_cubicTerm_mul_sub_one_single_le_seminorm [Fintype X] [DecidableEq X]
    [Fintype ι] {ν : Seminorm ℂ A} (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a)
    {Y k : LatticeLink X ι → selfAdjoint A} {u v δ : ℝ} (hY : ∀ l, ‖(Y l : A)‖ ≤ u)
    (hk : ∀ l, ‖(k l : A)‖ ≤ v) (hW : ∀ p, ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ)
    (b : LatticeLink X ι) (z : selfAdjoint A) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p,
        τ ((List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p))) *
            (((plaquetteHolonomy e W p : unitary A) : A) - 1))) Y k
        (Pi.single b z : LatticeLink X ι → selfAdjoint A)| ≤
      32 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * u * v * ν (z : A) := by
  refine (abs_fderiv_fderiv_cubicTerm_mul_le_seminorm e W hl hr τ hτ Finset.univ
    (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A) - 1) Y
    (Pi.single b z : LatticeLink X ι → selfAdjoint A) k).trans ?_
  have hv : 0 ≤ v := (norm_nonneg _).trans (hk b)
  have hp (p : LatticePlaquette X ι) : ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
      ((pathLinks e p.site (squareWord p)).map fun l ↦
        ν ((Pi.single b z : LatticeLink X ι → selfAdjoint A) l : A)).sum *
      pathMass e k p.site (squareWord p) * pathMass e Y p.site (squareWord p) ≤
        ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) * (16 * δ * u * v) := by
    rw [sum_seminorm_single]
    have h0 := pathMass_nonneg e Y p.site (squareWord p)
    have h4 := pathMass_squareWord_le e hY p
    have hk0 := pathMass_nonneg e k p.site (squareWord p)
    have hk4 := pathMass_squareWord_le e hk p
    have hc : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) :=
      mul_nonneg (Nat.cast_nonneg _) (apply_nonneg ν _)
    have hδ : 0 ≤ δ := (norm_nonneg _).trans (hW p)
    calc _ = ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
          (((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) *
            (pathMass e k p.site (squareWord p) * pathMass e Y p.site (squareWord p))) := by ring
      _ ≤ δ * (((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) *
            ((4 * v) * (4 * u))) :=
          mul_le_mul (hW p) (mul_le_mul_of_nonneg_left (mul_le_mul hk4 h4 h0 (by positivity))
            hc) (mul_nonneg hc (mul_nonneg hk0 h0)) hδ
      _ = _ := by ring
  refine (Finset.sum_le_sum fun p _ ↦ hp p).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, sum_count_pathLinks_squareWord]
  push_cast
  ring

/-- **The Hessian entry of the quartic remainder between two links, plaquette by plaquette, in a
trace-dual seminorm** (the value-to-force entry of research note rs103 (5.1) with its
plaquette-local coefficient; auxiliary toward CMP 102b (189), NOT the source statement): on a
finite lattice, for `ν`, `τ` as in `abs_fderiv_fderiv_quarticRemainder_le_seminorm` and a
background of any flux, for `V₄` summed over a plaquette set `P` (the source selection
`P_in(Ω₀)`, or all plaquettes),
`|D²V₄(Y)[w δ_{b'}][z δ_b]| ≤ (∑_{p ∈ P} #(b ∈ ∂p) #(b' ∈ ∂p) m_p(Y)² e^{m_p(Y)}/2) ‖w‖ ν z`,
`m_p = pathMass`. -/
theorem abs_fderiv_fderiv_quarticRemainder_single_single_le_sum_seminorm [Finite X]
    [DecidableEq X] [Finite ι] {ν : Seminorm ℂ A} (hν : Continuous ν)
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖)
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint A) (b b' : LatticeLink X ι) (z w : selfAdjoint A) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p ∈ P,
        τ ((((backgroundGenerators e W Z p.site (squareWord p)).map exp).prod -
          List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p))) *
            ((plaquetteHolonomy e W p : unitary A) : A))) Y
        (Pi.single b' w : LatticeLink X ι → selfAdjoint A)
        (Pi.single b z : LatticeLink X ι → selfAdjoint A)| ≤
      (∑ p ∈ P, (((pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) *
        (pathMass e Y p.site (squareWord p) ^ 2 *
          Real.exp (pathMass e Y p.site (squareWord p)) / 2)) * ‖(w : A)‖ * ν (z : A) := by
  refine (abs_fderiv_fderiv_quarticRemainder_le_seminorm e W hν hl hr τ hτ P Y
    (Pi.single b z : LatticeLink X ι → selfAdjoint A)
    (Pi.single b' w : LatticeLink X ι → selfAdjoint A)).trans (le_of_eq ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_seminorm_single, pathMass_single]
  push_cast
  ring

/-- **The Hessian entry of the quartic remainder between two links, in a trace-dual seminorm**
(the value-to-force entry of the quartic piece of research note rs103 (5.2) at unit scale;
auxiliary toward CMP 102b (189), NOT the source statement): on a finite lattice, for `ν`, `τ` as
in `abs_fderiv_fderiv_quarticRemainder_le_seminorm`, a field with `‖Y(l)‖ ≤ u` on every link and
a background of any flux, `|D²V₄(Y)[w δ_{b'}][z δ_b]| ≤ N(b, b') 8 u² e^{4u} ‖w‖ ν z`, with
`N(b, b') = ∑_p #(b ∈ ∂p) #(b' ∈ ∂p)`: the entry vanishes unless a plaquette contains both links,
and `∑_{b'} N(b, b') = 8 (d - 1)` (`sum_sum_count_mul_count_pathLinks_squareWord`). -/
theorem abs_fderiv_fderiv_quarticRemainder_single_single_le_seminorm [Fintype X] [DecidableEq X]
    [Fintype ι] {ν : Seminorm ℂ A} (hν : Continuous ν) (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a)
    {Y : LatticeLink X ι → selfAdjoint A} {u : ℝ} (hY : ∀ l, ‖(Y l : A)‖ ≤ u)
    (b b' : LatticeLink X ι) (z w : selfAdjoint A) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p,
        τ ((((backgroundGenerators e W Z p.site (squareWord p)).map exp).prod -
          List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p))) *
            ((plaquetteHolonomy e W p : unitary A) : A))) Y
        (Pi.single b' w : LatticeLink X ι → selfAdjoint A)
        (Pi.single b z : LatticeLink X ι → selfAdjoint A)| ≤
      ((∑ p : LatticePlaquette X ι, (pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) *
        (8 * u ^ 2 * Real.exp (4 * u)) * ‖(w : A)‖ * ν (z : A) := by
  refine (abs_fderiv_fderiv_quarticRemainder_single_single_le_sum_seminorm e W hν hl hr τ hτ
    Finset.univ Y b b' z w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (apply_nonneg ν _))
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h0 := pathMass_nonneg e Y p.site (squareWord p)
  have h4 := pathMass_squareWord_le e hY p
  calc _ ≤ (4 * u) ^ 2 * Real.exp (4 * u) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ h0 h4 2)
          (Real.exp_le_exp.2 h4) (Real.exp_pos _).le (by positivity)) (by norm_num)
    _ = 8 * u ^ 2 * Real.exp (4 * u) := by ring

/-- **The Hessian entry of the cubic Wilson term times the background defect between two links,
plaquette by plaquette, in a trace-dual seminorm** (the value-to-force entry of research note
rs103 (5.3) with its plaquette-local coefficient; auxiliary toward CMP 102b (189), NOT the source
statement): on a finite lattice, for `ν`, `τ` as in `abs_fderiv_fderiv_cubicTerm_mul_le_seminorm`
and a background of any flux, for a plaquette set `P`,
`|D²(∑_{p ∈ P} τ ((T₄ - T₃)(z_p) (W_p - 1)))(Y)[w δ_{b'}][z δ_b]| ≤
(∑_{p ∈ P} #(b ∈ ∂p) #(b' ∈ ∂p) ‖W_p - 1‖ m_p(Y)) ‖w‖ ν z`. -/
theorem abs_fderiv_fderiv_cubicTerm_mul_sub_one_single_single_le_sum_seminorm [Finite X]
    [DecidableEq X] [Finite ι] {ν : Seminorm ℂ A} (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a)
    (P : Finset (LatticePlaquette X ι)) (Y : LatticeLink X ι → selfAdjoint A)
    (b b' : LatticeLink X ι) (z w : selfAdjoint A) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p ∈ P,
        τ ((List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p))) *
            (((plaquetteHolonomy e W p : unitary A) : A) - 1))) Y
        (Pi.single b' w : LatticeLink X ι → selfAdjoint A)
        (Pi.single b z : LatticeLink X ι → selfAdjoint A)| ≤
      (∑ p ∈ P, (((pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) *
        (‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
          pathMass e Y p.site (squareWord p))) * ‖(w : A)‖ * ν (z : A) := by
  refine (abs_fderiv_fderiv_cubicTerm_mul_le_seminorm e W hl hr τ hτ P
    (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A) - 1) Y
    (Pi.single b z : LatticeLink X ι → selfAdjoint A)
    (Pi.single b' w : LatticeLink X ι → selfAdjoint A)).trans (le_of_eq ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_seminorm_single, pathMass_single]
  push_cast
  ring

/-- **The Hessian entry of the cubic Wilson term times the background defect between two links,
in a trace-dual seminorm** (the value-to-force entry of the curvature-cubic piece of research
note rs103 (5.4) at unit scale; auxiliary toward CMP 102b (189), NOT the source statement): on a
finite lattice, for `ν`, `τ` as in `abs_fderiv_fderiv_cubicTerm_mul_le_seminorm`, a field with
`‖Y(l)‖ ≤ u` on every link and a background with `‖W_p - 1‖ ≤ δ` on every plaquette,
`|D²(∑_p τ ((T₄ - T₃)(z_p) (W_p - 1)))(Y)[w δ_{b'}][z δ_b]| ≤ N(b, b') 4 δ u ‖w‖ ν z`,
`N(b, b') = ∑_p #(b ∈ ∂p) #(b' ∈ ∂p)` (`sum_sum_count_mul_count_pathLinks_squareWord`). -/
theorem abs_fderiv_fderiv_cubicTerm_mul_sub_one_single_single_le_seminorm [Fintype X]
    [DecidableEq X] [Fintype ι] {ν : Seminorm ℂ A} (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a)
    {Y : LatticeLink X ι → selfAdjoint A} {u δ : ℝ} (hY : ∀ l, ‖(Y l : A)‖ ≤ u)
    (hW : ∀ p, ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ)
    (b b' : LatticeLink X ι) (z w : selfAdjoint A) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p,
        τ ((List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p))) *
            (((plaquetteHolonomy e W p : unitary A) : A) - 1))) Y
        (Pi.single b' w : LatticeLink X ι → selfAdjoint A)
        (Pi.single b z : LatticeLink X ι → selfAdjoint A)| ≤
      ((∑ p : LatticePlaquette X ι, (pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) *
        (4 * δ * u) * ‖(w : A)‖ * ν (z : A) := by
  refine (abs_fderiv_fderiv_cubicTerm_mul_sub_one_single_single_le_sum_seminorm e W hl hr τ hτ
    Finset.univ Y b b' z w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (apply_nonneg ν _))
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc _ ≤ δ * (4 * u) := mul_le_mul (hW p) (pathMass_squareWord_le e hY p)
        (pathMass_nonneg e Y p.site (squareWord p)) ((norm_nonneg _).trans (hW p))
    _ = 4 * δ * u := by ring

/-- On the boundary of a plaquette the mass of a field bounded by `u` on the boundary links is at
most `4 u` (the plaquette-local form of `pathMass_squareWord_le`). -/
theorem pathMass_squareWord_le_of_forall_mem {Y : LatticeLink X ι → selfAdjoint A} {u : ℝ}
    (p : LatticePlaquette X ι)
    (hY : ∀ l ∈ pathLinks e p.site (squareWord p), ‖(Y l : A)‖ ≤ u) :
    pathMass e Y p.site (squareWord p) ≤ 4 * u := by
  rw [pathMass_eq]
  have h := List.sum_le_length_nsmul ((pathLinks e p.site (squareWord p)).map
    fun l ↦ ‖(Y l : A)‖) u fun x hx ↦ by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
      exact hY l hl
  simpa [squareWord, pathLinks] using h

/-- Each of the four transported increments of a plaquette has the norm of the field on one of
its boundary links. -/
theorem exists_norm_eq_of_mem_curlIncrements (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) :
    ∀ y ∈ curlIncrements e W Y p, ∃ l ∈ pathLinks e p.site (squareWord p), ‖y‖ = ‖(Y l : A)‖ := by
  intro y hy
  rw [pathLinks_squareWord]
  simp only [curlIncrements, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact ⟨⟨p.site + e p.dir2, p.dir1⟩, by simp, by rw [norm_neg, norm_unitaryConj_apply]⟩
  · exact ⟨⟨p.site, p.dir2⟩, by simp, norm_neg _⟩
  · exact ⟨⟨p.site, p.dir1⟩, by simp, rfl⟩
  · exact ⟨⟨p.site + e p.dir1, p.dir2⟩, by simp, norm_unitaryConj_apply _ _⟩

/-- **The flat-trace cubic term is homogeneous of degree three**:
`∑_{p ∈ P} τ ((T₄ - T₃)(z_p(c Y))) = c³ ∑_{p ∈ P} τ ((T₄ - T₃)(z_p(Y)))`
(`backgroundGenerators_smul`, `List.expProdTaylor_succ_sub_map_smul`). -/
theorem sum_flatCubicTerm_smul (τ : A →L[ℝ] ℝ) (P : Finset (LatticePlaquette X ι)) (c : ℝ)
    (Y : LatticeLink X ι → selfAdjoint A) :
    ∑ p ∈ P, τ (List.expProdTaylor 4 (backgroundGenerators e W (c • Y) p.site (squareWord p)) -
        List.expProdTaylor 3 (backgroundGenerators e W (c • Y) p.site (squareWord p))) =
      c ^ 3 • ∑ p ∈ P, τ (List.expProdTaylor 4 (backgroundGenerators e W Y p.site
        (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W Y p.site
          (squareWord p))) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [backgroundGenerators_smul, ← map_smul]
  exact congrArg τ (List.expProdTaylor_succ_sub_map_smul c 3 _)

/-- The flat-trace cubic term `∑_{p ∈ P} τ ((T₄ - T₃)(z_p(Y)))` is `C^k` on a finite lattice. -/
theorem contDiff_sum_flatCubicTerm [Fintype X] [Fintype ι] {k : WithTop ℕ∞} (τ : A →L[ℝ] ℝ)
    (P : Finset (LatticePlaquette X ι)) :
    ContDiff ℝ k fun Y : LatticeLink X ι → selfAdjoint A ↦ ∑ p ∈ P,
      τ (List.expProdTaylor 4 (backgroundGenerators e W Y p.site (squareWord p)) -
        List.expProdTaylor 3 (backgroundGenerators e W Y p.site (squareWord p))) := by
  choose M hM using fun p : LatticePlaquette X ι ↦
    exists_clm_backgroundGenerators e W p.site (squareWord p)
  have hCp := fun p ↦ (List.contDiff_expProdTaylor_clm (𝕜 := ℝ) (k := k)
    (E := LatticeLink X ι → selfAdjoint A) 4 (M p)).sub
      (List.contDiff_expProdTaylor_clm (𝕜 := ℝ) (k := k) (E := LatticeLink X ι → selfAdjoint A) 3
        (M p))
  simp only [hM]
  exact ContDiff.sum fun p _ ↦ τ.contDiff.comp (hCp p)

/-- **The Hessian entry of the quadratic Wilson term times the background defect between two
links, plaquette by plaquette, in a trace-dual seminorm** (the value-to-force entry of the raw
curvature defect of research note rs103 (4.12) with its plaquette-local coefficient; auxiliary
toward CMP 102b (189), NOT the source statement): on a finite lattice, for `ν`, `τ` as in
`abs_fderiv_fderiv_homogeneousTerm_mul_le_seminorm`, a background of any flux and any field,
`|D²(∑_p τ ((T₃ - T₂)(z_p) (W_p - 1)))(Y)[w δ_{b'}][z δ_b]| ≤
(∑_p #(b ∈ ∂p) #(b' ∈ ∂p) ‖W_p - 1‖) ‖w‖ ν z` (`n = 0`: no field dependence). -/
theorem abs_fderiv_fderiv_quadraticTerm_mul_sub_one_single_single_le_sum_seminorm [Fintype X]
    [DecidableEq X] [Fintype ι] {ν : Seminorm ℂ A} (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a)
    (Y : LatticeLink X ι → selfAdjoint A) (b b' : LatticeLink X ι) (z w : selfAdjoint A) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p,
        τ ((List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p)) -
          List.expProdTaylor 2 (backgroundGenerators e W Z p.site (squareWord p))) *
            (((plaquetteHolonomy e W p : unitary A) : A) - 1))) Y
        (Pi.single b' w : LatticeLink X ι → selfAdjoint A)
        (Pi.single b z : LatticeLink X ι → selfAdjoint A)| ≤
      (∑ p : LatticePlaquette X ι, (((pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) *
        ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖) * ‖(w : A)‖ * ν (z : A) := by
  have h0 := abs_fderiv_fderiv_homogeneousTerm_mul_le_seminorm e W 0 hl hr τ hτ Finset.univ
    (fun p ↦ ((plaquetteHolonomy e W p : unitary A) : A) - 1) Y
    (Pi.single b z : LatticeLink X ι → selfAdjoint A)
    (Pi.single b' w : LatticeLink X ι → selfAdjoint A)
  simp only [zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at h0
  refine h0.trans (le_of_eq ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_seminorm_single, pathMass_single]
  push_cast
  ring

open scoped ComplexOrder in
/-- **The raw curvature defect of the Hessian is the quadratic term times the background defect**
(research note rs103 (4.9)–(4.10), exact form): for a positive trace `τ` (the Hessian taken for
its real part `Re τ`) and a background of any flux, `H_W(Y) - ∑_{p ∈ P} Re τ (C_p²) =
-2 ∑_{p ∈ P} Re τ ((T₃ - T₂)(z_p(Y)) (W_p - 1))`: per plaquette `H` is `-Re τ (f″(0) W_p)`,
`Re τ (f″(0)) = -Re τ (C_p²)` by trace cyclicity and `T₃ - T₂ = f″(0)/2`
(`List.expProdTaylor_three`). -/
theorem backgroundHessian_sub_sum_covariantCurlC_eq [PartialOrder A] [StarOrderedRing A]
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint A) :
    backgroundHessian e W (Complex.reCLM.comp
        ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)) P Y -
        ∑ p ∈ P, (τ (covariantCurlC e W (fun l ↦ (Y l : A)) p *
          covariantCurlC e W (fun l ↦ (Y l : A)) p)).re =
      -2 * ∑ p ∈ P, (τ ((List.expProdTaylor 3 (backgroundGenerators e W Y p.site
        (squareWord p)) - List.expProdTaylor 2 (backgroundGenerators e W Y p.site
          (squareWord p))) * (((plaquetteHolonomy e W p : unitary A) : A) - 1))).re := by
  set τℝ : A →L[ℝ] ℝ :=
    Complex.reCLM.comp ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)
  have hτℝ : ∀ a, τℝ a = (τ a).re := fun _ ↦ rfl
  have htrℝ : ∀ a b, τℝ (a * b) = τℝ (b * a) := fun a b ↦ by rw [hτℝ, hτℝ, htr]
  rw [backgroundHessian_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  set G := backgroundGenerators e W Y p.site (squareWord p)
  set C := covariantCurlC e W (fun l ↦ (Y l : A)) p with hCdef
  set Wp : A := ((plaquetteHolonomy e W p : unitary A) : A)
  have hGsum : G.sum = Complex.I • C := by
    rw [sum_backgroundGenerators, hCdef, covariantCurlC_coe]
    rfl
  have hK : τℝ (List.expProdDeriv₂ G) = -(τ (C * C)).re := by
    have h := List.trace_expProdDeriv₂_sub_sum_mul_sum τℝ htrℝ G
    rw [map_sub, sub_eq_zero, hGsum, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul,
      map_neg] at h
    rw [h, hτℝ]
  have key : -τℝ (List.expProdDeriv₂ G * Wp) - (τ (C * C)).re =
      -τℝ (List.expProdDeriv₂ G * (Wp - 1)) := by
    rw [mul_sub, mul_one, map_sub, hK]
    ring
  have hT : List.expProdTaylor 3 G - List.expProdTaylor 2 G =
      (2 : ℝ)⁻¹ • List.expProdDeriv₂ G := by
    rw [List.expProdTaylor_three, List.expProdTaylor_two]
    abel
  rw [key, ← hτℝ, hT, smul_mul_assoc, map_smul, smul_eq_mul]
  ring

open scoped ComplexOrder in
/-- **The raw curvature defect `K - CᵗC` as a Hessian** (the identification step of research note
rs103 (4.12); auxiliary toward CMP 102b (189), NOT the source statement): on a finite lattice,
for a positive trace `τ` and a background of any flux, the quadratic form `K(Y) - ∑_p Re τ (C_p²)`
is the diagonal of the bilinear form `-D²q(0)`,
`q(Z) = ∑_{p ∈ P} Re τ ((T₃ - T₂)(z_p(Z)) (W_p - 1))`
(`backgroundHessian_sub_sum_covariantCurlC_eq`; `q` is homogeneous of degree two and `C²`, so
`q(Y) = ½ D²q(0)[Y][Y]`, `QuadraticMap.eq_inv_two_smul_fderiv_fderiv_zero_of_homogeneous`). For
`U(n)` with `re tr` (`reTrace`) the measured force kernel of the Hessian of the same quadratic
term at layer scales is bounded in
`isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_quadraticTerm_mul_sub_one`, and `re tr`
is `Re τ` at the matrix trace (`reCLM_comp_tracePositiveLinearMap_eq_reTrace`). -/
theorem backgroundHessian_sub_sum_covariantCurlC_eq_neg_fderiv_fderiv [Finite X] [Finite ι]
    [PartialOrder A] [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint A) :
    backgroundHessian e W (Complex.reCLM.comp
        ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)) P Y -
        ∑ p ∈ P, (τ (covariantCurlC e W (fun l ↦ (Y l : A)) p *
          covariantCurlC e W (fun l ↦ (Y l : A)) p)).re =
      -fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p ∈ P,
        (Complex.reCLM.comp ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars
          ℝ)) ((List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p)) -
            List.expProdTaylor 2 (backgroundGenerators e W Z p.site (squareWord p))) *
              (((plaquetteHolonomy e W p : unitary A) : A) - 1))) 0 Y Y := by
  cases nonempty_fintype X
  cases nonempty_fintype ι
  set τℝ : A →L[ℝ] ℝ :=
    Complex.reCLM.comp ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)
  choose M hM using fun p : LatticePlaquette X ι ↦
    exists_clm_backgroundGenerators e W p.site (squareWord p)
  have hCp := fun p ↦ (List.contDiff_expProdTaylor_clm (𝕜 := ℝ) (k := 2)
    (E := LatticeLink X ι → selfAdjoint A) 3 (M p)).sub
      (List.contDiff_expProdTaylor_clm (𝕜 := ℝ) (k := 2) (E := LatticeLink X ι → selfAdjoint A) 2
        (M p))
  have hC : ContDiff ℝ 2 fun Z : LatticeLink X ι → selfAdjoint A ↦ ∑ p ∈ P,
      τℝ ((List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p)) -
        List.expProdTaylor 2 (backgroundGenerators e W Z p.site (squareWord p))) *
          (((plaquetteHolonomy e W p : unitary A) : A) - 1)) := by
    simp only [hM]
    exact ContDiff.sum fun p _ ↦ τℝ.contDiff.comp ((hCp p).mul contDiff_const)
  have hhom : ∀ (c : ℝ) (Z : LatticeLink X ι → selfAdjoint A), (fun Z ↦ ∑ p ∈ P,
      τℝ ((List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p)) -
        List.expProdTaylor 2 (backgroundGenerators e W Z p.site (squareWord p))) *
          (((plaquetteHolonomy e W p : unitary A) : A) - 1))) (c • Z) = c ^ 2 • (fun Z ↦
      ∑ p ∈ P, τℝ ((List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p)) -
        List.expProdTaylor 2 (backgroundGenerators e W Z p.site (squareWord p))) *
          (((plaquetteHolonomy e W p : unitary A) : A) - 1))) Z := fun c Z ↦ by
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [backgroundGenerators_smul, ← map_smul, ← smul_mul_assoc]
    exact congrArg (fun x ↦ τℝ (x * (((plaquetteHolonomy e W p : unitary A) : A) - 1)))
      (List.expProdTaylor_succ_sub_map_smul c 2 _)
  have hq := QuadraticMap.eq_inv_two_smul_fderiv_fderiv_zero_of_homogeneous hC hhom Y
  rw [backgroundHessian_sub_sum_covariantCurlC_eq e W τ htr P Y]
  change -2 * (∑ p ∈ P, τℝ ((List.expProdTaylor 3 (backgroundGenerators e W Y p.site
    (squareWord p)) - List.expProdTaylor 2 (backgroundGenerators e W Y p.site (squareWord p))) *
      (((plaquetteHolonomy e W p : unitary A) : A) - 1))) = _
  rw [hq, smul_eq_mul]
  ring

end Remainder

section Matrix

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [AddCommGroup X] [LinearOrder ι] (e : ι → X)
  (W : LatticeLink X ι → unitary (Matrix n n ℂ))

/-- **The Hessian row of the quartic remainder of the `U(n)` Wilson action at one link, with the
trace norm on the tested direction** (the quartic piece of research note rs103 (5.2) at unit
scale in the trace normalization; auxiliary toward CMP 102b (189), NOT the source statement): on
a finite lattice, for Hermitian `Y`, `k` with `‖Y(l)‖ ≤ u`, `‖k(l)‖ ≤ v` in operator norm and a
background of any flux, `|D²(∑_p re tr (R₄ W_p))(Y)[k][z δ_b]| ≤ 64 (d - 1) u² e^{4u} v ‖z‖₁`,
independently of `n`. -/
theorem abs_fderiv_fderiv_reTrace_quarticRemainder_single_le [Fintype X] [DecidableEq X]
    [Fintype ι] {Y k : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)} {u v : ℝ}
    (hY : ∀ l, ‖(Y l : Matrix n n ℂ)‖ ≤ u) (hk : ∀ l, ‖(k l : Matrix n n ℂ)‖ ≤ v)
    (b : LatticeLink X ι) (z : selfAdjoint (Matrix n n ℂ)) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p,
        reTrace n ((((backgroundGenerators e W Z p.site (squareWord p)).map exp).prod -
          List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p))) *
            ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) Y k
        (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))| ≤
      64 * ((Fintype.card ι - 1 : ℕ) : ℝ) * u ^ 2 * Real.exp (4 * u) * v *
        Matrix.traceNorm (z : Matrix n n ℂ) :=
  abs_fderiv_fderiv_quarticRemainder_single_le_seminorm e W (ν := Matrix.traceNormSeminorm)
    Matrix.continuous_traceNormSeminorm Matrix.traceNorm_mul_le_norm_mul
    Matrix.traceNorm_mul_le_mul_norm (reTrace n) Matrix.abs_re_trace_le_traceNorm hY hk b z

/-- **The Hessian row of the cubic `U(n)` Wilson term times the background defect at one link,
with the trace norm on the tested direction** (the curvature-cubic piece of research note rs103
(5.4) at unit scale in the trace normalization; auxiliary toward CMP 102b (189), NOT the source
statement): on a finite lattice, for Hermitian `Y`, `k` with `‖Y(l)‖ ≤ u`, `‖k(l)‖ ≤ v` in
operator norm and a background with `‖W_p - 1‖ ≤ δ` on every plaquette,
`|D²(∑_p re tr ((T₄ - T₃) (W_p - 1)))(Y)[k][z δ_b]| ≤ 32 (d - 1) δ u v ‖z‖₁`, independently of
`n`. -/
theorem abs_fderiv_fderiv_reTrace_cubicTerm_mul_sub_one_single_le [Fintype X] [DecidableEq X]
    [Fintype ι] {Y k : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)} {u v δ : ℝ}
    (hY : ∀ l, ‖(Y l : Matrix n n ℂ)‖ ≤ u) (hk : ∀ l, ‖(k l : Matrix n n ℂ)‖ ≤ v)
    (hW : ∀ p, ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ)
    (b : LatticeLink X ι) (z : selfAdjoint (Matrix n n ℂ)) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p,
        reTrace n ((List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p))) *
            (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) Y k
        (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))| ≤
      32 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * u * v * Matrix.traceNorm (z : Matrix n n ℂ) :=
  abs_fderiv_fderiv_cubicTerm_mul_sub_one_single_le_seminorm e W
    (ν := Matrix.traceNormSeminorm) Matrix.traceNorm_mul_le_norm_mul
    Matrix.traceNorm_mul_le_mul_norm (reTrace n) Matrix.abs_re_trace_le_traceNorm hY hk hW b z

/-- **The Hessian entry of the quartic remainder of the `U(n)` Wilson action between two links,
with the trace norm on the tested direction** (`abs_fderiv_fderiv_quarticRemainder_single_single_
le_seminorm` at `τ = re tr`; auxiliary toward CMP 102b (189), NOT the source statement):
`|D²(∑_p re tr (R₄ W_p))(Y)[w δ_{b'}][z δ_b]| ≤ N(b, b') 8 u² e^{4u} ‖w‖ ‖z‖₁`. -/
theorem abs_fderiv_fderiv_reTrace_quarticRemainder_single_single_le [Fintype X] [DecidableEq X]
    [Fintype ι] {Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)} {u : ℝ}
    (hY : ∀ l, ‖(Y l : Matrix n n ℂ)‖ ≤ u) (b b' : LatticeLink X ι)
    (z w : selfAdjoint (Matrix n n ℂ)) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p,
        reTrace n ((((backgroundGenerators e W Z p.site (squareWord p)).map exp).prod -
          List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p))) *
            ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) Y
        (Pi.single b' w : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))
        (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))| ≤
      ((∑ p : LatticePlaquette X ι, (pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) *
        (8 * u ^ 2 * Real.exp (4 * u)) * ‖(w : Matrix n n ℂ)‖ *
          Matrix.traceNorm (z : Matrix n n ℂ) :=
  abs_fderiv_fderiv_quarticRemainder_single_single_le_seminorm e W
    (ν := Matrix.traceNormSeminorm) Matrix.continuous_traceNormSeminorm
    Matrix.traceNorm_mul_le_norm_mul Matrix.traceNorm_mul_le_mul_norm (reTrace n)
    Matrix.abs_re_trace_le_traceNorm hY b b' z w

/-- **The Hessian entry of the cubic `U(n)` Wilson term times the background defect between two
links, with the trace norm on the tested direction** (`abs_fderiv_fderiv_cubicTerm_mul_sub_one_
single_single_le_seminorm` at `τ = re tr`; auxiliary toward CMP 102b (189), NOT the source
statement): `|D²(∑_p re tr ((T₄ - T₃) (W_p - 1)))(Y)[w δ_{b'}][z δ_b]| ≤
N(b, b') 4 δ u ‖w‖ ‖z‖₁`. -/
theorem abs_fderiv_fderiv_reTrace_cubicTerm_mul_sub_one_single_single_le [Fintype X]
    [DecidableEq X] [Fintype ι] {Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)} {u δ : ℝ}
    (hY : ∀ l, ‖(Y l : Matrix n n ℂ)‖ ≤ u)
    (hW : ∀ p, ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ)
    (b b' : LatticeLink X ι) (z w : selfAdjoint (Matrix n n ℂ)) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p,
        reTrace n ((List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p))) *
            (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) Y
        (Pi.single b' w : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))
        (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))| ≤
      ((∑ p : LatticePlaquette X ι, (pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) *
        (4 * δ * u) * ‖(w : Matrix n n ℂ)‖ * Matrix.traceNorm (z : Matrix n n ℂ) :=
  abs_fderiv_fderiv_cubicTerm_mul_sub_one_single_single_le_seminorm e W
    (ν := Matrix.traceNormSeminorm) Matrix.traceNorm_mul_le_norm_mul
    Matrix.traceNorm_mul_le_mul_norm (reTrace n) Matrix.abs_re_trace_le_traceNorm hY hW b b' z w

/-- The plaquette-local Hessian entry of the quartic remainder of the `U(n)` Wilson action over a
plaquette set `P`, with the trace norm on the tested direction
(`abs_fderiv_fderiv_quarticRemainder_single_single_le_sum_seminorm` at `τ = re tr`; auxiliary
toward CMP 102b (189), NOT the source statement). -/
theorem abs_fderiv_fderiv_reTrace_quarticRemainder_single_single_le_sum [Finite X]
    [DecidableEq X] [Finite ι] (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))
    (b b' : LatticeLink X ι) (z w : selfAdjoint (Matrix n n ℂ)) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P,
        reTrace n ((((backgroundGenerators e W Z p.site (squareWord p)).map exp).prod -
          List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p))) *
            ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) Y
        (Pi.single b' w : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))
        (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))| ≤
      (∑ p ∈ P, (((pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) *
        (pathMass e Y p.site (squareWord p) ^ 2 *
          Real.exp (pathMass e Y p.site (squareWord p)) / 2)) * ‖(w : Matrix n n ℂ)‖ *
            Matrix.traceNorm (z : Matrix n n ℂ) :=
  abs_fderiv_fderiv_quarticRemainder_single_single_le_sum_seminorm e W
    (ν := Matrix.traceNormSeminorm) Matrix.continuous_traceNormSeminorm
    Matrix.traceNorm_mul_le_norm_mul Matrix.traceNorm_mul_le_mul_norm (reTrace n)
    Matrix.abs_re_trace_le_traceNorm P Y b b' z w

/-- The plaquette-local Hessian entry of the cubic `U(n)` Wilson term times the background
defect over a plaquette set `P`, with the trace norm on the tested direction
(`abs_fderiv_fderiv_cubicTerm_mul_sub_one_single_single_le_sum_seminorm` at `τ = re tr`;
auxiliary toward CMP 102b (189), NOT the source statement). -/
theorem abs_fderiv_fderiv_reTrace_cubicTerm_mul_sub_one_single_single_le_sum [Finite X]
    [DecidableEq X] [Finite ι] (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))
    (b b' : LatticeLink X ι) (z w : selfAdjoint (Matrix n n ℂ)) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P,
        reTrace n ((List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p))) *
            (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) Y
        (Pi.single b' w : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))
        (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))| ≤
      (∑ p ∈ P, (((pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) *
        (‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ *
          pathMass e Y p.site (squareWord p))) * ‖(w : Matrix n n ℂ)‖ *
            Matrix.traceNorm (z : Matrix n n ℂ) :=
  abs_fderiv_fderiv_cubicTerm_mul_sub_one_single_single_le_sum_seminorm e W
    (ν := Matrix.traceNormSeminorm) Matrix.traceNorm_mul_le_norm_mul
    Matrix.traceNorm_mul_le_mul_norm (reTrace n) Matrix.abs_re_trace_le_traceNorm P Y b b' z w

/-- The plaquette-local Hessian entry of the quadratic `U(n)` Wilson term times the background
defect, with the trace norm on the tested direction (`abs_fderiv_fderiv_quadraticTerm_mul_sub_one_
single_single_le_sum_seminorm` at `τ = re tr`; auxiliary toward CMP 102b (189), NOT the source
statement). -/
theorem abs_fderiv_fderiv_reTrace_quadraticTerm_mul_sub_one_single_single_le_sum [Fintype X]
    [DecidableEq X] [Fintype ι] (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))
    (b b' : LatticeLink X ι) (z w : selfAdjoint (Matrix n n ℂ)) :
    |fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p,
        reTrace n ((List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p)) -
          List.expProdTaylor 2 (backgroundGenerators e W Z p.site (squareWord p))) *
            (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) Y
        (Pi.single b' w : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))
        (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))| ≤
      (∑ p : LatticePlaquette X ι, (((pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) *
        ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖) *
          ‖(w : Matrix n n ℂ)‖ * Matrix.traceNorm (z : Matrix n n ℂ) :=
  abs_fderiv_fderiv_quadraticTerm_mul_sub_one_single_single_le_sum_seminorm e W
    (ν := Matrix.traceNormSeminorm) Matrix.traceNorm_mul_le_norm_mul
    Matrix.traceNorm_mul_le_mul_norm (reTrace n) Matrix.abs_re_trace_le_traceNorm Y b b' z w

/-! ### The measured value-to-force kernels -/

/-- **A plaquette-local kernel is two-sided bounded, at any measure and normalizers** (the
counting step of research note rs103 §5.1–§5.2 and §6.1 for an operator-valued kernel with
entries in any normed `ℝ`-algebra; auxiliary toward CMP 102b (189), NOT the source statement): on
a finite lattice, let the kernel `K` have entries `‖K(b, b')‖ ≤ |μ(b')|⁻¹ ∑_p #(b ∈ ∂p) #(b' ∈ ∂p)
c_p`, let links on a common plaquette have positions within `a₀`, and let the
forward and paired scale factors times `c_p` be at most `κ`: `|W(b) μ(b') / W(b')| |μ(b')|⁻¹ c_p ≤
κ` and `|μ(b) W⋆(b') / W⋆(b)| |μ(b')|⁻¹ c_p ≤ κ` for `b, b' ∈ ∂p`. Then `K` is two-sided bounded
by `8 (d - 1) κ e^{ρ a₀}` at every rate `ρ ≥ 0` (`Matrix.IsKernelBounded.of_nnnorm_le_mul_weight`,
row and column sums `sum_sum_count_mul_count_pathLinks_squareWord`). The Hermitian force kernel:
`isKernelBounded_measuredKernelOfCLM_reTraceForce_of_abs_le`; the complex one:
`isKernelBounded_measuredKernelOfCLM_traceForce_of_norm_le`. -/
theorem isKernelBounded_of_norm_le_sum_count_mul [Fintype X] [DecidableEq X] [Fintype ι]
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {P : Type*} [PseudoMetricSpace P]
    (pos : LatticeLink X ι → P) {a₀ : ℝ}
    (hpos : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        dist (pos b) (pos b') ≤ a₀) {ρ : ℝ} (hρ : 0 ≤ ρ) {μ WI WIs WJ WJs : LatticeLink X ι → ℝ}
    {K : Matrix (LatticeLink X ι) (LatticeLink X ι) R} {c : LatticePlaquette X ι → ℝ} {κ : ℝ}
    (hK : ∀ b b' : LatticeLink X ι, ‖K b b'‖ ≤ |μ b'|⁻¹ * ∑ p : LatticePlaquette X ι,
      (((pathLinks e p.site (squareWord p)).count b *
        (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) * c p)
    (hF : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        |WI b * μ b' / WJ b'| * |μ b'|⁻¹ * c p ≤ κ)
    (hP : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        |μ b / WIs b * WJs b'| * |μ b'|⁻¹ * c p ≤ κ) :
    Matrix.IsKernelBounded ρ pos pos μ μ WI WIs WJ WJs K
      (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * κ * Real.exp (ρ * a₀)).toNNReal := by
  have hsum (b b' : LatticeLink X ι) (r : ℝ) (hr : ∀ p, b ∈ pathLinks e p.site (squareWord p) →
      b' ∈ pathLinks e p.site (squareWord p) → r * c p ≤ κ) :
      r * ∑ p : LatticePlaquette X ι, (((pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) * c p ≤
        ((∑ p : LatticePlaquette X ι, (pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) * κ.toNNReal := by
    rw [Finset.mul_sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases h : (pathLinks e p.site (squareWord p)).count b *
      (pathLinks e p.site (squareWord p)).count b' = 0
    · simp [h]
    · calc r * (((pathLinks e p.site (squareWord p)).count b *
            (pathLinks e p.site (squareWord p)).count b' : ℕ) * c p) =
          (((pathLinks e p.site (squareWord p)).count b *
            (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) * (r * c p) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((hr p
            (List.count_pos_iff.1 (Nat.pos_of_ne_zero (left_ne_zero_of_mul h)))
            (List.count_pos_iff.1 (Nat.pos_of_ne_zero (right_ne_zero_of_mul h)))).trans
              (Real.le_coe_toNNReal κ)) (Nat.cast_nonneg _)
  refine (Matrix.IsKernelBounded.of_nnnorm_le_mul_weight hρ (r := a₀)
    (N := fun b b' ↦ ((∑ p : LatticePlaquette X ι, (pathLinks e p.site (squareWord p)).count b *
      (pathLinks e p.site (squareWord p)).count b' : ℕ) : NNReal))
    (m := ((4 * (2 * (Fintype.card ι - 1)) : ℕ) : NNReal)) (c := κ.toNNReal)
    (fun b b' h ↦ ?_) (fun b ↦ ?_) (fun b' ↦ ?_) (fun b b' ↦ ?_) (fun b b' ↦ ?_)).mono ?_
  · obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.cast_ne_zero.1 h)
    exact hpos p b b' (List.count_pos_iff.1 (Nat.pos_of_ne_zero (left_ne_zero_of_mul hp)))
      (List.count_pos_iff.1 (Nat.pos_of_ne_zero (right_ne_zero_of_mul hp)))
  · rw [← Nat.cast_sum, sum_sum_count_mul_count_pathLinks_squareWord e b]
  · rw [← Nat.cast_sum, ← sum_sum_count_mul_count_pathLinks_squareWord e b']
    exact Nat.cast_le.2 (le_of_eq (Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _))
  · rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_mul, NNReal.coe_natCast, mul_comm]
    refine (Matrix.norm_forwardKernel_apply_le_abs_mul _ _ _ _ b b').trans
      ((mul_le_mul_of_nonneg_left (hK b b') (abs_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact hsum b b' _ (hF · b b')
  · rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_mul, NNReal.coe_natCast, mul_comm]
    refine (Matrix.norm_pairedKernel_apply_le_abs_mul _ _ _ _ b b').trans
      ((mul_le_mul_of_nonneg_left (hK b b') (abs_nonneg _)).trans ?_)
    rw [← mul_assoc]
    exact hsum b b' _ (hP · b b')
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_natCast,
      Real.coe_toNNReal (Real.exp (ρ * a₀)) (Real.exp_pos _).le, Real.coe_toNNReal',
      Real.coe_toNNReal']
    rcases le_total 0 κ with hκ | hκ
    · refine le_max_of_le_left (le_of_eq ?_)
      rw [max_eq_left hκ]
      push_cast
      ring
    · rw [max_eq_right hκ, mul_zero, zero_mul]
      exact le_max_right _ _

/-- **A Hessian with plaquette-local entries has a two-sided bounded measured force kernel, at
any measure and normalizers** (the assembly step of research note rs103 §5.1–§5.2 and §6.1, with
the layer scales entering through the scale factors; auxiliary toward CMP 102b (189), NOT the
source statement): on a finite lattice, let the bilinear form `B` of Hermitian fields have entries
`|B(w δ_{b'})(z δ_b)| ≤ (∑_p #(b ∈ ∂p) #(b' ∈ ∂p) c_p) ‖w‖ ‖z‖₁` with `c_p ≥ 0`, let links on a
common plaquette have positions within `a₀`, and let the forward and paired scale factors times
`c_p` be at most `κ` on every plaquette: `|W(b) μ(b') / W(b')| |μ(b')|⁻¹ c_p ≤ κ` and
`|μ(b) W⋆(b') / W⋆(b)| |μ(b')|⁻¹ c_p ≤ κ` for `b, b' ∈ ∂p` (at unit measure and normalizers,
`c_p ≤ κ`; on the layers of rs103 these are its factors `χ³`). Then the operator-valued measured
kernel (`Matrix.measuredKernelOfCLM`) of the trace-dual force (`Matrix.reTraceForce`) is two-sided
bounded by `8 (d - 1) κ e^{ρ a₀}` at every rate `ρ ≥ 0` (`isKernelBounded_of_norm_le_sum_count_mul`,
the entries bounded by `Matrix.norm_reTraceForce_apply_le`). The position hypothesis holds on
`ℤ^d` at `a₀ = 1` (`dist_le_one_of_mem_pathLinks_squareWord`). -/
theorem isKernelBounded_measuredKernelOfCLM_reTraceForce_of_abs_le [Fintype X] [DecidableEq X]
    [Fintype ι] {P : Type*} [PseudoMetricSpace P] (pos : LatticeLink X ι → P) {a₀ : ℝ}
    (hpos : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        dist (pos b) (pos b') ≤ a₀) {ρ : ℝ} (hρ : 0 ≤ ρ) {μ WI WIs WJ WJs : LatticeLink X ι → ℝ}
    {B : (LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) →L[ℝ]
      (LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) →L[ℝ] ℝ} {c : LatticePlaquette X ι → ℝ}
    (hc : ∀ p, 0 ≤ c p) {κ : ℝ}
    (hB : ∀ (b b' : LatticeLink X ι) (z w : selfAdjoint (Matrix n n ℂ)),
      |B (Pi.single b' w) (Pi.single b z)| ≤
        (∑ p : LatticePlaquette X ι, (((pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) * c p) *
            ‖(w : Matrix n n ℂ)‖ * Matrix.traceNorm (z : Matrix n n ℂ))
    (hF : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        |WI b * μ b' / WJ b'| * |μ b'|⁻¹ * c p ≤ κ)
    (hP : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        |μ b / WIs b * WJs b'| * |μ b'|⁻¹ * c p ≤ κ) :
    Matrix.IsKernelBounded ρ pos pos μ μ WI WIs WJ WJs
      (Matrix.measuredKernelOfCLM (V := selfAdjoint (Matrix n n ℂ)) μ (Matrix.reTraceForce B))
      (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * κ * Real.exp (ρ * a₀)).toNNReal := by
  have hS (b b' : LatticeLink X ι) : 0 ≤ ∑ p : LatticePlaquette X ι,
      (((pathLinks e p.site (squareWord p)).count b *
        (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) * c p :=
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (Nat.cast_nonneg _) (hc p)
  exact isKernelBounded_of_norm_le_sum_count_mul e pos hpos hρ (fun b b' ↦
    Matrix.norm_measuredKernelOfCLM_apply_le (V := selfAdjoint (Matrix n n ℂ)) μ
      (T := Matrix.reTraceForce B) (x := b) (z := b') (hS b b') fun v ↦
        Matrix.norm_reTraceForce_apply_le (mul_nonneg (hS b b') (norm_nonneg _)) (hB b b' · v))
    hF hP

/-- **The measured quartic Hessian kernel at unit scale** (research note rs103 (5.2) at
`η = ℓ = 1`, `χ = 1`, unit measures and normalizers, in the trace normalization; auxiliary toward
CMP 102b (189), NOT the source statement): on a finite lattice, for a Hermitian field `Y` with
`‖Y(l)‖ ≤ u` and a background of any flux, the operator-valued measured kernel of the force of
`D²(∑_p re tr (R₄ W_p))(Y)` (`Matrix.reTraceForce`) is two-sided bounded by
`64 (d - 1) u² e^{4u} e^{ρ a₀}` at every rate `ρ ≥ 0` when links on a common plaquette have
positions within `a₀` (`a₀ = 1` on `ℤ^d`, `dist_le_one_of_mem_pathLinks_squareWord`),
independently of `n`. -/
theorem isKernelBounded_measuredKernelOfCLM_reTraceForce_quarticRemainder [Fintype X]
    [DecidableEq X] [Fintype ι] {P : Type*} [PseudoMetricSpace P] (pos : LatticeLink X ι → P)
    {a₀ : ℝ} (hpos : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        dist (pos b) (pos b') ≤ a₀) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)} {u : ℝ}
    (hY : ∀ l, ‖(Y l : Matrix n n ℂ)‖ ≤ u) :
    Matrix.IsKernelBounded ρ pos pos 1 1 1 1 1 1
      (Matrix.measuredKernelOfCLM (V := selfAdjoint (Matrix n n ℂ)) 1 (Matrix.reTraceForce
        (fderiv ℝ (fderiv ℝ
          fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p,
          reTrace n ((((backgroundGenerators e W Z p.site (squareWord p)).map exp).prod -
            List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p))) *
              ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) Y)))
      (64 * ((Fintype.card ι - 1 : ℕ) : ℝ) * u ^ 2 * Real.exp (4 * u) *
        Real.exp (ρ * a₀)).toNNReal := by
  have hq (p : LatticePlaquette X ι) : pathMass e Y p.site (squareWord p) ^ 2 *
      Real.exp (pathMass e Y p.site (squareWord p)) / 2 ≤ 8 * u ^ 2 * Real.exp (4 * u) := by
    have h0 := pathMass_nonneg e Y p.site (squareWord p)
    have h4 := pathMass_squareWord_le e hY p
    calc _ ≤ (4 * u) ^ 2 * Real.exp (4 * u) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ h0 h4 2)
            (Real.exp_le_exp.2 h4) (Real.exp_pos _).le (by positivity)) (by norm_num)
      _ = 8 * u ^ 2 * Real.exp (4 * u) := by ring
  refine (isKernelBounded_measuredKernelOfCLM_reTraceForce_of_abs_le e pos hpos hρ
    (c := fun p ↦ pathMass e Y p.site (squareWord p) ^ 2 *
      Real.exp (pathMass e Y p.site (squareWord p)) / 2) (κ := 8 * u ^ 2 * Real.exp (4 * u))
    (fun p ↦ div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) zero_le_two)
    (abs_fderiv_fderiv_reTrace_quarticRemainder_single_single_le_sum e W Finset.univ Y)
    (fun p _ _ _ _ ↦ ?_) (fun p _ _ _ _ ↦ ?_)).mono (le_of_eq (congrArg Real.toNNReal (by ring)))
  · simpa using hq p
  · simpa using hq p

/-- **The measured curvature-cubic Hessian kernel at unit scale** (research note rs103 (5.4) at
`η = ℓ = 1`, `χ = 1`, unit measures and normalizers, in the trace normalization; auxiliary toward
CMP 102b (189), NOT the source statement): on a finite lattice, for a Hermitian field `Y` with
`‖Y(l)‖ ≤ u` and a background with `‖W_p - 1‖ ≤ δ` on every plaquette, the operator-valued
measured kernel of the force of `D²(∑_p re tr ((T₄ - T₃) (W_p - 1)))(Y)` is two-sided bounded by
`32 (d - 1) δ u e^{ρ a₀}` at every rate `ρ ≥ 0` when links on a common plaquette have positions
within `a₀`, independently of `n`. -/
theorem isKernelBounded_measuredKernelOfCLM_reTraceForce_cubicTerm_mul_sub_one [Fintype X]
    [DecidableEq X] [Fintype ι] {P : Type*} [PseudoMetricSpace P] (pos : LatticeLink X ι → P)
    {a₀ : ℝ} (hpos : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        dist (pos b) (pos b') ≤ a₀) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)} {u δ : ℝ}
    (hY : ∀ l, ‖(Y l : Matrix n n ℂ)‖ ≤ u)
    (hW : ∀ p, ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ) :
    Matrix.IsKernelBounded ρ pos pos 1 1 1 1 1 1
      (Matrix.measuredKernelOfCLM (V := selfAdjoint (Matrix n n ℂ)) 1 (Matrix.reTraceForce
        (fderiv ℝ (fderiv ℝ
          fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p,
          reTrace n ((List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p)) -
            List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p))) *
              (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) Y)))
      (32 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * u * Real.exp (ρ * a₀)).toNNReal := by
  have hq (p : LatticePlaquette X ι) :
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ *
        pathMass e Y p.site (squareWord p) ≤ 4 * δ * u :=
    (mul_le_mul (hW p) (pathMass_squareWord_le e hY p) (pathMass_nonneg e Y p.site (squareWord p))
      ((norm_nonneg _).trans (hW p))).trans_eq (by ring)
  refine (isKernelBounded_measuredKernelOfCLM_reTraceForce_of_abs_le e pos hpos hρ
    (c := fun p ↦ ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ *
      pathMass e Y p.site (squareWord p)) (κ := 4 * δ * u)
    (fun p ↦ mul_nonneg (norm_nonneg _) (pathMass_nonneg e Y p.site (squareWord p)))
    (abs_fderiv_fderiv_reTrace_cubicTerm_mul_sub_one_single_single_le_sum e W Finset.univ Y)
    (fun p _ _ _ _ ↦ ?_) (fun p _ _ _ _ ↦ ?_)).mono (le_of_eq (congrArg Real.toNNReal (by ring)))
  · simpa using hq p
  · simpa using hq p

/-- **The measured force kernel of a rescaled action** (the layer scales of research note rs103
§5.1–§5.2 and §6.1; auxiliary toward CMP 102b (189), NOT the source statement): on a finite
lattice, let `S(a) = η^{d-4} V(η a)` be an action at mesh `η > 0` (`d = #ι`) with the density
pairing `η^d`, let the link scales `ℓ` be positive, and let the Hessian entries of `V` at `η a` be
plaquette-local, `|D²V(η a)[w δ_{b'}][z δ_b]| ≤ (∑_p #(b ∈ ∂p) #(b' ∈ ∂p) c_p) ‖w‖ ‖z‖₁`, `c_p ≥ 0`.
If `ℓ_b³ ℓ_{b'}⁻¹ η⁻² c_p ≤ κ` for links `b, b'` of every plaquette `p` and links on a common
plaquette have positions within `a₀`, then the operator-valued measured kernel (measure `η^d`) of
the force `η^{-d} D²S(a)` (`Matrix.reTraceForce`) is two-sided bounded, from the value normalizer
`ℓ` to the force normalizer `ℓ³` with the paired normalizers `ℓ` and `ℓ³` interchanged (the
`d = 4` normalizers of rs103 §6.1), by `8 (d - 1) κ e^{ρ a₀}` at every rate `ρ ≥ 0`: the factor
`η^{-d} η^{d-4} η² = η⁻²` of `D²S(a) = η^{d-2} D²V(η a)` (`fderiv_fderiv_const_smul_comp_smul`)
enters `isKernelBounded_measuredKernelOfCLM_reTraceForce_of_abs_le` through its coefficients. -/
theorem isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_of_abs_le [Fintype X]
    [DecidableEq X] [Fintype ι] {P : Type*} [PseudoMetricSpace P] (pos : LatticeLink X ι → P)
    {a₀ : ℝ} (hpos : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        dist (pos b) (pos b') ≤ a₀) {ρ : ℝ} (hρ : 0 ≤ ρ) {η : ℝ} (hη : 0 < η)
    {ℓ : LatticeLink X ι → ℝ} (hℓ : ∀ b, 0 < ℓ b)
    (V : (LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) → ℝ)
    (a : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) {c : LatticePlaquette X ι → ℝ}
    (hc : ∀ p, 0 ≤ c p) {κ : ℝ}
    (hV : ∀ (b b' : LatticeLink X ι) (z w : selfAdjoint (Matrix n n ℂ)),
      |fderiv ℝ (fderiv ℝ V) (η • a) (Pi.single b' w) (Pi.single b z)| ≤
        (∑ p : LatticePlaquette X ι, (((pathLinks e p.site (squareWord p)).count b *
          (pathLinks e p.site (squareWord p)).count b' : ℕ) : ℝ) * c p) *
            ‖(w : Matrix n n ℂ)‖ * Matrix.traceNorm (z : Matrix n n ℂ))
    (hκ : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        ℓ b ^ 3 / ℓ b' * ((η ^ 2)⁻¹ * c p) ≤ κ) :
    Matrix.IsKernelBounded ρ pos pos (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ ℓ b ^ 3) ℓ ℓ (fun b ↦ ℓ b ^ 3)
      (Matrix.measuredKernelOfCLM (V := selfAdjoint (Matrix n n ℂ)) (fun _ ↦ η ^ Fintype.card ι)
        (Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ • fderiv ℝ (fderiv ℝ
          fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
            η ^ ((Fintype.card ι : ℤ) - 4) • V (η • Z)) a)))
      (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * κ * Real.exp (ρ * a₀)).toNNReal := by
  have hηd : 0 < η ^ Fintype.card ι := pow_pos hη _
  have hs : (η ^ Fintype.card ι)⁻¹ * (η ^ ((Fintype.card ι : ℤ) - 4) * η ^ 2) =
      (η ^ 2)⁻¹ := by
    rw [zpow_sub₀ hη.ne', zpow_natCast]
    field_simp
  have key : fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
      η ^ ((Fintype.card ι : ℤ) - 4) • V (η • Z)) a =
        (η ^ ((Fintype.card ι : ℤ) - 4) * η ^ 2) • fderiv ℝ (fderiv ℝ V) (η • a) :=
    by
      convert fderiv_fderiv_const_smul_comp_smul (𝕜 := ℝ) V
        (η ^ ((Fintype.card ι : ℤ) - 4)) η a using 6
  rw [key]
  refine isKernelBounded_measuredKernelOfCLM_reTraceForce_of_abs_le e pos hpos hρ
    (c := fun p ↦ (η ^ 2)⁻¹ * c p) (κ := κ)
    (fun p ↦ mul_nonneg (inv_nonneg.2 (sq_nonneg η)) (hc p)) (fun b b' z w ↦ ?_)
    (fun p b b' hb hb' ↦ ?_) (fun p b b' hb hb' ↦ ?_)
  · simp only [smul_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hs, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hη 2))]
    refine (mul_le_mul_of_nonneg_left (hV b b' z w) (inv_nonneg.2 (sq_nonneg η))).trans
      (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun p _ ↦ mul_left_comm _ (η ^ 2)⁻¹ (c p), ← Finset.mul_sum]
    ring
  · rw [abs_of_pos (div_pos (mul_pos (pow_pos (hℓ b) 3) hηd) (hℓ b')), abs_of_pos hηd]
    refine le_of_eq_of_le ?_ (hκ p b b' hb hb')
    field_simp
  · rw [abs_of_pos (mul_pos (div_pos hηd (hℓ b)) (pow_pos (hℓ b') 3)), abs_of_pos hηd]
    refine le_of_eq_of_le ?_ (hκ p b' b hb' hb)
    field_simp

/-- **The measured quartic Hessian kernel of the Wilson action at mesh `η` with link scales**
(research note rs103 (5.2), in the trace normalization; auxiliary toward CMP 102b (189), NOT the
source statement): on a finite lattice, for the quartic remainder `S(a) = η^{d-4} V₄(η a)` of the
`U(n)` Wilson action at mesh `η > 0` (`d = #ι`) summed over a plaquette set `P` (the source
selection `P_in(Ω₀)`, or all plaquettes) and a background of any flux, let the link scales
satisfy `η ≤ ℓ_b` and `ℓ_b ≤ χ ℓ_{b'}` for links `b, b'` of one plaquette, and let the Hermitian
field have `‖a_b‖ ≤ r / ℓ_b`. Then the operator-valued measured kernel (measure `η^d`) of the force
`η^{-d} D²S(a)` is two-sided bounded, from the value normalizer `ℓ` to the force normalizer `ℓ³`
(paired normalizers interchanged), by `64 (d - 1) χ³ r² e^{4r} e^{ρ a₀}` at every rate `ρ ≥ 0`,
when links on a common plaquette have positions within `a₀`; independently of `n` and `η`. The
normalizer factor is `ℓ_b³ ℓ_{b'}⁻¹ η⁻² m_p² ≤ 16 χ³ r²` for the mass `m_p ≤ 4 η χ r / ℓ_b` of
`η a` on `∂p`. On a truncated response tower `χ = L` and `a₀ = 2`
(`TruncatedResponseTower.isKernelBounded_measuredKernelOfCLM_reTraceForce_quarticRemainder`). -/
theorem isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_quarticRemainder [Fintype X]
    [DecidableEq X] [Fintype ι] (P : Finset (LatticePlaquette X ι)) {Q : Type*}
    [PseudoMetricSpace Q] (pos : LatticeLink X ι → Q)
    {a₀ : ℝ} (hpos : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        dist (pos b) (pos b') ≤ a₀) {ρ : ℝ} (hρ : 0 ≤ ρ) {η : ℝ} (hη : 0 < η)
    {ℓ : LatticeLink X ι → ℝ} (hηℓ : ∀ b, η ≤ ℓ b) {χ : ℝ}
    (hχ : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        ℓ b ≤ χ * ℓ b')
    {a : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)} {r : ℝ}
    (ha : ∀ b, ‖(a b : Matrix n n ℂ)‖ ≤ r / ℓ b) :
    Matrix.IsKernelBounded ρ pos pos (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ ℓ b ^ 3) ℓ ℓ (fun b ↦ ℓ b ^ 3)
      (Matrix.measuredKernelOfCLM (V := selfAdjoint (Matrix n n ℂ)) (fun _ ↦ η ^ Fintype.card ι)
        (Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ • fderiv ℝ (fderiv ℝ
          fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
            η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P,
            reTrace n ((((backgroundGenerators e W (η • Z) p.site (squareWord p)).map exp).prod -
              List.expProdTaylor 4 (backgroundGenerators e W (η • Z) p.site (squareWord p))) *
                ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) a)))
      (64 * ((Fintype.card ι - 1 : ℕ) : ℝ) * χ ^ 3 * r ^ 2 * Real.exp (4 * r) *
        Real.exp (ρ * a₀)).toNNReal := by
  have hℓ0 : ∀ b, 0 < ℓ b := fun b ↦ hη.trans_le (hηℓ b)
  have hval (l : LatticeLink X ι) :
      ‖((η • a) l : Matrix n n ℂ)‖ = η * ‖(a l : Matrix n n ℂ)‖ := by
    rw [Pi.smul_apply, selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg hη.le]
  have hr (l : LatticeLink X ι) : 0 ≤ r := by
    have h := mul_nonneg ((norm_nonneg _).trans (ha l)) (hℓ0 l).le
    rwa [div_mul_cancel₀ _ (hℓ0 l).ne'] at h
  refine (isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_of_abs_le e pos hpos hρ hη hℓ0
    (fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P,
      reTrace n ((((backgroundGenerators e W Z p.site (squareWord p)).map exp).prod -
        List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p))) *
          ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) a
    (c := fun p ↦ if p ∈ P then pathMass e (η • a) p.site (squareWord p) ^ 2 *
      Real.exp (pathMass e (η • a) p.site (squareWord p)) / 2 else 0)
    (κ := 8 * χ ^ 3 * r ^ 2 * Real.exp (4 * r))
    (fun p ↦ by
      split_ifs
      · exact div_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) zero_le_two
      · exact le_rfl)
    (fun b b' z w ↦ (abs_fderiv_fderiv_reTrace_quarticRemainder_single_single_le_sum e W P (η • a)
      b b' z w).trans_eq (by simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]))
    (fun p b b' hb hb' ↦ ?_)).mono (le_of_eq (congrArg Real.toNNReal (by ring)))
  split_ifs with hp
  swap
  · have hχ0 : 0 ≤ χ :=
      (div_pos (hℓ0 b) (hℓ0 b')).le.trans ((div_le_iff₀ (hℓ0 b')).2 (hχ p b b' hb hb'))
    have hr0 := hr b
    rw [mul_zero, mul_zero]
    positivity
  have hr0 := hr b
  have hm0 := pathMass_nonneg e (η • a) p.site (squareWord p)
  have hm4 : pathMass e (η • a) p.site (squareWord p) ≤ 4 * r :=
    pathMass_squareWord_le_of_forall_mem e p fun l _ ↦ by
      rw [hval]
      calc η * ‖(a l : Matrix n n ℂ)‖ ≤ η * (r / ℓ l) := mul_le_mul_of_nonneg_left (ha l) hη.le
        _ ≤ r := by
          rw [mul_div_assoc', div_le_iff₀ (hℓ0 l), mul_comm r]
          exact mul_le_mul_of_nonneg_right (hηℓ l) hr0
  have hmb : pathMass e (η • a) p.site (squareWord p) ≤ 4 * (η * χ * r / ℓ b) :=
    pathMass_squareWord_le_of_forall_mem e p fun l hl ↦ by
      rw [hval]
      calc η * ‖(a l : Matrix n n ℂ)‖ ≤ η * (r / ℓ l) := mul_le_mul_of_nonneg_left (ha l) hη.le
        _ ≤ η * χ * r / ℓ b := by
          rw [mul_div_assoc', div_le_div_iff₀ (hℓ0 l) (hℓ0 b)]
          have h := mul_le_mul_of_nonneg_left (hχ p b l hb hl) (mul_nonneg hη.le hr0)
          linarith only [h]
  calc ℓ b ^ 3 / ℓ b' * ((η ^ 2)⁻¹ * (pathMass e (η • a) p.site (squareWord p) ^ 2 *
        Real.exp (pathMass e (η • a) p.site (squareWord p)) / 2))
      ≤ ℓ b ^ 3 / ℓ b' * ((η ^ 2)⁻¹ * ((4 * (η * χ * r / ℓ b)) ^ 2 * Real.exp (4 * r) / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ hm0 hmb 2) (Real.exp_le_exp.2 hm4) (Real.exp_pos _).le
            (sq_nonneg _)) zero_le_two) (inv_nonneg.2 (sq_nonneg η)))
          (div_nonneg (pow_pos (hℓ0 b) 3).le (hℓ0 b').le)
    _ = 8 * χ ^ 2 * r ^ 2 * Real.exp (4 * r) * (ℓ b / ℓ b') := by
        field_simp
        ring
    _ ≤ 8 * χ ^ 2 * r ^ 2 * Real.exp (4 * r) * χ :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (hℓ0 b')).2 (hχ p b b' hb hb')) (by positivity)
    _ = 8 * χ ^ 3 * r ^ 2 * Real.exp (4 * r) := by ring

/-- **The measured curvature-cubic Hessian kernel of the Wilson action at mesh `η` with link
scales** (research note rs103 (5.4), in the trace normalization; auxiliary toward CMP 102b (189),
NOT the source statement): on a finite lattice, for the cubic term times the background defect
`S(a) = η^{d-4} ∑_{p ∈ P} re tr ((T₄ - T₃)(z_p(η a)) (W_p - 1))` of the `U(n)` Wilson action at
mesh `η > 0` over a plaquette set `P`, let the link scales satisfy `η ≤ ℓ_b` and
`ℓ_b ≤ χ ℓ_{b'}` for links `b, b'` of one plaquette, let the background satisfy
`‖W_p - 1‖ ℓ_p² ≤ α η²` at the smallest scale `ℓ_p` of an edge of `p` (some `b ∈ ∂p` with
`‖W_p - 1‖ ℓ_b² ≤ α η²`), and let the Hermitian field have `‖a_b‖ ≤ r / ℓ_b`. Then the
operator-valued measured kernel (measure `η^d`) of the force `η^{-d} D²S(a)` is two-sided
bounded, from `ℓ` to `ℓ³` (paired normalizers interchanged), by `32 (d - 1) χ³ α r e^{ρ a₀}`
at every rate `ρ ≥ 0`, when links on a common plaquette have positions within `a₀`;
independently of `n` and `η`. On a truncated response tower `χ = L`, `a₀ = 2`
(`TruncatedResponseTower.isKernelBounded_measuredKernelOfCLM_reTraceForce_cubicTerm_mul_sub_one`).
-/
theorem isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_cubicTerm_mul_sub_one
    [Fintype X] [DecidableEq X] [Fintype ι] (P : Finset (LatticePlaquette X ι)) {Q : Type*}
    [PseudoMetricSpace Q] (pos : LatticeLink X ι → Q) {a₀ : ℝ} (hpos : ∀ (p : LatticePlaquette X ι)
      (b b' : LatticeLink X ι), b ∈ pathLinks e p.site (squareWord p) →
        b' ∈ pathLinks e p.site (squareWord p) → dist (pos b) (pos b') ≤ a₀)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {η : ℝ} (hη : 0 < η) {ℓ : LatticeLink X ι → ℝ}
    (hηℓ : ∀ b, η ≤ ℓ b) {χ : ℝ}
    (hχ : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        ℓ b ≤ χ * ℓ b') {α : ℝ}
    (hW : ∀ p, ∃ b ∈ pathLinks e p.site (squareWord p),
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ * ℓ b ^ 2 ≤
        α * η ^ 2)
    {a : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)} {r : ℝ}
    (ha : ∀ b, ‖(a b : Matrix n n ℂ)‖ ≤ r / ℓ b) :
    Matrix.IsKernelBounded ρ pos pos (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ ℓ b ^ 3) ℓ ℓ (fun b ↦ ℓ b ^ 3)
      (Matrix.measuredKernelOfCLM (V := selfAdjoint (Matrix n n ℂ)) (fun _ ↦ η ^ Fintype.card ι)
        (Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ • fderiv ℝ (fderiv ℝ
          fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
            η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P,
            reTrace n ((List.expProdTaylor 4 (backgroundGenerators e W (η • Z) p.site
              (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W (η • Z) p.site
                (squareWord p))) *
                  (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) a)))
      (32 * ((Fintype.card ι - 1 : ℕ) : ℝ) * χ ^ 3 * α * r * Real.exp (ρ * a₀)).toNNReal := by
  have hℓ0 : ∀ b, 0 < ℓ b := fun b ↦ hη.trans_le (hηℓ b)
  have hval (l : LatticeLink X ι) :
      ‖((η • a) l : Matrix n n ℂ)‖ = η * ‖(a l : Matrix n n ℂ)‖ := by
    rw [Pi.smul_apply, selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg hη.le]
  have hr (l : LatticeLink X ι) : 0 ≤ r := by
    have h := mul_nonneg ((norm_nonneg _).trans (ha l)) (hℓ0 l).le
    rwa [div_mul_cancel₀ _ (hℓ0 l).ne'] at h
  refine (isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_of_abs_le e pos hpos hρ hη hℓ0
    (fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P,
      reTrace n ((List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p)) -
        List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p))) *
          (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) a
    (c := fun p ↦ if p ∈ P then
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ *
        pathMass e (η • a) p.site (squareWord p) else 0) (κ := 4 * χ ^ 3 * α * r)
    (fun p ↦ by
      split_ifs
      · exact mul_nonneg (norm_nonneg _) (pathMass_nonneg e (η • a) p.site (squareWord p))
      · exact le_rfl)
    (fun b b' z w ↦ (abs_fderiv_fderiv_reTrace_cubicTerm_mul_sub_one_single_single_le_sum e W P
      (η • a) b b' z w).trans_eq
        (by simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]))
    (fun p b b' hb hb' ↦ ?_)).mono (le_of_eq (congrArg Real.toNNReal (by ring)))
  obtain ⟨b₀, hb₀, hδ⟩ := hW p
  have hr0 := hr b
  have hδ0 := norm_nonneg (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) :
    Matrix n n ℂ) - 1)
  have hα0 : 0 ≤ α :=
    (mul_nonneg_iff_of_pos_right (pow_pos hη 2)).1
      ((mul_nonneg hδ0 (sq_nonneg (ℓ b₀))).trans hδ)
  have hχ0 : 0 ≤ χ :=
    (div_pos (hℓ0 b) (hℓ0 b')).le.trans ((div_le_iff₀ (hℓ0 b')).2 (hχ p b b' hb hb'))
  split_ifs with hp
  swap
  · rw [mul_zero, mul_zero]
    positivity
  -- the background defect at the output link: `δ_p ℓ_b ≤ χ α η`
  have hδb : ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ * ℓ b ≤
      χ * α * η := by
    have h₀ : ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ *
        ℓ b₀ ≤ α * η := by
      refine le_of_mul_le_mul_right ?_ (hℓ0 b₀)
      calc _ = ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ *
            ℓ b₀ ^ 2 := by ring
        _ ≤ α * η ^ 2 := hδ
        _ ≤ α * η * ℓ b₀ := by
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_left (hηℓ b₀) (mul_nonneg hα0 hη.le)
    calc _ ≤ ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ *
          (χ * ℓ b₀) := mul_le_mul_of_nonneg_left (hχ p b b₀ hb hb₀) hδ0
      _ = χ * (‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ *
          ℓ b₀) := by ring
      _ ≤ χ * (α * η) := mul_le_mul_of_nonneg_left h₀ hχ0
      _ = χ * α * η := by ring
  have hmb : pathMass e (η • a) p.site (squareWord p) ≤ 4 * (η * χ * r / ℓ b) :=
    pathMass_squareWord_le_of_forall_mem e p fun l hl ↦ by
      rw [hval]
      calc η * ‖(a l : Matrix n n ℂ)‖ ≤ η * (r / ℓ l) := mul_le_mul_of_nonneg_left (ha l) hη.le
        _ ≤ η * χ * r / ℓ b := by
          rw [mul_div_assoc', div_le_div_iff₀ (hℓ0 l) (hℓ0 b)]
          have h := mul_le_mul_of_nonneg_left (hχ p b l hb hl) (mul_nonneg hη.le hr0)
          linarith only [h]
  calc ℓ b ^ 3 / ℓ b' * ((η ^ 2)⁻¹ *
        (‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ *
          pathMass e (η • a) p.site (squareWord p)))
      ≤ ℓ b ^ 3 / ℓ b' * ((η ^ 2)⁻¹ *
        (‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ *
          (4 * (η * χ * r / ℓ b)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmb hδ0)
          (inv_nonneg.2 (sq_nonneg η))) (div_nonneg (pow_pos (hℓ0 b) 3).le (hℓ0 b').le)
    _ = 4 * χ * r * (ℓ b / ℓ b') *
        (‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ * ℓ b) / η := by
        field_simp
    _ ≤ 4 * χ * r * χ * (χ * α * η) / η :=
        div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left
          ((div_le_iff₀ (hℓ0 b')).2 (hχ p b b' hb hb')) (by positivity)) hδb
          (mul_nonneg hδ0 (hℓ0 b).le) (by positivity)) hη.le
    _ = 4 * χ ^ 3 * α * r := by
        field_simp

/-- **The measured Hessian kernel of the quadratic Wilson term times the background defect, at
layer scales** (the raw curvature defect of research note rs103 (4.12), in the trace
normalization; auxiliary toward CMP 102b (189), NOT the source statement): on a finite lattice,
for `S(a) = η^{d-4} ∑_p re tr ((T₃ - T₂)(z_p(η a)) (W_p - 1))` at mesh `η > 0`, link scales with
`η ≤ ℓ_b` and `ℓ_b ≤ χ ℓ_{b'}` for links `b, b'` of one plaquette, and a background with
`‖W_p - 1‖ ℓ_p² ≤ α η²` at the smallest scale `ℓ_p` of an edge of `p` (some `b ∈ ∂p` with
`‖W_p - 1‖ ℓ_b² ≤ α η²`), the operator-valued measured kernel (measure `η^d`) of the force
`η^{-d} D²S(a)` is two-sided bounded, from `ℓ` to `ℓ³` (paired normalizers interchanged), by
`8 (d - 1) χ³ α e^{ρ a₀}` at every rate `ρ ≥ 0` and every field `a`, when links on a common
plaquette have positions within `a₀`; independently of `n` and `η`. This bounds the Hessian of
the quadratic term; the raw `K - CᵗC` of rs103 (4.9)–(4.12) is `-2` times that term
(`backgroundHessian_reTrace_sub_sum_reTrace_covariantCurlC_eq`), and its force kernel at mesh
`η` is `isKernelBounded_reTraceForce_scaled_backgroundHessian_sub_covariantCurlC`; on a truncated
response tower `χ = L`, `a₀ = 2`
(`TruncatedResponseTower.isKernelBounded_measuredKernelOfCLM_reTraceForce_quadraticTerm_mul_
sub_one`). -/
theorem isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_quadraticTerm_mul_sub_one
    [Fintype X] [DecidableEq X] [Fintype ι] {P : Type*} [PseudoMetricSpace P]
    (pos : LatticeLink X ι → P) {a₀ : ℝ} (hpos : ∀ (p : LatticePlaquette X ι)
      (b b' : LatticeLink X ι), b ∈ pathLinks e p.site (squareWord p) →
        b' ∈ pathLinks e p.site (squareWord p) → dist (pos b) (pos b') ≤ a₀)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {η : ℝ} (hη : 0 < η) {ℓ : LatticeLink X ι → ℝ}
    (hηℓ : ∀ b, η ≤ ℓ b) {χ : ℝ}
    (hχ : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        ℓ b ≤ χ * ℓ b') {α : ℝ}
    (hW : ∀ p, ∃ b ∈ pathLinks e p.site (squareWord p),
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ * ℓ b ^ 2 ≤
        α * η ^ 2)
    (a : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) :
    Matrix.IsKernelBounded ρ pos pos (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ ℓ b ^ 3) ℓ ℓ (fun b ↦ ℓ b ^ 3)
      (Matrix.measuredKernelOfCLM (V := selfAdjoint (Matrix n n ℂ)) (fun _ ↦ η ^ Fintype.card ι)
        (Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ • fderiv ℝ (fderiv ℝ
          fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
            η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p,
            reTrace n ((List.expProdTaylor 3 (backgroundGenerators e W (η • Z) p.site
              (squareWord p)) - List.expProdTaylor 2 (backgroundGenerators e W (η • Z) p.site
                (squareWord p))) *
                  (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) a)))
      (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * χ ^ 3 * α * Real.exp (ρ * a₀)).toNNReal := by
  have hℓ0 : ∀ b, 0 < ℓ b := fun b ↦ hη.trans_le (hηℓ b)
  refine (isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_of_abs_le e pos hpos hρ hη hℓ0
    (fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p,
      reTrace n ((List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p)) -
        List.expProdTaylor 2 (backgroundGenerators e W Z p.site (squareWord p))) *
          (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) a
    (c := fun p ↦ ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖)
    (κ := χ ^ 3 * α) (fun p ↦ norm_nonneg _)
    (abs_fderiv_fderiv_reTrace_quadraticTerm_mul_sub_one_single_single_le_sum e W (η • a))
    (fun p b b' hb hb' ↦ ?_)).mono (le_of_eq (congrArg Real.toNNReal (by ring)))
  obtain ⟨b₀, hb₀, hδ⟩ := hW p
  have hδ0 := norm_nonneg (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) :
    Matrix n n ℂ) - 1)
  have hχ0 : 0 ≤ χ :=
    (div_pos (hℓ0 b) (hℓ0 b')).le.trans ((div_le_iff₀ (hℓ0 b')).2 (hχ p b b' hb hb'))
  have h1 : ℓ b / ℓ b' ≤ χ := (div_le_iff₀ (hℓ0 b')).2 (hχ p b b' hb hb')
  have h2 : ℓ b ^ 2 ≤ (χ * ℓ b₀) ^ 2 :=
    pow_le_pow_left₀ (hℓ0 b).le (hχ p b b₀ hb hb₀) 2
  calc ℓ b ^ 3 / ℓ b' * ((η ^ 2)⁻¹ *
        ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖)
      = ℓ b / ℓ b' * ℓ b ^ 2 *
        ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ / η ^ 2 := by
        field_simp
    _ ≤ χ * (χ * ℓ b₀) ^ 2 *
        ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ / η ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (sq_nonneg _) hχ0) hδ0) (sq_nonneg η)
    _ = χ ^ 3 * (‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ *
        ℓ b₀ ^ 2) / η ^ 2 := by ring
    _ ≤ χ ^ 3 * (α * η ^ 2) / η ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (pow_nonneg hχ0 3))
          (sq_nonneg η)
    _ = χ ^ 3 * α := by
        field_simp

open scoped MatrixOrder ComplexOrder in
/-- **`re tr` is the real part of the positive matrix trace**: `reTrace n` is
`Re ∘ (Matrix.tracePositiveLinearMap n ℂ ℂ)`, the real functional of the positive-trace
statements (`backgroundHessian_sub_sum_covariantCurlC_eq`) at `τ = tr`. -/
theorem reCLM_comp_tracePositiveLinearMap_eq_reTrace :
    Complex.reCLM.comp ((PositiveContinuousLinearMap.ofClass
      (Matrix.tracePositiveLinearMap n ℂ ℂ) : Matrix n n ℂ →L[ℂ] ℂ).restrictScalars ℝ) =
      reTrace n :=
  ContinuousLinearMap.ext fun _ ↦ rfl

open scoped MatrixOrder ComplexOrder in
/-- **The raw curvature defect of the `U(n)` Hessian at `re tr`** (research note rs103
(4.9)–(4.10), exact form, at the matrix trace): for a background of any flux,
`K(Y) - ∑_{p ∈ P} re tr (C_p²) = -2 ∑_{p ∈ P} re tr ((T₃ - T₂)(z_p(Y)) (W_p - 1))`, `K` the
Hessian of the action at `re tr` (`backgroundHessian`) and `C_p` the covariant curl
(`backgroundHessian_sub_sum_covariantCurlC_eq` at `τ = tr`,
`reCLM_comp_tracePositiveLinearMap_eq_reTrace`). -/
theorem backgroundHessian_reTrace_sub_sum_reTrace_covariantCurlC_eq
    (P : Finset (LatticePlaquette X ι)) (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) :
    backgroundHessian e W (reTrace n) P Y -
        ∑ p ∈ P, reTrace n (covariantCurlC e W (fun l ↦ (Y l : Matrix n n ℂ)) p *
          covariantCurlC e W (fun l ↦ (Y l : Matrix n n ℂ)) p) =
      -2 * ∑ p ∈ P, reTrace n ((List.expProdTaylor 3 (backgroundGenerators e W Y p.site
        (squareWord p)) - List.expProdTaylor 2 (backgroundGenerators e W Y p.site
          (squareWord p))) *
            (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1)) := by
  have h := backgroundHessian_sub_sum_covariantCurlC_eq e W (Matrix.tracePositiveLinearMap n ℂ ℂ)
    Matrix.tracePositiveLinearMap_mul_comm P Y
  rw [reCLM_comp_tracePositiveLinearMap_eq_reTrace] at h
  exact h

/-- **The measured kernel of the raw curvature defect `K - CᵗC` at layer scales** (research note
rs103 (4.12), first line of (5.8), in the source normalization; auxiliary toward CMP 102b (189),
NOT the source statement): on a finite lattice, for the quadratic form
`Φ_η(a) = η^{d-4} (K(η a) - ∑_p re tr (C_p(η a)²))` at mesh `η > 0` (`K` the `U(n)` Hessian at
`re tr`, `C_p` the covariant curl; `Φ_η(a) = η^{d-2} (K - CᵗC)[a, a]`), whose bilinear form is
`½ D²Φ_η(0)`, link scales with `η ≤ ℓ_b` and `ℓ_b ≤ χ ℓ_{b'}` for links `b, b'` of one
plaquette, and a background with `‖W_p - 1‖ ℓ_p² ≤ α η²` at the smallest scale `ℓ_p` of an edge
of `p`, the operator-valued measured kernel (measure `η^d`) of the force `η^{-d} ½ D²Φ_η(0)` is
two-sided bounded, from `ℓ` to `ℓ³` (paired normalizers interchanged), by
`8 (d - 1) χ³ α e^{ρ a₀}` at every rate `ρ ≥ 0`, when links on a common plaquette have positions
within `a₀`; independently of `n` and `η`. Proof: `Φ_η = -2 S` for the quadratic term
`S(a) = η^{d-4} ∑_p re tr ((T₃ - T₂)(z_p(η a)) (W_p - 1))`
(`backgroundHessian_reTrace_sub_sum_reTrace_covariantCurlC_eq`), so the force is minus that of
`isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_quadraticTerm_mul_sub_one` at `a = 0`
(`IsKernelBounded.neg`). -/
theorem isKernelBounded_reTraceForce_scaled_backgroundHessian_sub_covariantCurlC
    [Fintype X] [DecidableEq X] [Fintype ι] {P : Type*} [PseudoMetricSpace P]
    (pos : LatticeLink X ι → P) {a₀ : ℝ} (hpos : ∀ (p : LatticePlaquette X ι)
      (b b' : LatticeLink X ι), b ∈ pathLinks e p.site (squareWord p) →
        b' ∈ pathLinks e p.site (squareWord p) → dist (pos b) (pos b') ≤ a₀)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {η : ℝ} (hη : 0 < η) {ℓ : LatticeLink X ι → ℝ}
    (hηℓ : ∀ b, η ≤ ℓ b) {χ : ℝ}
    (hχ : ∀ (p : LatticePlaquette X ι) (b b' : LatticeLink X ι),
      b ∈ pathLinks e p.site (squareWord p) → b' ∈ pathLinks e p.site (squareWord p) →
        ℓ b ≤ χ * ℓ b') {α : ℝ}
    (hW : ∀ p, ∃ b ∈ pathLinks e p.site (squareWord p),
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ * ℓ b ^ 2 ≤
        α * η ^ 2) :
    Matrix.IsKernelBounded ρ pos pos (fun _ ↦ η ^ Fintype.card ι) (fun _ ↦ η ^ Fintype.card ι)
      (fun b ↦ ℓ b ^ 3) ℓ ℓ (fun b ↦ ℓ b ^ 3)
      (Matrix.measuredKernelOfCLM (V := selfAdjoint (Matrix n n ℂ)) (fun _ ↦ η ^ Fintype.card ι)
        (Matrix.reTraceForce ((η ^ Fintype.card ι)⁻¹ • (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ
          fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
            η ^ ((Fintype.card ι : ℤ) - 4) • (backgroundHessian e W (reTrace n) Finset.univ
              (η • Z) - ∑ p, reTrace n (covariantCurlC e W (fun l ↦ ((η • Z) l : Matrix n n ℂ))
                p * covariantCurlC e W (fun l ↦ ((η • Z) l : Matrix n n ℂ)) p))) 0)))
      (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * χ ^ 3 * α * Real.exp (ρ * a₀)).toNNReal := by
  have key := (isKernelBounded_measuredKernelOfCLM_reTraceForce_scaled_quadraticTerm_mul_sub_one
    e W pos hpos hρ hη hηℓ hχ hW 0).neg
  obtain ⟨q, hq⟩ : ∃ q : (LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) → ℝ,
      q = (fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p,
      reTrace n ((List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p)) -
        List.expProdTaylor 2 (backgroundGenerators e W Z p.site (squareWord p))) *
          (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) :=
    ⟨_, rfl⟩
  have hfun : (fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
            η ^ ((Fintype.card ι : ℤ) - 4) • (backgroundHessian e W (reTrace n) Finset.univ
              (η • Z) - ∑ p, reTrace n (covariantCurlC e W (fun l ↦ ((η • Z) l : Matrix n n ℂ))
                p * covariantCurlC e W (fun l ↦ ((η • Z) l : Matrix n n ℂ)) p))) =
      fun Z ↦ (η ^ ((Fintype.card ι : ℤ) - 4) * -2) • q (η • Z) := by
    funext Z
    rw [backgroundHessian_reTrace_sub_sum_reTrace_covariantCurlC_eq e W Finset.univ (η • Z), hq,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  have h1 : fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
            η ^ ((Fintype.card ι : ℤ) - 4) • (backgroundHessian e W (reTrace n) Finset.univ
              (η • Z) - ∑ p, reTrace n (covariantCurlC e W (fun l ↦ ((η • Z) l : Matrix n n ℂ))
                p * covariantCurlC e W (fun l ↦ ((η • Z) l : Matrix n n ℂ)) p))) 0 =
      (η ^ ((Fintype.card ι : ℤ) - 4) * -2 * η ^ 2) • fderiv ℝ (fderiv ℝ q) (η • 0) := by
    rw [hfun]
    exact fderiv_fderiv_const_smul_comp_smul (𝕜 := ℝ) q _ η 0
  have h2 : fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
            η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p,
            reTrace n ((List.expProdTaylor 3 (backgroundGenerators e W (η • Z) p.site
              (squareWord p)) - List.expProdTaylor 2 (backgroundGenerators e W (η • Z) p.site
                (squareWord p))) *
                  (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) 0 =
      (η ^ ((Fintype.card ι : ℤ) - 4) * η ^ 2) • fderiv ℝ (fderiv ℝ q) (η • 0) := by
    rw [hq]
    convert fderiv_fderiv_const_smul_comp_smul (𝕜 := ℝ)
      (fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p,
        reTrace n ((List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p)) -
          List.expProdTaylor 2 (backgroundGenerators e W Z p.site (squareWord p))) *
            (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1)))
      (η ^ ((Fintype.card ι : ℤ) - 4)) η 0 using 6
  convert key using 1
  rw [h1, h2]
  have hB : (η ^ Fintype.card ι)⁻¹ • (2⁻¹ : ℝ) • ((η ^ ((Fintype.card ι : ℤ) - 4) * -2 * η ^ 2) •
      fderiv ℝ (fderiv ℝ q) (η • 0)) = -((η ^ Fintype.card ι)⁻¹ •
        ((η ^ ((Fintype.card ι : ℤ) - 4) * η ^ 2) • fderiv ℝ (fderiv ℝ q) (η • 0))) := by
    ext w w'
    change (η ^ Fintype.card ι)⁻¹ * (2⁻¹ * ((η ^ ((Fintype.card ι : ℤ) - 4) * -2 * η ^ 2) *
      fderiv ℝ (fderiv ℝ q) (η • 0) w w')) = -((η ^ Fintype.card ι)⁻¹ *
        ((η ^ ((Fintype.card ι : ℤ) - 4) * η ^ 2) * fderiv ℝ (fderiv ℝ q) (η • 0) w w'))
    ring
  rw [hB]
  ext x z v
  rw [Matrix.neg_apply, neg_apply, Matrix.measuredKernelOfCLM_apply,
    Matrix.measuredKernelOfCLM_apply, Matrix.reTraceForce, Matrix.reTraceForce,
    ContinuousLinearMap.comp_neg, neg_apply, Pi.neg_apply, smul_neg]

/-- **The flat-trace cubic force is homogeneous of degree two**: on a finite lattice, the
trace-dual gradient `G_b(Y) = (reTraceGradient (DF(Y)))(b)` of the flat-trace cubic term
`F(Y) = ∑_{p ∈ P} re tr ((T₄ - T₃)(z_p(Y)))` at a link `b` satisfies `G_b(c Y) = c² G_b(Y)`
(`sum_flatCubicTerm_smul`, `fderiv_smul_of_homogeneous`). -/
theorem reTraceGradient_fderiv_sum_flatCubicTerm_smul [Finite X] [DecidableEq X] [Finite ι]
    (P : Finset (LatticePlaquette X ι)) (b : LatticeLink X ι) (c : ℝ)
    (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) :
    Matrix.reTraceGradient (fderiv ℝ (fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
      ∑ p ∈ P, reTrace n (List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p)) -
        List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p)))) (c • Y)) b =
      c ^ 2 • Matrix.reTraceGradient (fderiv ℝ (fun Z : LatticeLink X ι →
        selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
          (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
            (backgroundGenerators e W Z p.site (squareWord p)))) Y) b := by
  cases nonempty_fintype X
  cases nonempty_fintype ι
  rw [fderiv_smul_of_homogeneous (k := 1)
    (fun c Y ↦ sum_flatCubicTerm_smul e W (reTrace n) P c Y), map_smul]
  rfl

/-- **The flat-trace cubic force is bounded by the square of a jet seminorm** (research note
rs70 (5.8) in lattice units at one scale; auxiliary toward CMP 102b (189), NOT the source
statement): on a finite lattice, at `b = (x, μ)` on a full star of `P` (`hfull`), with
`‖W_p - 1‖ ≤ κ/s²` on the plaquettes of `P` through `b` and `1 ≤ s`, if a seminorm `q` dominates
the stencil reads of `norm_le_of_re_trace_mul_eq_deriv_flatCubicTerm_of_scale` (`s` times the
transported increments and the star values, `s²` times the covariant differences), then the
trace-dual force of the flat-trace cubic term has `‖G_b(Y)‖ ≤ (22 + 32 κ)(d - 1) s⁻³ q(Y)²`.
The covariant jet norm is a witness of `q`
(`norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_of_scale`). -/
theorem norm_reTraceGradient_fderiv_sum_flatCubicTerm_le [Finite X] [DecidableEq X] [Fintype ι]
    (P : Finset (LatticePlaquette X ι)) (x : X) (μ : ι) {s κ : ℝ} (hs : 1 ≤ s) (hκ : 0 ≤ κ)
    (q : Seminorm ℝ (LatticeLink X ι → selfAdjoint (Matrix n n ℂ)))
    (ha : ∀ Y, ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ∀ y ∈ curlIncrements e W Y p, s * ‖y‖ ≤ q Y)
    (hg : ∀ Y, ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      s ^ 2 * ‖unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) -
          (Y ⟨p.site, p.dir2⟩ : Matrix n n ℂ)‖ ≤ q Y ∧
        s ^ 2 * ‖unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) -
          (Y ⟨p.site, p.dir1⟩ : Matrix n n ℂ)‖ ≤ q Y)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ κ / s ^ 2)
    (hpair : ∀ Y ν, 0 < min (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν)
        (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) →
      s * ‖(Y ⟨x, μ⟩ : Matrix n n ℂ)‖ ≤ q Y ∧ s * ‖(Y ⟨x, ν⟩ : Matrix n n ℂ)‖ ≤ q Y ∧
      s * ‖(Y ⟨x - e ν, μ⟩ : Matrix n n ℂ)‖ ≤ q Y ∧ s * ‖(Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ q Y ∧
      s ^ 2 * ‖unitaryConj (W ⟨x, μ⟩) (Y ⟨x + e μ, ν⟩) - (Y ⟨x, ν⟩ : Matrix n n ℂ)‖ ≤ q Y ∧
      s ^ 2 * ‖unitaryConj (W ⟨x, ν⟩) (Y ⟨x + e ν, μ⟩) - (Y ⟨x, μ⟩ : Matrix n n ℂ)‖ ≤ q Y ∧
      s ^ 2 * ‖unitaryConj (W ⟨x - e ν, μ⟩) (Y ⟨x - e ν + e μ, ν⟩) -
        (Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ q Y ∧
      s ^ 2 * ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, μ⟩) - (Y ⟨x - e ν, μ⟩ : Matrix n n ℂ)‖ ≤
        q Y ∧
      s ^ 2 * ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, ν⟩) - (Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤
        q Y)
    (hfull : ∀ ν, symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν =
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν)
    (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) :
    ‖((Matrix.reTraceGradient (fderiv ℝ (fun Z : LatticeLink X ι →
        selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
          (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
            (backgroundGenerators e W Z p.site (squareWord p)))) Y) ⟨x, μ⟩ :
              selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤
      (22 + 32 * κ) * ((Fintype.card ι - 1 : ℕ) : ℝ) / s ^ 3 * q Y ^ 2 := by
  cases nonempty_fintype X
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hs2 : 0 < s ^ 2 := by positivity
  have hd := (contDiff_sum_flatCubicTerm (k := 1) e W (reTrace n) P).differentiable
    (by norm_num) Y
  have hG : ∀ z : selfAdjoint (Matrix n n ℂ), (((Matrix.reTraceGradient (fderiv ℝ
      (fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n
        (List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p)))) Y) ⟨x, μ⟩ :
            selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) * z).trace.re =
      deriv (fun t : ℝ ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4 (backgroundGenerators e W
        (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
          (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
            (Y + t • (Pi.single ⟨x, μ⟩ z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)))
              p.site (squareWord p)))) 0 := fun z ↦ by
    rw [Matrix.re_trace_reTraceGradient_apply_mul]
    exact (hd.lineDeriv_eq_fderiv).symm
  have h := norm_le_of_re_trace_mul_eq_deriv_flatCubicTerm_of_scale e W P Y x μ
    (apply_nonneg q Y) hs hκ
    (fun p hp hb y hy ↦ (le_div_iff₀' hs0).2 (ha Y p hp hb y hy))
    (fun p hp hb ↦ ⟨(le_div_iff₀' hs2).2 (hg Y p hp hb).1, (le_div_iff₀' hs2).2 (hg Y p hp hb).2⟩)
    hδ (fun ν hν ↦ by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hpair Y ν hν
      exact ⟨(le_div_iff₀' hs0).2 h1, (le_div_iff₀' hs0).2 h2, (le_div_iff₀' hs0).2 h3,
        (le_div_iff₀' hs0).2 h4, (le_div_iff₀' hs2).2 h5, (le_div_iff₀' hs2).2 h6,
        (le_div_iff₀' hs2).2 h7, (le_div_iff₀' hs2).2 h8, (le_div_iff₀' hs2).2 h9⟩)
    hfull hG
  exact h.1.trans_eq (by ring)

/-- **The Hessian of the flat-trace cubic term in force form** (the real form of research note
rs103 (5.5) for the flat cubic, lattice units at one scale; auxiliary toward CMP 102b (189), NOT
the source statement): in the setting of `norm_reTraceGradient_fderiv_sum_flatCubicTerm_le`, the
trace-dual force of the Hessian of `F(Y) = ∑_{p ∈ P} re tr ((T₄ - T₃)(z_p(Y)))` at `b` obeys
`‖(reTraceForce (D²F(a)) u)(b)‖ ≤ 4 (22 + 32 κ)(d - 1) s⁻³ q(a) q(u)`: the force `G_b` is a
`C²` map homogeneous of degree two (`reTraceGradient_fderiv_sum_flatCubicTerm_smul`), hence a
quadratic map, and `QuadraticMap.norm_fderiv_apply_le_of_homogeneous` applies. No analyticity
radius is used. -/
theorem norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le [Finite X] [DecidableEq X] [Fintype ι]
    (P : Finset (LatticePlaquette X ι)) (x : X) (μ : ι) {s κ : ℝ} (hs : 1 ≤ s) (hκ : 0 ≤ κ)
    (q : Seminorm ℝ (LatticeLink X ι → selfAdjoint (Matrix n n ℂ)))
    (ha : ∀ Y, ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ∀ y ∈ curlIncrements e W Y p, s * ‖y‖ ≤ q Y)
    (hg : ∀ Y, ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      s ^ 2 * ‖unitaryConj (W ⟨p.site, p.dir1⟩) (Y ⟨p.site + e p.dir1, p.dir2⟩) -
          (Y ⟨p.site, p.dir2⟩ : Matrix n n ℂ)‖ ≤ q Y ∧
        s ^ 2 * ‖unitaryConj (W ⟨p.site, p.dir2⟩) (Y ⟨p.site + e p.dir2, p.dir1⟩) -
          (Y ⟨p.site, p.dir1⟩ : Matrix n n ℂ)‖ ≤ q Y)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ κ / s ^ 2)
    (hpair : ∀ Y ν, 0 < min (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν)
        (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) →
      s * ‖(Y ⟨x, μ⟩ : Matrix n n ℂ)‖ ≤ q Y ∧ s * ‖(Y ⟨x, ν⟩ : Matrix n n ℂ)‖ ≤ q Y ∧
      s * ‖(Y ⟨x - e ν, μ⟩ : Matrix n n ℂ)‖ ≤ q Y ∧ s * ‖(Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ q Y ∧
      s ^ 2 * ‖unitaryConj (W ⟨x, μ⟩) (Y ⟨x + e μ, ν⟩) - (Y ⟨x, ν⟩ : Matrix n n ℂ)‖ ≤ q Y ∧
      s ^ 2 * ‖unitaryConj (W ⟨x, ν⟩) (Y ⟨x + e ν, μ⟩) - (Y ⟨x, μ⟩ : Matrix n n ℂ)‖ ≤ q Y ∧
      s ^ 2 * ‖unitaryConj (W ⟨x - e ν, μ⟩) (Y ⟨x - e ν + e μ, ν⟩) -
        (Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤ q Y ∧
      s ^ 2 * ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, μ⟩) - (Y ⟨x - e ν, μ⟩ : Matrix n n ℂ)‖ ≤
        q Y ∧
      s ^ 2 * ‖unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, ν⟩) - (Y ⟨x - e ν, ν⟩ : Matrix n n ℂ)‖ ≤
        q Y)
    (hfull : ∀ ν, symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν =
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν)
    (a u : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) :
    ‖((Matrix.reTraceForce (fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι →
        selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
          (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
            (backgroundGenerators e W Z p.site (squareWord p)))) a) u ⟨x, μ⟩ :
              selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤
      4 * ((22 + 32 * κ) * ((Fintype.card ι - 1 : ℕ) : ℝ) / s ^ 3) * q a * q u := by
  cases nonempty_fintype X
  have hF := contDiff_sum_flatCubicTerm (k := 3) e W (reTrace n) P
  have hF' := hF.fderiv_right (m := 2) (by norm_num)
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LatticeLink X ι ↦
    selfAdjoint (Matrix n n ℂ)) ⟨x, μ⟩).comp
      (Matrix.reTraceGradient (n := n) (I := LatticeLink X ι))
  have hG2 := L.contDiff.comp hF'
  have h := QuadraticMap.norm_fderiv_apply_le_of_homogeneous hG2
    (fun c Y ↦ reTraceGradient_fderiv_sum_flatCubicTerm_smul e W P ⟨x, μ⟩ c Y) q
    (norm_reTraceGradient_fderiv_sum_flatCubicTerm_le e W P x μ hs hκ q ha hg hδ hpair hfull) a u
  have hD : fderiv ℝ (⇑L ∘ fderiv ℝ fun Z : LatticeLink X ι →
        selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
          (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
            (backgroundGenerators e W Z p.site (squareWord p)))) a =
      L.comp (fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι →
        selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
          (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
            (backgroundGenerators e W Z p.site (squareWord p)))) a) :=
    (L.hasFDerivAt.comp a ((hF'.differentiable (by norm_num)) a).hasFDerivAt).fderiv
  rw [hD] at h
  exact h

/-- **The flat-trace cubic Hessian in the covariant jet norm** (rs103 (5.5) real form, lattice
units at one scale; auxiliary toward CMP 102b (189), NOT the source statement): on a finite
lattice, at `b = (x, μ)` on a full star of `P` with `‖W_p - 1‖ ≤ κ/s²` on the plaquettes of `P`
through `b` and `1 ≤ s`, `‖(reTraceForce (D²F(a)) u)(b)‖ ≤ 4 (22 + 32 κ)(d - 1) s⁻³ ‖a‖ ‖u‖` in
the covariant jet norm (`covariantGradScaling`) with any weights `w`, `w'` with `s ≤ w` on the
links and `s² ≤ w'` on the covariant differences read by the stencil of
`norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le` (`hwl`, `hwg`, `hwp`): the jet norm then
dominates those reads. Constant weights `s`, `s²` are a witness
(`norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_of_scale`); the layer weights `L^{j(l)}`,
`L^{2 j(l)}` of a truncated response tower at `s = L^{j(b) - 1}` are the multiscale witness of
rs103 (5.7) (`TruncatedResponseTower.srcScale_pow_three_mul_norm_reTraceForce_fderiv_fderiv_sum_
flatCubicTerm_le`). -/
theorem norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_covariantGradScaling
    [Fintype X] [DecidableEq X] [Fintype ι]
    (P : Finset (LatticePlaquette X ι)) (x : X) (μ : ι) {s κ : ℝ} (hs : 1 ≤ s) (hκ : 0 ≤ κ)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ κ / s ^ 2)
    (hfull : ∀ ν, symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν =
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν)
    {w : LatticeLink X ι → ℝ} (hw : ∀ l, 0 < w l) {w' : LatticeLink X ι × ι → ℝ}
    (hw' : ∀ k, 0 ≤ w' k)
    (hwl : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), s ≤ w l)
    (hwg : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      s ^ 2 ≤ w' (⟨p.site, p.dir2⟩, p.dir1) ∧ s ^ 2 ≤ w' (⟨p.site, p.dir1⟩, p.dir2))
    (hwp : ∀ ν, 0 < min (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν)
        (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) →
      s ≤ w ⟨x, μ⟩ ∧ s ≤ w ⟨x, ν⟩ ∧ s ≤ w ⟨x - e ν, μ⟩ ∧ s ≤ w ⟨x - e ν, ν⟩ ∧
      s ^ 2 ≤ w' (⟨x, ν⟩, μ) ∧ s ^ 2 ≤ w' (⟨x, μ⟩, ν) ∧ s ^ 2 ≤ w' (⟨x - e ν, ν⟩, μ) ∧
      s ^ 2 ≤ w' (⟨x - e ν, μ⟩, ν) ∧ s ^ 2 ≤ w' (⟨x - e ν, ν⟩, ν))
    (a u : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) :
    ‖((Matrix.reTraceForce (fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι →
        selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
          (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
            (backgroundGenerators e W Z p.site (squareWord p)))) a) u ⟨x, μ⟩ :
              selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤
      4 * ((22 + 32 * κ) * ((Fintype.card ι - 1 : ℕ) : ℝ) / s ^ 3) *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) e W w hw w' hw')
            fun l ↦ (a l : Matrix n n ℂ)‖ *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) e W w hw w' hw')
            fun l ↦ (u l : Matrix n n ℂ)‖ := by
  let S := covariantGradScaling (A := Matrix n n ℂ) e W w hw w' hw'
  let q : Seminorm ℝ (LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) :=
    ((normSeminorm ℂ (ScaledSup S)).restrictScalars ℝ).comp
      (((ScaledSup.equiv S).symm.toLinearMap.restrictScalars ℝ) ∘ₗ
        LinearMap.compLeft (selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype _)
  have hq : ∀ Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ),
      q Y = ‖ScaledSup.ofFun S fun l ↦ (Y l : Matrix n n ℂ)‖ := fun _ ↦ rfl
  have hv : ∀ Y (l : LatticeLink X ι), s ≤ w l → s * ‖(Y l : Matrix n n ℂ)‖ ≤ q Y :=
    fun Y l h ↦ (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (by
      rw [hq]
      exact weight_mul_norm_le_covariantGradScaling e W hw hw' (fun l ↦ (Y l : Matrix n n ℂ)) l)
  have hd : ∀ Y (l : LatticeLink X ι) (ν : ι), s ^ 2 ≤ w' (l, ν) → s ^ 2 *
      ‖unitaryConj (W ⟨l.site, ν⟩) (Y ⟨l.site + e ν, l.dir⟩) - (Y l : Matrix n n ℂ)‖ ≤ q Y :=
    fun Y l ν h ↦ (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (by
      rw [hq]
      exact derWeight_mul_norm_le_covariantGradScaling e W hw hw'
        (fun l ↦ (Y l : Matrix n n ℂ)) l ν)
  have hd' : ∀ Y (y : X) (μ' ν : ι), s ^ 2 ≤ w' (⟨y - e ν, μ'⟩, ν) →
      s ^ 2 * ‖unitaryConj (W ⟨y - e ν, ν⟩) (Y ⟨y, μ'⟩) - (Y ⟨y - e ν, μ'⟩ : Matrix n n ℂ)‖ ≤
        q Y := fun Y y μ' ν h ↦ by
    have h' := hd Y ⟨y - e ν, μ'⟩ ν h
    simp only [sub_add_cancel] at h'
    exact h'
  exact norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le e W P x μ hs hκ q
    (fun Y p hp hb y hy ↦ by
      obtain ⟨l, hl, hn⟩ := exists_norm_eq_of_mem_curlIncrements e W Y p y hy
      rw [hn]
      exact hv Y l (hwl p hp hb l hl))
    (fun Y p hp hb ↦ ⟨hd Y ⟨p.site, p.dir2⟩ p.dir1 (hwg p hp hb).1,
      hd Y ⟨p.site, p.dir1⟩ p.dir2 (hwg p hp hb).2⟩) hδ
    (fun Y ν hν ↦ by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hwp ν hν
      exact ⟨hv Y _ h1, hv Y _ h2, hv Y _ h3, hv Y _ h4, hd Y ⟨x, ν⟩ μ h5, hd Y ⟨x, μ⟩ ν h6,
        hd Y ⟨x - e ν, ν⟩ μ h7, hd' Y x μ ν h8, hd' Y x ν ν h9⟩) hfull a u

/-- **The flat-trace cubic Hessian in the covariant jet norm at one scale** (rs103 (5.5) real
form, lattice units; auxiliary toward CMP 102b (189), NOT the source statement): on a finite
lattice, at `b = (x, μ)` on a full star of `P` with `‖W_p - 1‖ ≤ κ/s²` on the plaquettes of `P`
through `b`, `1 ≤ s`, and fields `a`, `u` with `s ‖a(l)‖ ≤ r`, `s² ‖(∇_ν a)(l)‖ ≤ r`,
`s ‖u(l)‖ ≤ r'`, `s² ‖(∇_ν u)(l)‖ ≤ r'` on every link (`∇` the forward covariant difference of
`covariantGradScaling`),
`‖(reTraceForce (D²F(a)) u)(b)‖ ≤ 4 (22 + 32 κ)(d - 1) s⁻³ r r'`: the radii bound the covariant
jet norm of `norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_covariantGradScaling`. The
multiscale (layer-dependent) instance: `TruncatedResponseTower.srcScale_pow_three_mul_norm_
reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le`. -/
theorem norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_of_scale
    [Finite X] [DecidableEq X] [Fintype ι]
    (P : Finset (LatticePlaquette X ι)) (x : X) (μ : ι) {s κ r r' : ℝ} (hs : 1 ≤ s) (hκ : 0 ≤ κ)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ κ / s ^ 2)
    (hfull : ∀ ν, symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν =
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν)
    (a u : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))
    (ha : ∀ l, s * ‖(a l : Matrix n n ℂ)‖ ≤ r)
    (hda : ∀ (l : LatticeLink X ι) (ν : ι), s ^ 2 * ‖unitaryConj (W ⟨l.site, ν⟩)
      (a ⟨l.site + e ν, l.dir⟩) - (a l : Matrix n n ℂ)‖ ≤ r)
    (hu : ∀ l, s * ‖(u l : Matrix n n ℂ)‖ ≤ r')
    (hdu : ∀ (l : LatticeLink X ι) (ν : ι), s ^ 2 * ‖unitaryConj (W ⟨l.site, ν⟩)
      (u ⟨l.site + e ν, l.dir⟩) - (u l : Matrix n n ℂ)‖ ≤ r') :
    ‖((Matrix.reTraceForce (fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι →
        selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
          (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
            (backgroundGenerators e W Z p.site (squareWord p)))) a) u ⟨x, μ⟩ :
              selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤
      4 * ((22 + 32 * κ) * ((Fintype.card ι - 1 : ℕ) : ℝ) / s ^ 3) * r * r' := by
  cases nonempty_fintype X
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  let S := covariantGradScaling (A := Matrix n n ℂ) e W (fun _ ↦ s) (fun _ ↦ hs0)
    (fun _ ↦ s ^ 2) (fun _ ↦ sq_nonneg s)
  have hr : 0 ≤ r := (mul_nonneg hs0.le (norm_nonneg _)).trans (ha ⟨x, μ⟩)
  have hr' : 0 ≤ r' := (mul_nonneg hs0.le (norm_nonneg _)).trans (hu ⟨x, μ⟩)
  have hqa : ‖ScaledSup.ofFun S fun l ↦ (a l : Matrix n n ℂ)‖ ≤ r := by
    rw [ScaledSup.norm_le_iff hr]
    exact ⟨fun l ↦ ha l, fun k ↦ hda k.1 k.2⟩
  have hqu : ‖ScaledSup.ofFun S fun l ↦ (u l : Matrix n n ℂ)‖ ≤ r' := by
    rw [ScaledSup.norm_le_iff hr']
    exact ⟨fun l ↦ hu l, fun k ↦ hdu k.1 k.2⟩
  have hC : 0 ≤ 4 * ((22 + 32 * κ) * ((Fintype.card ι - 1 : ℕ) : ℝ) / s ^ 3) := by positivity
  refine (norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_covariantGradScaling e W P x μ hs
    hκ hδ hfull (fun _ ↦ hs0) (fun _ ↦ sq_nonneg s) (fun _ _ _ _ _ ↦ le_rfl)
    (fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ _ ↦ ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩)
    a u).trans ?_
  gcongr

/-- **The flat-trace cubic Hessian force at a boundary row** (the crude outer-layer estimate of
research note rs103 §5.3, real form at one scale, every stencil read bounded by a value; auxiliary
toward CMP 102b (189), NOT the source statement): on a finite lattice, for a plaquette set `P`
(no full-star hypothesis: a link at the boundary of the source selection `P_in(Ω₀)`) and a link
`b`, if `‖a(l)‖ ≤ A` and `‖u(l)‖ ≤ U` on the links of the plaquettes of `P` through `b`, then
`‖(reTraceForce (D²F(a)) u)(b)‖ ≤ 32 (d - 1) A U`, `F(Y) = ∑_{p ∈ P} re tr ((T₄ - T₃)(z_p(Y)))`:
the marked-word cubic bound `abs_fderiv_fderiv_cubicTerm_mul_le_seminorm` with factors `1`, at
most `2 (d - 1)` plaquettes through `b`, masses `≤ 4 A`, `≤ 4 U`. rs103 §5.3 uses the gradient
bound `16 (d - 1) r²` (`LargeField.norm_le_of_re_trace_mul_eq_deriv_cubicTerm_of_isChartRegular`)
and `384 (d - 1) r = 24 × 16 (d - 1) r` for its complexified derivative. -/
theorem norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_of_forall_norm_le [Finite X]
    [DecidableEq X] [Fintype ι] (P : Finset (LatticePlaquette X ι)) (b : LatticeLink X ι)
    {a u : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)} {A U : ℝ} (hA : 0 ≤ A) (hU : 0 ≤ U)
    (ha : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖(a l : Matrix n n ℂ)‖ ≤ A)
    (hu : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖(u l : Matrix n n ℂ)‖ ≤ U) :
    ‖((Matrix.reTraceForce (fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι →
        selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
          (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
            (backgroundGenerators e W Z p.site (squareWord p)))) a) u b :
              selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤
      32 * ((Fintype.card ι - 1 : ℕ) : ℝ) * A * U := by
  cases nonempty_fintype X
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rcases subsingleton_or_nontrivial (Matrix n n ℂ) with h | h
    · rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]
      exact zero_le_one
    · exact CStarRing.norm_one.le
  refine Matrix.norm_reTraceForce_apply_le (by positivity) fun z ↦ ?_
  have h := abs_fderiv_fderiv_cubicTerm_mul_le_seminorm e W (ν := Matrix.traceNormSeminorm)
    Matrix.traceNorm_mul_le_norm_mul Matrix.traceNorm_mul_le_mul_norm (reTrace n)
    Matrix.abs_re_trace_le_traceNorm P (fun _ ↦ 1) a
    (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) u
  simp only [mul_one] at h
  refine h.trans ?_
  have hp (p : LatticePlaquette X ι) (hpP : p ∈ P) : ‖(1 : Matrix n n ℂ)‖ *
      ((pathLinks e p.site (squareWord p)).map fun l ↦ Matrix.traceNormSeminorm
        ((Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) l :
          Matrix n n ℂ)).sum * pathMass e u p.site (squareWord p) *
        pathMass e a p.site (squareWord p) ≤
      ((pathLinks e p.site (squareWord p)).count b : ℝ) * Matrix.traceNorm (z : Matrix n n ℂ) *
        (16 * A * U) := by
    rw [sum_seminorm_single, Matrix.coe_traceNormSeminorm]
    have hc : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) *
        Matrix.traceNorm (z : Matrix n n ℂ) :=
      mul_nonneg (Nat.cast_nonneg _) (Matrix.traceNorm_nonneg _)
    have hu0 := pathMass_nonneg e u p.site (squareWord p)
    have ha0 := pathMass_nonneg e a p.site (squareWord p)
    by_cases hb : b ∈ pathLinks e p.site (squareWord p)
    · have hu4 := pathMass_squareWord_le_of_forall_mem e p (hu p hpP hb)
      have ha4 := pathMass_squareWord_le_of_forall_mem e p (ha p hpP hb)
      calc _ ≤ 1 * (((pathLinks e p.site (squareWord p)).count b : ℝ) *
            Matrix.traceNorm (z : Matrix n n ℂ)) * (4 * U) * (4 * A) := by
            gcongr
        _ = _ := by ring
    · rw [List.count_eq_zero_of_not_mem hb]
      simp
  refine (Finset.sum_le_sum hp).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hcount : ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).count b : ℝ) ≤
      2 * ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    have h2 := sum_count_pathLinks_squareWord e b
    calc ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).count b : ℝ) ≤
          ∑ p, ((pathLinks e p.site (squareWord p)).count b : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
      _ = 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) := by exact_mod_cast h2
  have hz := Matrix.traceNorm_nonneg (z : Matrix n n ℂ)
  calc _ ≤ 2 * ((Fintype.card ι - 1 : ℕ) : ℝ) * Matrix.traceNorm (z : Matrix n n ℂ) *
        (16 * A * U) := by gcongr
    _ = _ := by ring

/-- **The Hessian at `0` of the flat-trace cubic force is the force Hessian**: on a finite
lattice, the trace-dual force `G_b(Y) = (reTraceGradient (DF(Y)))(b)` of the flat-trace cubic
term `F(Y) = ∑_{p ∈ P} re tr ((T₄ - T₃)(z_p(Y)))` has
`D²G_b(0)[m₀][m₁] = (reTraceForce (D²F(m₀)) m₁)(b)`: `G_b` is a `C²` map homogeneous of degree
two (`reTraceGradient_fderiv_sum_flatCubicTerm_smul`), so
`QuadraticMap.fderiv_apply_eq_fderiv_fderiv_zero_of_homogeneous` applies. Hence the real Hessian
force `(a, u) ↦ (reTraceForce (D²F(a)) u)(b)` is the bilinear map `D²G_b(0)`. -/
theorem iteratedFDeriv_two_reTraceGradient_fderiv_sum_flatCubicTerm_zero_apply [Fintype X]
    [DecidableEq X] [Fintype ι] (P : Finset (LatticePlaquette X ι)) (b : LatticeLink X ι)
    (m : Fin 2 → LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) :
    iteratedFDeriv ℝ 2 (fun Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
        Matrix.reTraceGradient (fderiv ℝ (fun Z : LatticeLink X ι →
            selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
              (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
                (backgroundGenerators e W Z p.site (squareWord p)))) Y) b) 0 m =
      Matrix.reTraceForce (fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι →
        selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
          (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
            (backgroundGenerators e W Z p.site (squareWord p)))) (m 0)) (m 1) b := by
  have hF' := (contDiff_sum_flatCubicTerm (k := 3) e W (reTrace n) P).fderiv_right (m := 2)
    (by norm_num)
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LatticeLink X ι ↦
    selfAdjoint (Matrix n n ℂ)) b).comp (Matrix.reTraceGradient (n := n) (I := LatticeLink X ι))
  have hG2 := L.contDiff.comp hF'
  have key := QuadraticMap.fderiv_apply_eq_fderiv_fderiv_zero_of_homogeneous hG2
    (fun c Y ↦ reTraceGradient_fderiv_sum_flatCubicTerm_smul e W P b c Y) (m 0) (m 1)
  have hD := (L.hasFDerivAt.comp (m 0)
    ((hF'.differentiable (by norm_num)) (m 0)).hasFDerivAt).fderiv
  rw [iteratedFDeriv_two_apply]
  exact key.symm.trans (congrArg (fun T ↦ T (m 1)) hD)

/-- **The complexified Hessian of the flat-trace cubic force extends the real one**: the
`ℂ`-bilinear extension `H^ℂ` (`MultilinearMap.complexify` along the fieldwise real and imaginary
parts) of the real Hessian force `D²G_b(0)` of
`iteratedFDeriv_two_reTraceGradient_fderiv_sum_flatCubicTerm_zero_apply` takes, at Hermitian
fields `a`, `u`, the value `(reTraceForce (D²F(a)) u)(b)`; it is the only `ℂ`-bilinear map doing
so (`MultilinearMap.eq_complexify`, `LinearMap.compLeft_subtype_realPart_add_I_smul`). -/
theorem complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_ofReal [Fintype X]
    [DecidableEq X] [Fintype ι] (P : Finset (LatticePlaquette X ι)) (b : LatticeLink X ι)
    (a u : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) :
    MultilinearMap.complexify (LinearMap.compLeft realPart (LatticeLink X ι))
      (LinearMap.compLeft imaginaryPart (LatticeLink X ι)) LinearMap.compLeft_realPart_I_smul
      LinearMap.compLeft_imaginaryPart_I_smul
      ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.compMultilinearMap
        (iteratedFDeriv ℝ 2 (fun Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
          Matrix.reTraceGradient (fderiv ℝ (fun Z : LatticeLink X ι →
            selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
              (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
                (backgroundGenerators e W Z p.site (squareWord p)))) Y) b) 0).toMultilinearMap)
      ![fun l ↦ (a l : Matrix n n ℂ), fun l ↦ (u l : Matrix n n ℂ)] =
      ((Matrix.reTraceForce (fderiv ℝ (fderiv ℝ fun Z : LatticeLink X ι →
        selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
          (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
            (backgroundGenerators e W Z p.site (squareWord p)))) a) u b :
              selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) := by
  have hv : (![fun l ↦ (a l : Matrix n n ℂ), fun l ↦ (u l : Matrix n n ℂ)] :
      Fin 2 → LatticeLink X ι → Matrix n n ℂ) = fun j ↦ LinearMap.compLeft
        (selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype (LatticeLink X ι) (![a, u] j) := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  exact (MultilinearMap.complexify_ofReal _ _ LinearMap.compLeft_realPart_compLeft_subtype
    LinearMap.compLeft_imaginaryPart_compLeft_subtype _ ![a, u]).trans (congrArg Subtype.val
      (iteratedFDeriv_two_reTraceGradient_fderiv_sum_flatCubicTerm_zero_apply e W P b ![a, u]))

/-- **The complexified flat-trace cubic Hessian in the complex covariant jet norm** (research note
rs103 (5.5), (5.6) at one scale in lattice units; auxiliary toward CMP 102b (189), NOT the source
statement): on a finite lattice, at `b = (x, μ)` on a full star of `P` with `‖W_p - 1‖ ≤ κ/s²` on
the plaquettes of `P` through `b` and `1 ≤ s`, the `ℂ`-bilinear extension `H^ℂ` of the real
Hessian force (`complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_ofReal`) obeys
`‖H^ℂ(z, w)‖ ≤ 16 (22 + 32 κ)(d - 1) s⁻³ ‖z‖ ‖w‖` for complex fields `z`, `w`, in the covariant
jet norm `max (sup w ‖z‖, sup w' ‖∇_W z‖)` (`covariantGradScaling`) with weights dominating
`s`, `s²` on the stencil reads (as in
`norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_covariantGradScaling`): the real bound
`4 (22 + 32 κ)(d - 1) s⁻³` of
`norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_covariantGradScaling` times the four terms
of `MultilinearMap.norm_complexify_apply_le`, whose real and imaginary parts have jet norm at
most `‖z‖` (`norm_ofFun_realPart_le_covariantGradScaling`). This is sharper than rs103's
`24 (22 + 32 κ)(d - 1) s⁻³`, which re-polarizes the complexified quadratic force. -/
theorem norm_complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_le [Fintype X]
    [DecidableEq X] [Fintype ι]
    (P : Finset (LatticePlaquette X ι)) (x : X) (μ : ι) {s κ : ℝ} (hs : 1 ≤ s) (hκ : 0 ≤ κ)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ κ / s ^ 2)
    (hfull : ∀ ν, symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν =
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν)
    {v : LatticeLink X ι → ℝ} (hv : ∀ l, 0 < v l) {w' : LatticeLink X ι × ι → ℝ}
    (hw' : ∀ k, 0 ≤ w' k)
    (hwl : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), s ≤ v l)
    (hwg : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      s ^ 2 ≤ w' (⟨p.site, p.dir2⟩, p.dir1) ∧ s ^ 2 ≤ w' (⟨p.site, p.dir1⟩, p.dir2))
    (hwp : ∀ ν, 0 < min (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν)
        (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν) →
      s ≤ v ⟨x, μ⟩ ∧ s ≤ v ⟨x, ν⟩ ∧ s ≤ v ⟨x - e ν, μ⟩ ∧ s ≤ v ⟨x - e ν, ν⟩ ∧
      s ^ 2 ≤ w' (⟨x, ν⟩, μ) ∧ s ^ 2 ≤ w' (⟨x, μ⟩, ν) ∧ s ^ 2 ≤ w' (⟨x - e ν, ν⟩, μ) ∧
      s ^ 2 ≤ w' (⟨x - e ν, μ⟩, ν) ∧ s ^ 2 ≤ w' (⟨x - e ν, ν⟩, ν))
    (z w : LatticeLink X ι → Matrix n n ℂ) :
    ‖MultilinearMap.complexify (LinearMap.compLeft realPart (LatticeLink X ι))
      (LinearMap.compLeft imaginaryPart (LatticeLink X ι)) LinearMap.compLeft_realPart_I_smul
      LinearMap.compLeft_imaginaryPart_I_smul
      ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.compMultilinearMap
        (iteratedFDeriv ℝ 2 (fun Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
          Matrix.reTraceGradient (fderiv ℝ (fun Z : LatticeLink X ι →
            selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
              (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
                (backgroundGenerators e W Z p.site (squareWord p)))) Y) ⟨x, μ⟩) 0).toMultilinearMap)
      ![z, w]‖ ≤
      16 * ((22 + 32 * κ) * ((Fintype.card ι - 1 : ℕ) : ℝ) / s ^ 3) *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) e W v hv w' hw') z‖ *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) e W v hv w' hw') w‖ := by
  have hK : 0 ≤ 4 * ((22 + 32 * κ) * ((Fintype.card ι - 1 : ℕ) : ℝ) / s ^ 3) := by
    have : (0 : ℝ) < s := zero_lt_one.trans_le hs
    positivity
  let S := covariantGradScaling (A := Matrix n n ℂ) e W v hv w' hw'
  have hq : ∀ z : LatticeLink X ι → Matrix n n ℂ,
      ‖ScaledSup.ofFun S fun l ↦ ((LinearMap.compLeft realPart (LatticeLink X ι) z l :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ ‖ScaledSup.ofFun S z‖ ∧
      ‖ScaledSup.ofFun S fun l ↦ ((LinearMap.compLeft imaginaryPart (LatticeLink X ι) z l :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ ‖ScaledSup.ofFun S z‖ := fun z ↦
    ⟨norm_ofFun_realPart_le_covariantGradScaling e W _ _ z,
      norm_ofFun_imaginaryPart_le_covariantGradScaling e W _ _ z⟩
  refine (MultilinearMap.norm_complexify_apply_le LinearMap.compLeft_realPart_I_smul
    LinearMap.compLeft_imaginaryPart_I_smul _
    (p := fun Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
      ‖ScaledSup.ofFun S fun l ↦ (Y l : Matrix n n ℂ)‖)
    (q := fun z ↦ ‖ScaledSup.ofFun S z‖) hK (fun _ ↦ norm_nonneg _)
    (fun m ↦ ?_) hq ![z, w]).trans_eq ?_
  · rw [Fin.prod_univ_two, ← mul_assoc]
    have h1 :=
      iteratedFDeriv_two_reTraceGradient_fderiv_sum_flatCubicTerm_zero_apply e W P ⟨x, μ⟩ m
    have h2 := norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_covariantGradScaling e W P x μ
      hs hκ hδ hfull hv hw' hwl hwg hwp (m 0) (m 1)
    exact (congrArg norm (congrArg Subtype.val h1)).trans_le h2
  · rw [Fintype.card_fin, Fin.prod_univ_two]
    change 2 ^ 2 * _ * (‖ScaledSup.ofFun S z‖ * ‖ScaledSup.ofFun S w‖) = _
    ring

/-- **The complexified flat-trace cubic Hessian at one scale** (research note rs103 (5.5), (5.6)
at one scale in lattice units; auxiliary toward CMP 102b (189), NOT the source statement): in the
setting of `norm_complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_le`, complex
fields with `s ‖z(l)‖ ≤ r`, `s² ‖(∇_ν z)(l)‖ ≤ r`, `s ‖w(l)‖ ≤ r'`, `s² ‖(∇_ν w)(l)‖ ≤ r'` on
every link have `‖H^ℂ(z, w)‖ ≤ 16 (22 + 32 κ)(d - 1) s⁻³ r r'`. The multiscale (layer-dependent)
instance: `TruncatedResponseTower.srcScale_pow_three_mul_norm_complexify_iteratedFDeriv_
flatCubicTerm_le`. -/
theorem norm_complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_le_of_scale
    [Fintype X] [DecidableEq X] [Fintype ι]
    (P : Finset (LatticePlaquette X ι)) (x : X) (μ : ι) {s κ : ℝ} (hs : 1 ≤ s) (hκ : 0 ≤ κ)
    (hδ : ∀ p ∈ P, (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) →
      ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ κ / s ^ 2)
    (hfull : ∀ ν, symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν =
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν)
    (z w : LatticeLink X ι → Matrix n n ℂ) {r r' : ℝ} (hz : ∀ l, s * ‖z l‖ ≤ r)
    (hdz : ∀ (l : LatticeLink X ι) (ν : ι),
      s ^ 2 * ‖unitaryConj (W ⟨l.site, ν⟩) (z ⟨l.site + e ν, l.dir⟩) - z l‖ ≤ r)
    (hw : ∀ l, s * ‖w l‖ ≤ r')
    (hdw : ∀ (l : LatticeLink X ι) (ν : ι),
      s ^ 2 * ‖unitaryConj (W ⟨l.site, ν⟩) (w ⟨l.site + e ν, l.dir⟩) - w l‖ ≤ r') :
    ‖MultilinearMap.complexify (LinearMap.compLeft realPart (LatticeLink X ι))
      (LinearMap.compLeft imaginaryPart (LatticeLink X ι)) LinearMap.compLeft_realPart_I_smul
      LinearMap.compLeft_imaginaryPart_I_smul
      ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.compMultilinearMap
        (iteratedFDeriv ℝ 2 (fun Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
          Matrix.reTraceGradient (fderiv ℝ (fun Z : LatticeLink X ι →
            selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
              (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
                (backgroundGenerators e W Z p.site (squareWord p)))) Y) ⟨x, μ⟩) 0).toMultilinearMap)
      ![z, w]‖ ≤
      16 * ((22 + 32 * κ) * ((Fintype.card ι - 1 : ℕ) : ℝ) / s ^ 3) * r * r' := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  let S := covariantGradScaling (A := Matrix n n ℂ) e W (fun _ ↦ s) (fun _ ↦ hs0)
    (fun _ ↦ s ^ 2) (fun _ ↦ sq_nonneg s)
  have hr : 0 ≤ r := (mul_nonneg hs0.le (norm_nonneg _)).trans (hz ⟨x, μ⟩)
  have hr' : 0 ≤ r' := (mul_nonneg hs0.le (norm_nonneg _)).trans (hw ⟨x, μ⟩)
  have hqz : ‖ScaledSup.ofFun S z‖ ≤ r := by
    rw [ScaledSup.norm_le_iff hr]
    exact ⟨fun l ↦ hz l, fun k ↦ hdz k.1 k.2⟩
  have hqw : ‖ScaledSup.ofFun S w‖ ≤ r' := by
    rw [ScaledSup.norm_le_iff hr']
    exact ⟨fun l ↦ hw l, fun k ↦ hdw k.1 k.2⟩
  have hC : 0 ≤ 16 * ((22 + 32 * κ) * ((Fintype.card ι - 1 : ℕ) : ℝ) / s ^ 3) := by positivity
  refine (norm_complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_le e W P x μ hs
    hκ hδ hfull (fun _ ↦ hs0) (fun _ ↦ sq_nonneg s) (fun _ _ _ _ _ ↦ le_rfl)
    (fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩)
    (fun _ _ ↦ ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩)
    z w).trans ?_
  gcongr

/-- **The complexified flat-trace cubic Hessian at a boundary row** (the crude outer-layer estimate
of research note rs103 §5.3, complexified; auxiliary toward CMP 102b (189), NOT the source
statement): on a finite lattice, for a plaquette set `P` (no full-star hypothesis) and a link `b`,
in the covariant jet norm with weights `v ≥ 1` on the links of the plaquettes of `P` through `b`,
the `ℂ`-bilinear extension `H^ℂ` of the real Hessian force at `b` obeys
`‖H^ℂ(z, w)‖ ≤ 128 (d - 1) ‖z‖ ‖w‖`: the real bound `32 (d - 1)` of
`norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_of_forall_norm_le` (identified with `D²G_b(0)`
by `iteratedFDeriv_two_reTraceGradient_fderiv_sum_flatCubicTerm_zero_apply`) times the four terms of
`MultilinearMap.norm_complexify_apply_le`. rs103 §5.3 has `384 (d - 1)`. -/
theorem norm_complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_le_of_one_le
    [Fintype X] [DecidableEq X] [Fintype ι] (P : Finset (LatticePlaquette X ι))
    (b : LatticeLink X ι) {v : LatticeLink X ι → ℝ} (hv : ∀ l, 0 < v l)
    {w' : LatticeLink X ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k)
    (hv1 : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), 1 ≤ v l)
    (z w : LatticeLink X ι → Matrix n n ℂ) :
    ‖MultilinearMap.complexify (LinearMap.compLeft realPart (LatticeLink X ι))
      (LinearMap.compLeft imaginaryPart (LatticeLink X ι)) LinearMap.compLeft_realPart_I_smul
      LinearMap.compLeft_imaginaryPart_I_smul
      ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.compMultilinearMap
        (iteratedFDeriv ℝ 2 (fun Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
          Matrix.reTraceGradient (fderiv ℝ (fun Z : LatticeLink X ι →
            selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
              (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
                (backgroundGenerators e W Z p.site (squareWord p)))) Y) b) 0).toMultilinearMap)
      ![z, w]‖ ≤
      128 * ((Fintype.card ι - 1 : ℕ) : ℝ) *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) e W v hv w' hw') z‖ *
        ‖ScaledSup.ofFun (covariantGradScaling (A := Matrix n n ℂ) e W v hv w' hw') w‖ := by
  have hK : 0 ≤ 32 * ((Fintype.card ι - 1 : ℕ) : ℝ) := by positivity
  let S := covariantGradScaling (A := Matrix n n ℂ) e W v hv w' hw'
  have hq : ∀ z : LatticeLink X ι → Matrix n n ℂ,
      ‖ScaledSup.ofFun S fun l ↦ ((LinearMap.compLeft realPart (LatticeLink X ι) z l :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ ‖ScaledSup.ofFun S z‖ ∧
      ‖ScaledSup.ofFun S fun l ↦ ((LinearMap.compLeft imaginaryPart (LatticeLink X ι) z l :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤ ‖ScaledSup.ofFun S z‖ := fun z ↦
    ⟨norm_ofFun_realPart_le_covariantGradScaling e W _ _ z,
      norm_ofFun_imaginaryPart_le_covariantGradScaling e W _ _ z⟩
  have hval : ∀ (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)), ∀ p ∈ P,
      b ∈ pathLinks e p.site (squareWord p) → ∀ l ∈ pathLinks e p.site (squareWord p),
        ‖(Y l : Matrix n n ℂ)‖ ≤ ‖ScaledSup.ofFun S fun l ↦ (Y l : Matrix n n ℂ)‖ :=
    fun Y p hp hb l hl ↦ (le_mul_of_one_le_left (norm_nonneg _) (hv1 p hp hb l hl)).trans
      (weight_mul_norm_le_covariantGradScaling e W hv hw' (fun l ↦ (Y l : Matrix n n ℂ)) l)
  refine (MultilinearMap.norm_complexify_apply_le LinearMap.compLeft_realPart_I_smul
    LinearMap.compLeft_imaginaryPart_I_smul _
    (p := fun Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
      ‖ScaledSup.ofFun S fun l ↦ (Y l : Matrix n n ℂ)‖)
    (q := fun z ↦ ‖ScaledSup.ofFun S z‖) hK (fun _ ↦ norm_nonneg _)
    (fun m ↦ ?_) hq ![z, w]).trans_eq ?_
  · rw [Fin.prod_univ_two, ← mul_assoc]
    have h1 :=
      iteratedFDeriv_two_reTraceGradient_fderiv_sum_flatCubicTerm_zero_apply e W P b m
    have h2 := norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_of_forall_norm_le e W P b
      (norm_nonneg _) (norm_nonneg _) (hval (m 0)) (hval (m 1))
    exact (congrArg norm (congrArg Subtype.val h1)).trans_le h2
  · rw [Fintype.card_fin, Fin.prod_univ_two]
    change 2 ^ 2 * _ * (‖ScaledSup.ofFun S z‖ * ‖ScaledSup.ofFun S w‖) = _
    ring

/-- **The flat-trace cubic force at mesh `η`** (the scaling step of research note rs103 (5.6) in
physical units; auxiliary toward CMP 102b (189), NOT the source statement): on a finite lattice,
for the flat-trace cubic term at mesh `η > 0`, `S(Z) = η^{d-4} F(η Z)`,
`F(Y) = ∑_{p ∈ P} re tr ((T₄ - T₃)(z_p(Y)))`, the physical force
`G_η(Y) = (η^{-d} reTraceGradient (DS(Y)))(b)` (density pairing `η^d`) is `η⁻¹ G` for the lattice
force `G(Y) = (reTraceGradient (DF(Y)))(b)` (`S = η^{d-1} F`, `sum_flatCubicTerm_smul`), so its
Hessian at `0` is `D²G_η(0) = η⁻¹ D²G(0)`. -/
theorem iteratedFDeriv_two_reTraceGradient_fderiv_scaled_sum_flatCubicTerm_zero [Fintype X]
    [DecidableEq X] [Fintype ι] (P : Finset (LatticePlaquette X ι)) (b : LatticeLink X ι)
    {η : ℝ} (hη : 0 < η) :
    iteratedFDeriv ℝ 2 (fun Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
        Matrix.reTraceGradient ((η ^ Fintype.card ι)⁻¹ • fderiv ℝ (fun Z : LatticeLink X ι →
            selfAdjoint (Matrix n n ℂ) ↦ η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n
              (List.expProdTaylor 4 (backgroundGenerators e W (η • Z) p.site (squareWord p)) -
                List.expProdTaylor 3 (backgroundGenerators e W (η • Z) p.site
                  (squareWord p)))) Y) b) 0 =
      η⁻¹ • iteratedFDeriv ℝ 2 (fun Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
        Matrix.reTraceGradient (fderiv ℝ (fun Z : LatticeLink X ι →
            selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
              (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
                (backgroundGenerators e W Z p.site (squareWord p)))) Y) b) 0 := by
  have hF := contDiff_sum_flatCubicTerm (k := 3) e W (reTrace n) P
  have hfun : (fun Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
      Matrix.reTraceGradient ((η ^ Fintype.card ι)⁻¹ • fderiv ℝ (fun Z : LatticeLink X ι →
          selfAdjoint (Matrix n n ℂ) ↦ η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n
            (List.expProdTaylor 4 (backgroundGenerators e W (η • Z) p.site (squareWord p)) -
              List.expProdTaylor 3 (backgroundGenerators e W (η • Z) p.site
                (squareWord p)))) Y) b) = fun Y ↦ η⁻¹ • Matrix.reTraceGradient (fderiv ℝ
        (fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n
          (List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p)) -
            List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p)))) Y) b := by
    funext Y
    have hS : (fun Z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
        η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n
          (List.expProdTaylor 4 (backgroundGenerators e W (η • Z) p.site (squareWord p)) -
            List.expProdTaylor 3 (backgroundGenerators e W (η • Z) p.site (squareWord p)))) =
        fun Z ↦ (η ^ ((Fintype.card ι : ℤ) - 4) * η ^ 3) • ∑ p ∈ P, reTrace n
          (List.expProdTaylor 4 (backgroundGenerators e W Z p.site (squareWord p)) -
            List.expProdTaylor 3 (backgroundGenerators e W Z p.site (squareWord p))) := by
      funext Z
      rw [sum_flatCubicTerm_smul, smul_smul]
    rw [hS, fderiv_fun_const_smul ((hF.differentiable (by norm_num)) Y), smul_smul, map_smul,
      Pi.smul_apply]
    congr 1
    rw [zpow_sub₀ hη.ne', zpow_natCast]
    field_simp
  rw [hfun]
  let L := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : LatticeLink X ι ↦
    selfAdjoint (Matrix n n ℂ)) b).comp (Matrix.reTraceGradient (n := n) (I := LatticeLink X ι))
  have hG2 := L.contDiff.comp (hF.fderiv_right (m := 2) (by norm_num))
  exact iteratedFDeriv_const_smul_apply' hG2.contDiffAt

/-- **The complexified flat-trace cubic Hessian at mesh `η`** (rs103 (5.5), (5.6) in physical
units; auxiliary toward CMP 102b (189), NOT the source statement): the `ℂ`-bilinear extension
`H^ℂ_η` (`MultilinearMap.complexify` along the fieldwise real and imaginary parts) of the Hessian
at `0` of the physical force `G_η` of
`iteratedFDeriv_two_reTraceGradient_fderiv_scaled_sum_flatCubicTerm_zero` is `η⁻¹ H^ℂ`, `H^ℂ` that
of the lattice force (`complexify_iteratedFDeriv_reTraceGradient_fderiv_sum_flatCubicTerm_ofReal`,
`MultilinearMap.complexify_smul`), at all complex fields. -/
theorem complexify_iteratedFDeriv_reTraceGradient_fderiv_scaled_sum_flatCubicTerm [Fintype X]
    [DecidableEq X] [Fintype ι] (P : Finset (LatticePlaquette X ι)) (b : LatticeLink X ι)
    {η : ℝ} (hη : 0 < η) (v : Fin 2 → LatticeLink X ι → Matrix n n ℂ) :
    MultilinearMap.complexify (LinearMap.compLeft realPart (LatticeLink X ι))
      (LinearMap.compLeft imaginaryPart (LatticeLink X ι)) LinearMap.compLeft_realPart_I_smul
      LinearMap.compLeft_imaginaryPart_I_smul
      ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.compMultilinearMap
        (iteratedFDeriv ℝ 2 (fun Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
          Matrix.reTraceGradient ((η ^ Fintype.card ι)⁻¹ • fderiv ℝ (fun Z : LatticeLink X ι →
            selfAdjoint (Matrix n n ℂ) ↦ η ^ ((Fintype.card ι : ℤ) - 4) • ∑ p ∈ P, reTrace n
              (List.expProdTaylor 4 (backgroundGenerators e W (η • Z) p.site (squareWord p)) -
                List.expProdTaylor 3 (backgroundGenerators e W (η • Z) p.site
                  (squareWord p)))) Y) b) 0).toMultilinearMap) v =
      ((η⁻¹ : ℝ) : ℂ) • MultilinearMap.complexify (LinearMap.compLeft realPart (LatticeLink X ι))
        (LinearMap.compLeft imaginaryPart (LatticeLink X ι)) LinearMap.compLeft_realPart_I_smul
        LinearMap.compLeft_imaginaryPart_I_smul
        ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.compMultilinearMap
          (iteratedFDeriv ℝ 2 (fun Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ) ↦
            Matrix.reTraceGradient (fderiv ℝ (fun Z : LatticeLink X ι →
              selfAdjoint (Matrix n n ℂ) ↦ ∑ p ∈ P, reTrace n (List.expProdTaylor 4
                (backgroundGenerators e W Z p.site (squareWord p)) - List.expProdTaylor 3
                  (backgroundGenerators e W Z p.site (squareWord p)))) Y) b) 0).toMultilinearMap)
        v := by
  rw [iteratedFDeriv_two_reTraceGradient_fderiv_scaled_sum_flatCubicTerm_zero e W P b hη,
    ContinuousMultilinearMap.toMultilinearMap_smul]
  have h : ∀ M : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ LatticeLink X ι → selfAdjoint (Matrix n n ℂ))
      (selfAdjoint (Matrix n n ℂ)), MultilinearMap.complexify
        (LinearMap.compLeft realPart (LatticeLink X ι))
        (LinearMap.compLeft imaginaryPart (LatticeLink X ι)) LinearMap.compLeft_realPart_I_smul
        LinearMap.compLeft_imaginaryPart_I_smul
        ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.compMultilinearMap (η⁻¹ • M)) v =
      ((η⁻¹ : ℝ) : ℂ) • MultilinearMap.complexify (LinearMap.compLeft realPart (LatticeLink X ι))
        (LinearMap.compLeft imaginaryPart (LatticeLink X ι)) LinearMap.compLeft_realPart_I_smul
        LinearMap.compLeft_imaginaryPart_I_smul
        ((selfAdjoint.submodule ℝ (Matrix n n ℂ)).subtype.compMultilinearMap M) v := fun M ↦ by
    rw [← smul_apply, ← MultilinearMap.complexify_smul]
    rfl
  exact h _

end Matrix

section Witness

variable [LinearOrder ι]

/-- **A link all of whose plaquettes are selected lies on a full star**: if every plaquette
whose boundary contains `(x, μ)` lies in `P`, the two plaquettes through `(x, μ)` in each plane
`(μ, ν)` are both selected, so the indicator of `P` is symmetric across the link (the full-star
hypothesis `hfull` of `norm_reTraceForce_fderiv_fderiv_sum_flatCubicTerm_le_covariantGradScaling`;
research note rs103 §5.4: "all plaquettes through `b` are contained in `Ω₀`"). -/
theorem symmPlaquette_indicator_eq_of_forall_mem [AddCommGroup X] [DecidableEq X] (e : ι → X)
    {P : Finset (LatticePlaquette X ι)} {x : X} {μ : ι}
    (h : ∀ p : LatticePlaquette X ι,
      (⟨x, μ⟩ : LatticeLink X ι) ∈ pathLinks e p.site (squareWord p) → p ∈ P) (ν : ι) :
    symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν =
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) (x - e ν) μ ν := by
  rcases lt_trichotomy μ ν with hμν | rfl | hνμ
  · have h₁ := h ⟨x, μ, ν, hμν⟩ (by rw [pathLinks_squareWord]; simp)
    have h₂ := h ⟨x - e ν, μ, ν, hμν⟩ (by rw [pathLinks_squareWord]; simp)
    simp only [symmPlaquette, hμν, ↓reduceDIte, h₁, h₂, ↓reduceIte]
  · simp [symmPlaquette]
  · have h₁ := h ⟨x, ν, μ, hνμ⟩ (by rw [pathLinks_squareWord]; simp)
    have h₂ := h ⟨x - e ν, ν, μ, hνμ⟩ (by rw [pathLinks_squareWord]; simp)
    simp only [symmPlaquette, not_lt.2 hνμ.le, hνμ, ↓reduceDIte, h₁, h₂, ↓reduceIte]

/-- **The base sites of the boundary links of a plaquette** `(x; μ, ν)` are `x`, `x + e μ` and
`x + e ν` (the links `(x, μ)`, `(x + e μ, ν)`, `(x + e ν, μ)`, `(x, ν)`). -/
theorem site_eq_or_of_mem_pathLinks_squareWord [AddCommGroup X] (e : ι → X)
    (p : LatticePlaquette X ι) {b : LatticeLink X ι}
    (hb : b ∈ pathLinks e p.site (squareWord p)) :
    b.site = p.site ∨ b.site = p.site + e p.dir1 ∨ b.site = p.site + e p.dir2 := by
  obtain ⟨x, μ, ν, h⟩ := p
  simp only [squareWord, pathLinks, stepLink, stepTarget, ↓reduceIte, Bool.false_eq_true,
    List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (by abel_nf))
  · exact Or.inl (by abel_nf)

/-- **The links of a plaquette of `ℤ^d` have base sites in the unit cube above its corner**:
`x ≤ site b ≤ x + 1` coordinatewise. -/
theorem le_site_and_site_le_of_mem_pathLinks_squareWord (p : LatticePlaquette (ι → ℤ) ι)
    {b : LatticeLink (ι → ℤ) ι}
    (hb : b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p)) (i : ι) :
    p.site i ≤ b.site i ∧ b.site i ≤ p.site i + 1 := by
  obtain ⟨x, μ, ν, h⟩ := p
  simp only [squareWord, pathLinks, stepLink, stepTarget, ↓reduceIte, Bool.false_eq_true,
    List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] <;> (try split_ifs) <;> omega

/-- **Links on a common plaquette of `ℤ^d` have base sites at sup distance at most one**: the
position hypothesis of `isKernelBounded_measuredKernelOfCLM_reTraceForce_of_abs_le` on `ℤ^d` at
`a₀ = 1`, the positions being the base sites in `ι → ℝ`. -/
theorem dist_le_one_of_mem_pathLinks_squareWord [Fintype ι] (p : LatticePlaquette (ι → ℤ) ι)
    (b b' : LatticeLink (ι → ℤ) ι)
    (hb : b ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p))
    (hb' : b' ∈ pathLinks (fun μ ↦ Pi.single μ 1) p.site (squareWord p)) :
    dist (fun i ↦ (b.site i : ℝ)) (fun i ↦ (b'.site i : ℝ)) ≤ 1 := by
  refine (dist_pi_le_iff zero_le_one).2 fun i ↦ ?_
  have h := le_site_and_site_le_of_mem_pathLinks_squareWord p hb i
  have h' := le_site_and_site_le_of_mem_pathLinks_squareWord p hb' i
  rw [Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs]
  exact_mod_cast abs_le.2 ⟨by omega, by omega⟩

end Witness

end LatticeGauge
