/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianClose
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProdTaylor
public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceNormSeminorm
public import GibbsMeasure.Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# The cubic term and the quartic remainder of the Wilson action at a background

At a unitary background `W`, the plaquette holonomy of the chart `exp (i Y) W` is
`exp z₁ ⋯ exp z₄ · W(∂p)` for the background generators `zₐ` of `Y` on the boundary of `p`
(`coe_plaquetteHolonomy_twistField`). The part of total degree `≥ 4` in `Y` of the plaquette term
`-τ (∏ exp zₐ · W(∂p))` is `-τ (R₄(z) W(∂p))`, `R₄ = ∏ exp - T₄` (`List.expProdTaylor`).

## Main statements

* `LatticeGauge.backgroundGenerators_add_smul`: the background generators of `Y + t h` are those of
  `Y` plus `t` times those of `h`.
* `LatticeGauge.abs_deriv_quarticRemainder_le`: **the gradient bound of the quartic remainder**,
  `|d/dt ∑_p τ (R₄(z_p(Y + t h)) W_p)|₀| ≤ ‖τ‖ ∑_p m_p(h) m_p(Y)³ e^{m_p(Y)} / 6`, `m_p` the mass
  of a field on the boundary of `p` (`pathMass`), at backgrounds of any flux.
* `LatticeGauge.abs_deriv_quarticRemainder_single_le`: at one link, for `‖Y(l)‖ ≤ u` on every
  link and a finite lattice, `≤ ‖τ‖ (64/3) (d - 1) u³ e^{4u} ‖z‖` (the incidence `2 (d - 1)`).
* `LatticeGauge.abs_deriv_quarticRemainder_le_seminorm`,
  `LatticeGauge.abs_deriv_quarticRemainder_single_le_seminorm`: the same with a continuous seminorm
  `ν` on the direction, `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖`, `|τ a| ≤ ν a`, and no `‖τ‖`.
* `LatticeGauge.abs_deriv_reTrace_quarticRemainder_le`,
  `LatticeGauge.abs_deriv_reTrace_quarticRemainder_single_le`: for `U(n)`, `τ = re tr`, `ν` the
  trace norm: `≤ (64/3) (d - 1) u³ e^{4u} ‖z‖₁` with `‖Y(l)‖ ≤ u` in operator norm, independently
  of `n` (research note rs33 §10 (N2)–(N4) before the traceless projection, trace
  normalization).
* `LatticeGauge.neg_trace_expProdTaylor_four_sub_three_map_I_smul`: **the cubic cancellation at
  trivial holonomy** (rs33 (3.11)): for self-adjoint `Xₐ`, the cubic part of
  `-τ (∏ exp (i Xₐ))` is `τ (S · i C)/2`, `S = ∑ Xₐ`, `C = ∑_{a<b} [Xₐ, X_b]`;
  `LatticeGauge.trace_expProdTaylor_four_sub_three_backgroundGenerators`: the same for the
  (skew-adjoint, `star_of_mem_backgroundGenerators`) background generators of any path at a
  background of any flux, `τ ((T₄ - T₃) z) = τ (S C)/2`.
* `LatticeGauge.abs_deriv_cubicTerm_mul_le_seminorm`: the cubic term times any plaquette factor
  `B_p`, `≤ ∑_p ‖B_p‖ (∑_{l ∈ ∂p} ν (h l)) m_p(Y)²/2`; at one link on a local stencil (`‖Y‖ ≤ a`
  and `‖B_p‖ ≤ δ` on the plaquettes of `P` through `b`) `≤ 16 (d - 1) δ a² ν z`
  (`LatticeGauge.abs_deriv_cubicTerm_mul_single_le_of_stencil`, research note rs75 (5.1)).
* `LatticeGauge.abs_deriv_cubicTerm_mul_sub_one_le_seminorm`,
  `LatticeGauge.abs_deriv_cubicTerm_mul_sub_one_single_le_seminorm`: the cubic term times the
  background defect `W_p - 1`, `≤ ∑_p ‖W_p - 1‖ (∑_{l ∈ ∂p} ν (h l)) m_p(Y)²/2`, at one link
  `≤ 16 (d - 1) δ u² ν z` for `‖W_p - 1‖ ≤ δ`; for `U(n)` with the trace norm
  `LatticeGauge.abs_deriv_reTrace_cubicTerm_mul_sub_one_le`, `_single_le` (rs33 §10).
* `LatticeGauge.exists_linearMap_deriv_sum_backgroundGenerators`: the derivative of a plaquette
  sum along a line is linear in the direction (`lineDeriv`; the generators of a differentiable
  family of fields are a differentiable family, `exists_differentiable_backgroundGenerators`).
* **The gradient at one link** (rs33 §10 (N4)–(N5)): a unique Hermitian `G` with
  `re tr (G z)` the derivative in the direction `z` at `b`
  (`LatticeGauge.existsUnique_re_trace_mul_eq_deriv_quarticRemainder`, `_cubicTerm_mul_sub_one`);
  `‖G‖ ≤ (64/3) (d - 1) u³ e^{4u}` and the traceless part `≤ (128/3) (d - 1) u³ e^{4u}`
  (`LatticeGauge.norm_le_of_re_trace_mul_eq_deriv_quarticRemainder`), `‖G‖ ≤ 16 (d - 1) δ u²`
  and `≤ 32 (d - 1) δ u²` traceless
  (`LatticeGauge.norm_le_of_re_trace_mul_eq_deriv_cubicTerm_mul_sub_one`), independently of `n`.

This is the quartic part and the background-defect cubic part of the remainder estimate in the
proof of T. Bałaban, CMP 102 (1985), 277, Proposition 4 (research note rs33 (3.9)–(3.11), §10
(N1)–(N4)); the cubic part of the plaquette term at `W` splits as
`-τ ((T₄ - T₃) z W_p) = -τ ((T₄ - T₃) z) - τ ((T₄ - T₃) z (W_p - 1))`. The covariant discrete
integration by parts of the cubic term on any plaquette set with its boundary terms (rs70 (6.1),
holonomy kept) is `abs_deriv_cubicTerm_single_le_of_stencil` (`BackgroundCubicCurl.lean`). Not
proved here (Divergences row CMP102b-P4-C4): its source-chart instance, the constraint chart, and
Proposition 4 itself.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

open Complex in
/-- **The cubic part of the Wilson plaquette term at trivial holonomy** (research note rs33
(3.11), the cubic cancellation in the proof of T. Bałaban, CMP 102 (1985), 277, Proposition 4):
for self-adjoint `X₁, …, X_m` and `τ` with `τ (a b) = τ (b a)`, `τ (a⋆) = τ a`, the cubic part of
`-τ (exp (i X₁) ⋯ exp (i X_m))` is `τ (S · i C)/2`, `S = ∑ Xₐ`,
`C = f″(0) - S² = ∑_{a<b} [Xₐ, X_b]`. -/
theorem neg_trace_expProdTaylor_four_sub_three_map_I_smul (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτs : ∀ a, τ (star a) = τ a) {H : List A}
    (hH : ∀ a ∈ H, IsSelfAdjoint a) :
    -τ (List.expProdTaylor 4 (H.map (I • ·)) - List.expProdTaylor 3 (H.map (I • ·))) =
      τ (H.sum * (I • (List.expProdDeriv₂ H - H.sum * H.sum))) / 2 := by
  have hZ : ∀ z ∈ H.map (I • ·), star z = -z := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
    rw [star_smul, (hH a ha).star_eq, Complex.star_def, Complex.conj_I, neg_smul]
  have h := List.trace_expProdTaylor_four_sub_three_of_star_eq_neg (τ : A →ₗ[ℝ] ℝ) hτ hτs hZ
  have hs : (H.map (I • ·)).sum = I • H.sum := (List.smul_sum ..).symm
  have e : (I • H.sum) * (-List.expProdDeriv₂ H - (I • H.sum) * (I • H.sum)) =
      -(H.sum * (I • (List.expProdDeriv₂ H - H.sum * H.sum))) := by
    rw [smul_mul_smul_comm, I_mul_I]
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, mul_neg, neg_one_smul, smul_sub]
    abel
  rw [hs, expProdDeriv₂_map_I_smul, e, map_neg] at h
  simp only [ContinuousLinearMap.coe_coe] at h
  rw [h]
  ring

section Generators

variable [AddGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)

theorem stepTransportDeriv_add_smul (Y h : LatticeLink X ι → selfAdjoint A) (t : ℝ) (x : X)
    (s : ι × Bool) :
    stepTransportDeriv W e (Y + t • h) x s =
      stepTransportDeriv W e Y x s + t • stepTransportDeriv W e h x s := by
  obtain ⟨μ, _ | _⟩ := s
  · simp [stepTransportDeriv, map_add, map_smul, smul_neg]
    abel
  · simp [stepTransportDeriv]

/-- The background generators of `Y + t h` are those of `Y` plus `t` times those of `h`. -/
theorem backgroundGenerators_add_smul (Y h : LatticeLink X ι → selfAdjoint A) (t : ℝ) (x : X)
    (w : List (ι × Bool)) :
    backgroundGenerators e W (Y + t • h) x w =
      ((backgroundGenerators e W Y x w).zip (backgroundGenerators e W h x w)).map
        fun p ↦ p.1 + t • p.2 := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    simp only [backgroundGenerators, ih, List.zip_cons_cons, List.map_cons, List.zip_map,
      List.map_map, stepTransportDeriv_add_smul, smul_add]
    congr 1
    · rw [smul_comm]
    · refine List.map_congr_left fun p _ ↦ ?_
      simp [map_add, map_smul]

/-- **The background generators of a differentiable family of fields are a differentiable
family**: if `v ↦ Y v l` is differentiable on a normed space `E` at every link, the background
generators of `Y v` along a path are `M.map (· v)` for a list `M` of differentiable maps. -/
theorem exists_differentiable_backgroundGenerators {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Y : E → LatticeLink X ι → selfAdjoint A}
    (hY : ∀ l, Differentiable ℝ fun v ↦ (Y v l : A)) (x : X) (w : List (ι × Bool)) :
    ∃ M : List (E → A), (∀ f ∈ M, Differentiable ℝ f) ∧
      ∀ v, backgroundGenerators e W (Y v) x w = M.map (· v) := by
  induction w generalizing x with
  | nil => exact ⟨[], by simp, fun _ ↦ rfl⟩
  | cons s w ih =>
    obtain ⟨M, hMd, hM⟩ := ih (stepTarget e x s)
    refine ⟨(fun v ↦ Complex.I • stepTransportDeriv W e (Y v) x s) ::
      M.map fun f v ↦ unitaryConj (stepTransport e W x s : unitary A) (f v), ?_, fun v ↦ ?_⟩
    · intro f hf
      rw [List.mem_cons, List.mem_map] at hf
      rcases hf with rfl | ⟨g, hg, rfl⟩
      · obtain ⟨μ, _ | _⟩ := s
        · simp only [stepTransportDeriv, Bool.false_eq_true, ↓reduceIte]
          exact (((unitaryConj _).differentiable.comp (hY _)).neg).const_smul Complex.I
        · simp only [stepTransportDeriv, ↓reduceIte]
          exact (hY _).const_smul Complex.I
      · exact (unitaryConj _).differentiable.comp (hMd g hg)
    · simp only [backgroundGenerators, hM, List.map_cons, List.map_map]
      rfl

/-- **The background generators are skew-adjoint**: each is `i` times a self-adjoint element. -/
theorem star_of_mem_backgroundGenerators (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) : ∀ z ∈ backgroundGenerators e W Y x w, star z = -z := by
  induction w generalizing x with
  | nil => simp [backgroundGenerators]
  | cons s w ih =>
    intro z hz
    rw [backgroundGenerators, List.mem_cons, List.mem_map] at hz
    rcases hz with rfl | ⟨z', hz', rfl⟩
    · have hs : IsSelfAdjoint (stepTransportDeriv W e Y x s) := by
        obtain ⟨μ, _ | _⟩ := s
        · simp only [stepTransportDeriv, Bool.false_eq_true, ↓reduceIte]
          exact (isSelfAdjoint_unitaryConj _ (Y _).2).neg
        · simp only [stepTransportDeriv, ↓reduceIte]
          exact (Y _).2
      rw [star_smul, hs.star_eq, Complex.star_def, Complex.conj_I, neg_smul]
    · rw [unitaryConj_apply]
      simp only [star_mul, star_star, ih _ z' hz', neg_mul, mul_neg, mul_assoc]

/-- **The flat-trace cubic identity at a background of any flux** (research note rs33 (3.11),
the `I` term of `W_p = I + (W_p - I)`): for `τ (a b) = τ (b a)` and `τ (a⋆) = τ a`, the background
generators `z` of a path satisfy `τ ((T₄ - T₃) z) = τ (S C)/2`, `S = ∑ zₐ`, `C = f″(0) - S²`
(`= ∑_{a<b} [zₐ, z_b]`). -/
theorem trace_expProdTaylor_four_sub_three_backgroundGenerators (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτs : ∀ a, τ (star a) = τ a)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (w : List (ι × Bool)) :
    τ (List.expProdTaylor 4 (backgroundGenerators e W Y x w) -
        List.expProdTaylor 3 (backgroundGenerators e W Y x w)) =
      τ ((backgroundGenerators e W Y x w).sum *
        (List.expProdDeriv₂ (backgroundGenerators e W Y x w) -
          (backgroundGenerators e W Y x w).sum * (backgroundGenerators e W Y x w).sum)) / 2 :=
  List.trace_expProdTaylor_four_sub_three_of_star_eq_neg (τ : A →ₗ[ℝ] ℝ) hτ hτs
    (star_of_mem_backgroundGenerators e W Y x w)

end Generators

section Seminorm

variable [AddGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)

omit [AddGroup X] in
/-- A seminorm with `ν (a h) ≤ ‖a‖ ν h` and `ν (h b) ≤ ν h ‖b‖` does not increase under unitary
conjugation. -/
theorem seminorm_unitaryConj_apply_le {ν : Seminorm ℂ A} (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (u : unitary A) (a : A) :
    ν (unitaryConj u a) ≤ ν a := by
  rw [unitaryConj_apply]
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim ((u : A) * a * star (u : A)) a]
  have h1 : ‖(u : A)‖ = 1 := CStarRing.norm_coe_unitary u
  have h2 : ‖star (u : A)‖ = 1 := by rw [norm_star, h1]
  calc ν ((u : A) * a * star (u : A)) ≤ ν ((u : A) * a) * ‖star (u : A)‖ := hr _ _
    _ ≤ ‖(u : A)‖ * ν a * ‖star (u : A)‖ :=
        mul_le_mul_of_nonneg_right (hl _ _) (norm_nonneg _)
    _ = ν a := by rw [h1, h2, one_mul, mul_one]

/-- **The generators of a field on a path have at most the `ν`-mass of the field on its links**,
for a seminorm with `ν (a h) ≤ ‖a‖ ν h` and `ν (h b) ≤ ν h ‖b‖`
(`sum_norm_backgroundGenerators`: equality for `ν = ‖·‖`). -/
theorem sum_seminorm_backgroundGenerators_le {ν : Seminorm ℂ A}
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (w : List (ι × Bool)) :
    ((backgroundGenerators e W Y x w).map ν).sum ≤
      ((pathLinks e x w).map fun l ↦ ν (Y l : A)).sum := by
  induction w generalizing x with
  | nil => simp [backgroundGenerators, pathLinks]
  | cons s w ih =>
    rw [backgroundGenerators, pathLinks_cons, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, List.map_map]
    refine add_le_add ?_ ((List.sum_le_sum fun z _ ↦
      seminorm_unitaryConj_apply_le hl hr _ z).trans (ih _))
    rw [map_smul_eq_mul, Complex.norm_I, one_mul]
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTransportDeriv, stepLink, Bool.false_eq_true, ↓reduceIte, map_neg_eq_map]
      exact seminorm_unitaryConj_apply_le hl hr _ _
    · simp [stepTransportDeriv, stepLink]

omit [AddGroup X] in
/-- The `ν`-mass of `Pi.single b z` on a list of links is `ν z` times the number of occurrences
of `b`. -/
theorem sum_seminorm_single [DecidableEq (LatticeLink X ι)] (ν : Seminorm ℂ A)
    (b : LatticeLink X ι) (z : selfAdjoint A) (P : List (LatticeLink X ι)) :
    (P.map fun l ↦ ν ((Pi.single b z : LatticeLink X ι → selfAdjoint A) l : A)).sum =
      P.count b * ν (z : A) := by
  induction P with
  | nil => simp
  | cons l P ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases hb : l = b
    · subst hb
      simp
      ring
    · simp [hb]

end Seminorm

section Remainder

variable [AddCommGroup X] [LinearOrder ι] (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- **The gradient bound of the quartic remainder of the Wilson action at a background**
(the quartic part of the remainder estimate in the proof of T. Bałaban, CMP 102 (1985), 277,
Proposition 4; research note rs33 (3.9), operator norms): for any `τ`, plaquette set `P`,
fields `Y`, `h` and background `W` (any flux),
`|d/dt ∑_{p ∈ P} τ (R₄(z_p(Y + t h)) W_p)|₀| ≤ ‖τ‖ ∑_p m_p(h) m_p(Y)³ e^{m_p(Y)} / 6`,
`z_p` the background generators of the boundary of `p`, `R₄ = ∏ exp - T₄` the part of total
degree `≥ 4` (`List.expProdTaylor`), `m_p = pathMass` the mass on the boundary of `p`. -/
theorem abs_deriv_quarticRemainder_le (τ : A →L[ℝ] ℝ) (P : Finset (LatticePlaquette X ι))
    (Y h : LatticeLink X ι → selfAdjoint A) :
    |deriv (fun t : ℝ ↦ ∑ p ∈ P, τ ((((backgroundGenerators e W (Y + t • h) p.site
        (squareWord p)).map exp).prod - List.expProdTaylor 4
          (backgroundGenerators e W (Y + t • h) p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary A) : A))) 0| ≤
      ‖τ‖ * ∑ p ∈ P, pathMass e h p.site (squareWord p) *
        pathMass e Y p.site (squareWord p) ^ 3 *
          Real.exp (pathMass e Y p.site (squareWord p)) / 6 := by
  have hR : 0 ≤ ‖τ‖ * ∑ p ∈ P, pathMass e h p.site (squareWord p) *
      pathMass e Y p.site (squareWord p) ^ 3 *
        Real.exp (pathMass e Y p.site (squareWord p)) / 6 :=
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun p _ ↦ by
      have := pathMass_nonneg e h p.site (squareWord p)
      have := pathMass_nonneg e Y p.site (squareWord p)
      positivity)
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h0 : (fun t : ℝ ↦ ∑ p ∈ P, τ ((((backgroundGenerators e W (Y + t • h) p.site
        (squareWord p)).map exp).prod - List.expProdTaylor 4
          (backgroundGenerators e W (Y + t • h) p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary A) : A))) = fun _ ↦ 0 :=
      funext fun t ↦ Finset.sum_eq_zero fun p _ ↦ by
        rw [Subsingleton.elim (_ * _ : A) 0, map_zero]
    rw [h0, deriv_const, abs_zero]
    exact hR
  set L : LatticePlaquette X ι → List (A × A) := fun p ↦
    (backgroundGenerators e W Y p.site (squareWord p)).zip
      (backgroundGenerators e W h p.site (squareWord p)) with hLdef
  have hL (p : LatticePlaquette X ι) (t : ℝ) :
      backgroundGenerators e W (Y + t • h) p.site (squareWord p) =
        (L p).map fun q ↦ q.1 + t • q.2 :=
    backgroundGenerators_add_smul e W Y h t _ _
  simp only [hL]
  have hd (p : LatticePlaquette X ι) : HasDerivAt (fun t : ℝ ↦ τ (((((L p).map fun q ↦
      q.1 + t • q.2).map exp).prod - List.expProdTaylor 4 ((L p).map fun q ↦ q.1 + t • q.2)) *
        ((plaquetteHolonomy e W p : unitary A) : A)))
      (τ (deriv (fun t : ℝ ↦ (((L p).map fun q ↦ q.1 + t • q.2).map exp).prod -
        List.expProdTaylor 4 ((L p).map fun q ↦ q.1 + t • q.2)) 0 *
          ((plaquetteHolonomy e W p : unitary A) : A))) 0 :=
    τ.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((List.differentiable_prod_exp_sub_expProdTaylor_line 4 (L p) 0).hasDerivAt.mul_const _)
  rw [(HasDerivAt.fun_sum fun p _ ↦ hd p).deriv, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  have hlen : (backgroundGenerators e W Y p.site (squareWord p)).length =
      (backgroundGenerators e W h p.site (squareWord p)).length := by
    rw [length_backgroundGenerators, length_backgroundGenerators]
  have h1 : ((L p).map fun q ↦ ‖q.1‖).sum = pathMass e Y p.site (squareWord p) := by
    rw [show (fun q : A × A ↦ ‖q.1‖) = (‖·‖) ∘ Prod.fst from rfl, ← List.map_map, hLdef,
      List.map_fst_zip hlen.le, sum_norm_backgroundGenerators, pathMass_eq]
  have h2 : ((L p).map fun q ↦ ‖q.2‖).sum = pathMass e h p.site (squareWord p) := by
    rw [show (fun q : A × A ↦ ‖q.2‖) = (‖·‖) ∘ Prod.snd from rfl, ← List.map_map, hLdef,
      List.map_snd_zip hlen.ge, sum_norm_backgroundGenerators, pathMass_eq]
  have hB := List.norm_deriv_prod_exp_sub_expProdTaylor_four_line_le (L p)
  rw [h1, h2] at hB
  rw [← Real.norm_eq_abs]
  refine (τ.le_opNorm _).trans ?_
  rw [CStarRing.norm_mul_coe_unitary]
  exact mul_le_mul_of_nonneg_left (hB.trans_eq (by ring)) (norm_nonneg _)

omit [LinearOrder ι] in
/-- The mass of `Pi.single b z` on a path is `‖z‖` times the number of occurrences of `b`. -/
theorem pathMass_single [DecidableEq (LatticeLink X ι)] (b : LatticeLink X ι)
    (z : selfAdjoint A) (x : X) (w : List (ι × Bool)) :
    pathMass e (Pi.single b z) x w = (pathLinks e x w).count b * ‖(z : A)‖ := by
  rw [pathMass_eq]
  exact sum_seminorm_single (normSeminorm ℂ A) b z _

/-- On the boundary of a plaquette the mass of a field bounded by `u` is at most `4 u`. -/
theorem pathMass_squareWord_le {Y : LatticeLink X ι → selfAdjoint A} {u : ℝ}
    (hY : ∀ l, ‖(Y l : A)‖ ≤ u) (p : LatticePlaquette X ι) :
    pathMass e Y p.site (squareWord p) ≤ 4 * u := by
  rw [pathMass_eq]
  have h := List.sum_le_length_nsmul ((pathLinks e p.site (squareWord p)).map
    fun l ↦ ‖(Y l : A)‖) u (by simp [hY])
  simpa [squareWord, pathLinks] using h

/-- **The derivative of the quartic remainder at one link** (the directional form of research
note rs33 (3.10) before the traceless projection, with the operator norm on the direction; the
operator-norm gradient for `U(n)`: `abs_deriv_reTrace_quarticRemainder_single_le`): on a finite
lattice,
for a field bounded by `u` on every link and a background
of any flux, the derivative of the quartic remainder in the direction `z` at the link `b` is at
most `‖τ‖ (64/3) (d - 1) u³ e^{4u} ‖z‖`, `d - 1` from the incidence `2 (d - 1)`
(`sum_count_pathLinks_squareWord`). -/
theorem abs_deriv_quarticRemainder_single_le [Fintype X] [DecidableEq X] [Fintype ι]
    (τ : A →L[ℝ] ℝ) {Y : LatticeLink X ι → selfAdjoint A} {u : ℝ} (hY : ∀ l, ‖(Y l : A)‖ ≤ u)
    (b : LatticeLink X ι) (z : selfAdjoint A) :
    |deriv (fun t : ℝ ↦ ∑ p, τ ((((backgroundGenerators e W
        (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint A)) p.site
          (squareWord p)).map exp).prod - List.expProdTaylor 4 (backgroundGenerators e W
            (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint A)) p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary A) : A))) 0| ≤
      ‖τ‖ * (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * u ^ 3 * Real.exp (4 * u) *
        ‖(z : A)‖ := by
  refine (abs_deriv_quarticRemainder_le e W τ Finset.univ Y
    (Pi.single b z : LatticeLink X ι → selfAdjoint A)).trans ?_
  have hu : 0 ≤ u := (norm_nonneg _).trans (hY b)
  have hp (p : LatticePlaquette X ι) : pathMass e (Pi.single b z) p.site (squareWord p) *
      pathMass e Y p.site (squareWord p) ^ 3 * Real.exp (pathMass e Y p.site (squareWord p)) / 6 ≤
        ((pathLinks e p.site (squareWord p)).count b : ℝ) * ‖(z : A)‖ *
          ((4 * u) ^ 3 * Real.exp (4 * u) / 6) := by
    rw [pathMass_single]
    have h0 := pathMass_nonneg e Y p.site (squareWord p)
    have h4 := pathMass_squareWord_le e hY p
    have h3 : pathMass e Y p.site (squareWord p) ^ 3 *
        Real.exp (pathMass e Y p.site (squareWord p)) ≤ (4 * u) ^ 3 * Real.exp (4 * u) :=
      mul_le_mul (pow_le_pow_left₀ h0 h4 3) (Real.exp_le_exp.2 h4) (Real.exp_pos _).le
        (by positivity)
    have hc : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ‖(z : A)‖ := by positivity
    calc _ = ((pathLinks e p.site (squareWord p)).count b : ℝ) * ‖(z : A)‖ *
          (pathMass e Y p.site (squareWord p) ^ 3 *
            Real.exp (pathMass e Y p.site (squareWord p))) / 6 := by ring
      _ ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ‖(z : A)‖ *
          ((4 * u) ^ 3 * Real.exp (4 * u)) / 6 := by gcongr
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hp p) (norm_nonneg _)).trans
    (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, sum_count_pathLinks_squareWord]
  push_cast
  ring

/-- **The gradient bound of the quartic remainder in a trace-dual seminorm** (rs33 (N2), the
quartic part of the remainder estimate in the proof of T. Bałaban, CMP 102 (1985), 277,
Proposition 4): for a continuous seminorm `ν` with `ν (a h) ≤ ‖a‖ ν h`, `ν (h b) ≤ ν h ‖b‖` and
a functional `τ` with `|τ a| ≤ ν a` (`ν` the trace norm and `τ = re tr`:
`abs_deriv_reTrace_quarticRemainder_le`),
`|d/dt ∑_{p ∈ P} τ (R₄(z_p(Y + t h)) W_p)|₀| ≤ ∑_p (∑_{l ∈ ∂p} ν (h l)) m_p(Y)³ e^{m_p(Y)} / 6`,
`m_p = pathMass` the operator-norm mass of `Y` on the boundary of `p`. -/
theorem abs_deriv_quarticRemainder_le_seminorm {ν : Seminorm ℂ A} (hν : Continuous ν)
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖)
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a) (P : Finset (LatticePlaquette X ι))
    (Y h : LatticeLink X ι → selfAdjoint A) :
    |deriv (fun t : ℝ ↦ ∑ p ∈ P, τ ((((backgroundGenerators e W (Y + t • h) p.site
        (squareWord p)).map exp).prod - List.expProdTaylor 4
          (backgroundGenerators e W (Y + t • h) p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary A) : A))) 0| ≤
      ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum *
        pathMass e Y p.site (squareWord p) ^ 3 *
          Real.exp (pathMass e Y p.site (squareWord p)) / 6 := by
  have hR : 0 ≤ ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum *
      pathMass e Y p.site (squareWord p) ^ 3 *
        Real.exp (pathMass e Y p.site (squareWord p)) / 6 :=
    Finset.sum_nonneg fun p _ ↦ by
      have := pathMass_nonneg e Y p.site (squareWord p)
      have : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum :=
        List.sum_nonneg fun a ha ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
          exact apply_nonneg ν _
      positivity
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h0 : (fun t : ℝ ↦ ∑ p ∈ P, τ ((((backgroundGenerators e W (Y + t • h) p.site
        (squareWord p)).map exp).prod - List.expProdTaylor 4
          (backgroundGenerators e W (Y + t • h) p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary A) : A))) = fun _ ↦ 0 :=
      funext fun t ↦ Finset.sum_eq_zero fun p _ ↦ by
        rw [Subsingleton.elim (_ * _ : A) 0, map_zero]
    rw [h0, deriv_const, abs_zero]
    exact hR
  set L : LatticePlaquette X ι → List (A × A) := fun p ↦
    (backgroundGenerators e W Y p.site (squareWord p)).zip
      (backgroundGenerators e W h p.site (squareWord p)) with hLdef
  have hL (p : LatticePlaquette X ι) (t : ℝ) :
      backgroundGenerators e W (Y + t • h) p.site (squareWord p) =
        (L p).map fun q ↦ q.1 + t • q.2 :=
    backgroundGenerators_add_smul e W Y h t _ _
  simp only [hL]
  have hd (p : LatticePlaquette X ι) : HasDerivAt (fun t : ℝ ↦ τ (((((L p).map fun q ↦
      q.1 + t • q.2).map exp).prod - List.expProdTaylor 4 ((L p).map fun q ↦ q.1 + t • q.2)) *
        ((plaquetteHolonomy e W p : unitary A) : A)))
      (τ (deriv (fun t : ℝ ↦ (((L p).map fun q ↦ q.1 + t • q.2).map exp).prod -
        List.expProdTaylor 4 ((L p).map fun q ↦ q.1 + t • q.2)) 0 *
          ((plaquetteHolonomy e W p : unitary A) : A))) 0 :=
    τ.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((List.differentiable_prod_exp_sub_expProdTaylor_line 4 (L p) 0).hasDerivAt.mul_const _)
  rw [(HasDerivAt.fun_sum fun p _ ↦ hd p).deriv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  have hlen : (backgroundGenerators e W Y p.site (squareWord p)).length =
      (backgroundGenerators e W h p.site (squareWord p)).length := by
    rw [length_backgroundGenerators, length_backgroundGenerators]
  have h1 : ((L p).map fun q ↦ ‖q.1‖).sum = pathMass e Y p.site (squareWord p) := by
    rw [show (fun q : A × A ↦ ‖q.1‖) = (‖·‖) ∘ Prod.fst from rfl, ← List.map_map, hLdef,
      List.map_fst_zip hlen.le, sum_norm_backgroundGenerators, pathMass_eq]
  have h2 : ((L p).map fun q ↦ ν q.2).sum ≤
      ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum := by
    rw [show (fun q : A × A ↦ ν q.2) = ν ∘ Prod.snd from rfl, ← List.map_map, hLdef,
      List.map_snd_zip hlen.ge]
    exact sum_seminorm_backgroundGenerators_le e W hl hr h _ _
  have hB := List.seminorm_deriv_prod_exp_sub_expProdTaylor_four_line_le (ν.restrictScalars ℝ)
    hν hl hr (L p)
  simp only [Seminorm.coe_restrictScalars] at hB
  rw [h1] at hB
  have h0 := pathMass_nonneg e Y p.site (squareWord p)
  refine (hτ _).trans ((hr _ _).trans ?_)
  rw [CStarRing.norm_coe_unitary, mul_one]
  refine hB.trans ((div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 6)).2 ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (pow_nonneg h0 3))
    (Real.exp_pos _).le

/-- **The derivative of the quartic remainder at one link in a trace-dual seminorm**
(rs33 (N3)–(N4) before the traceless projection, in directional form): on a finite lattice,
for a field bounded by `u` in operator norm on every link and a background of any flux, the
derivative of the quartic remainder in the direction `z` at the link `b` is at most
`(64/3) (d - 1) u³ e^{4u} ν z`, for `ν`, `τ` as in `abs_deriv_quarticRemainder_le_seminorm`. -/
theorem abs_deriv_quarticRemainder_single_le_seminorm [Fintype X] [DecidableEq X] [Fintype ι]
    {ν : Seminorm ℂ A} (hν : Continuous ν) (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a)
    {Y : LatticeLink X ι → selfAdjoint A} {u : ℝ} (hY : ∀ l, ‖(Y l : A)‖ ≤ u)
    (b : LatticeLink X ι) (z : selfAdjoint A) :
    |deriv (fun t : ℝ ↦ ∑ p, τ ((((backgroundGenerators e W
        (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint A)) p.site
          (squareWord p)).map exp).prod - List.expProdTaylor 4 (backgroundGenerators e W
            (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint A)) p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary A) : A))) 0| ≤
      (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * u ^ 3 * Real.exp (4 * u) * ν (z : A) := by
  refine (abs_deriv_quarticRemainder_le_seminorm e W hν hl hr τ hτ Finset.univ Y
    (Pi.single b z : LatticeLink X ι → selfAdjoint A)).trans ?_
  have hu : 0 ≤ u := (norm_nonneg _).trans (hY b)
  have hp (p : LatticePlaquette X ι) : ((pathLinks e p.site (squareWord p)).map fun l ↦
      ν ((Pi.single b z : LatticeLink X ι → selfAdjoint A) l : A)).sum *
      pathMass e Y p.site (squareWord p) ^ 3 * Real.exp (pathMass e Y p.site (squareWord p)) / 6 ≤
        ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) *
          ((4 * u) ^ 3 * Real.exp (4 * u) / 6) := by
    rw [sum_seminorm_single]
    have h0 := pathMass_nonneg e Y p.site (squareWord p)
    have h4 := pathMass_squareWord_le e hY p
    have h3 : pathMass e Y p.site (squareWord p) ^ 3 *
        Real.exp (pathMass e Y p.site (squareWord p)) ≤ (4 * u) ^ 3 * Real.exp (4 * u) :=
      mul_le_mul (pow_le_pow_left₀ h0 h4 3) (Real.exp_le_exp.2 h4) (Real.exp_pos _).le
        (by positivity)
    have hc : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) :=
      mul_nonneg (Nat.cast_nonneg _) (apply_nonneg ν _)
    calc _ = ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) *
          (pathMass e Y p.site (squareWord p) ^ 3 *
            Real.exp (pathMass e Y p.site (squareWord p))) / 6 := by ring
      _ ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) *
          ((4 * u) ^ 3 * Real.exp (4 * u)) / 6 := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum fun p _ ↦ hp p).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, sum_count_pathLinks_squareWord]
  push_cast
  ring

/-- **The gradient bound of the cubic Wilson term times a plaquette factor** (the marked-word cubic
majorant of research note rs33 §10 and rs75 (5.2)): for `ν`, `τ` as in
`abs_deriv_quarticRemainder_le_seminorm`, factors `B_p` and `T₄ - T₃` the cubic part
(`List.expProdTaylor`),
`|d/dt ∑_{p ∈ P} τ ((T₄ - T₃)(z_p(Y + t h)) B_p)|₀| ≤ ∑_p ‖B_p‖ (∑_{l ∈ ∂p} ν (h l)) m_p(Y)²/2`,
at backgrounds of any flux. `B_p = W_p - 1` is `abs_deriv_cubicTerm_mul_sub_one_le_seminorm`;
`B_p = W_p` is the cubic term with the background holonomy kept. -/
theorem abs_deriv_cubicTerm_mul_le_seminorm {ν : Seminorm ℂ A} (hν : Continuous ν)
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖)
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a) (P : Finset (LatticePlaquette X ι))
    (Y h : LatticeLink X ι → selfAdjoint A) (B : LatticePlaquette X ι → A) :
    |deriv (fun t : ℝ ↦ ∑ p ∈ P, τ ((List.expProdTaylor 4
        (backgroundGenerators e W (Y + t • h) p.site (squareWord p)) - List.expProdTaylor 3
          (backgroundGenerators e W (Y + t • h) p.site (squareWord p))) *
        (B p))) 0| ≤
      ∑ p ∈ P, ‖B p‖ *
        ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum *
          pathMass e Y p.site (squareWord p) ^ 2 / 2 := by
  have hR : 0 ≤ ∑ p ∈ P, ‖B p‖ *
      ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum *
        pathMass e Y p.site (squareWord p) ^ 2 / 2 :=
    Finset.sum_nonneg fun p _ ↦ by
      have : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum :=
        List.sum_nonneg fun a ha ↦ by
          obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
          exact apply_nonneg ν _
      positivity
  rcases subsingleton_or_nontrivial A with hA | hA
  · have h0 : (fun t : ℝ ↦ ∑ p ∈ P, τ ((List.expProdTaylor 4
        (backgroundGenerators e W (Y + t • h) p.site (squareWord p)) - List.expProdTaylor 3
          (backgroundGenerators e W (Y + t • h) p.site (squareWord p))) *
        (B p))) = fun _ ↦ 0 :=
      funext fun t ↦ Finset.sum_eq_zero fun p _ ↦ by
        rw [Subsingleton.elim (_ * _ : A) 0, map_zero]
    rw [h0, deriv_const, abs_zero]
    exact hR
  set L : LatticePlaquette X ι → List (A × A) := fun p ↦
    (backgroundGenerators e W Y p.site (squareWord p)).zip
      (backgroundGenerators e W h p.site (squareWord p)) with hLdef
  have hL (p : LatticePlaquette X ι) (t : ℝ) :
      backgroundGenerators e W (Y + t • h) p.site (squareWord p) =
        (L p).map fun q ↦ q.1 + t • q.2 :=
    backgroundGenerators_add_smul e W Y h t _ _
  simp only [hL]
  have hd (p : LatticePlaquette X ι) : HasDerivAt (fun t : ℝ ↦ τ ((List.expProdTaylor 4
      ((L p).map fun q ↦ q.1 + t • q.2) - List.expProdTaylor 3 ((L p).map fun q ↦
        q.1 + t • q.2)) * (B p)))
      (τ (deriv (fun t : ℝ ↦ List.expProdTaylor 4 ((L p).map fun q ↦ q.1 + t • q.2) -
        List.expProdTaylor 3 ((L p).map fun q ↦ q.1 + t • q.2)) 0 *
          (B p))) 0 :=
    τ.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((((List.differentiable_expProdTaylor_line 4 (L p)).fun_sub
        (List.differentiable_expProdTaylor_line 3 (L p))) 0).hasDerivAt.mul_const _)
  rw [(HasDerivAt.fun_sum fun p _ ↦ hd p).deriv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  have hlen : (backgroundGenerators e W Y p.site (squareWord p)).length =
      (backgroundGenerators e W h p.site (squareWord p)).length := by
    rw [length_backgroundGenerators, length_backgroundGenerators]
  have h1 : ((L p).map fun q ↦ ‖q.1‖).sum = pathMass e Y p.site (squareWord p) := by
    rw [show (fun q : A × A ↦ ‖q.1‖) = (‖·‖) ∘ Prod.fst from rfl, ← List.map_map, hLdef,
      List.map_fst_zip hlen.le, sum_norm_backgroundGenerators, pathMass_eq]
  have h2 : ((L p).map fun q ↦ ν q.2).sum ≤
      ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum := by
    rw [show (fun q : A × A ↦ ν q.2) = ν ∘ Prod.snd from rfl, ← List.map_map, hLdef,
      List.map_snd_zip hlen.ge]
    exact sum_seminorm_backgroundGenerators_le e W hl hr h _ _
  have hB := List.seminorm_deriv_expProdTaylor_four_sub_three_line_le (ν.restrictScalars ℝ)
    hν hl hr (L p)
  simp only [Seminorm.coe_restrictScalars] at hB
  rw [h1] at hB
  have h0 := pathMass_nonneg e Y p.site (squareWord p)
  refine (hτ _).trans ((hr _ _).trans ?_)
  have hB' := hB.trans ((div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).2
    (mul_le_mul_of_nonneg_right h2 (pow_nonneg h0 2)))
  exact (mul_le_mul_of_nonneg_right hB' (norm_nonneg _)).trans_eq (by ring)

/-- **The gradient bound of the cubic Wilson term times the background defect** (research note
rs33 §10, the `W_p - I` part of the cubic term in the proof of T. Bałaban, CMP 102 (1985), 277,
Proposition 4; the `I` part is `trace_expProdTaylor_four_sub_three_backgroundGenerators`): for
`ν`, `τ` as in `abs_deriv_quarticRemainder_le_seminorm`, with `T₄ - T₃` the cubic part
(`List.expProdTaylor`),
`|d/dt ∑_{p ∈ P} τ ((T₄ - T₃)(z_p(Y + t h)) (W_p - 1))|₀|
  ≤ ∑_p ‖W_p - 1‖ (∑_{l ∈ ∂p} ν (h l)) m_p(Y)²/2`
(the marked-word cubic majorant `δ_p h₁ a²/2`), at backgrounds of any flux. -/
theorem abs_deriv_cubicTerm_mul_sub_one_le_seminorm {ν : Seminorm ℂ A} (hν : Continuous ν)
    (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h) (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖)
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a) (P : Finset (LatticePlaquette X ι))
    (Y h : LatticeLink X ι → selfAdjoint A) :
    |deriv (fun t : ℝ ↦ ∑ p ∈ P, τ ((List.expProdTaylor 4
        (backgroundGenerators e W (Y + t • h) p.site (squareWord p)) - List.expProdTaylor 3
          (backgroundGenerators e W (Y + t • h) p.site (squareWord p))) *
        (((plaquetteHolonomy e W p : unitary A) : A) - 1))) 0| ≤
      ∑ p ∈ P, ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
        ((pathLinks e p.site (squareWord p)).map fun l ↦ ν (h l : A)).sum *
          pathMass e Y p.site (squareWord p) ^ 2 / 2 :=
  abs_deriv_cubicTerm_mul_le_seminorm e W hν hl hr τ hτ P Y h fun p ↦
    ((plaquetteHolonomy e W p : unitary A) : A) - 1

/-- **The cubic Wilson term times a plaquette factor at one link, on a local stencil** (the
marked-word bound of research note rs75 (5.1)–(5.2) in lattice units): on a finite lattice, for
`ν`, `τ` as in `abs_deriv_quarticRemainder_le_seminorm`, a plaquette set `P` and factors `B_p`, if
on the plaquettes of `P` through `b` the field is bounded by `a` on every boundary link and
`‖B_p‖ ≤ δ`, the derivative in the direction `z` at `b` of
`∑_{p ∈ P} τ ((T₄ - T₃)(z_p) B_p)` is at most `16 (d - 1) δ a² ν z` (each of the at most
`2 (d - 1)` occurrences of `b` costs `δ (4 a)²/2`). -/
theorem abs_deriv_cubicTerm_mul_single_le_of_stencil [Finite X] [DecidableEq X] [Fintype ι]
    {ν : Seminorm ℂ A} (hν : Continuous ν) (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a)
    (P : Finset (LatticePlaquette X ι)) (B : LatticePlaquette X ι → A)
    (Y : LatticeLink X ι → selfAdjoint A) (b : LatticeLink X ι) {a δ : ℝ} (hδ0 : 0 ≤ δ)
    (ha : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) →
      ∀ l ∈ pathLinks e p.site (squareWord p), ‖(Y l : A)‖ ≤ a)
    (hB : ∀ p ∈ P, b ∈ pathLinks e p.site (squareWord p) → ‖B p‖ ≤ δ) (z : selfAdjoint A) :
    |deriv (fun t : ℝ ↦ ∑ p ∈ P, τ ((List.expProdTaylor 4 (backgroundGenerators e W
        (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint A)) p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators e W
            (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint A)) p.site (squareWord p))) *
        B p)) 0| ≤
      16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * a ^ 2 * ν (z : A) := by
  have := Fintype.ofFinite X
  refine (abs_deriv_cubicTerm_mul_le_seminorm e W hν hl hr τ hτ P Y
    (Pi.single b z : LatticeLink X ι → selfAdjoint A) B).trans ?_
  have hz := apply_nonneg ν (z : A)
  have hp (p : LatticePlaquette X ι) (hp : p ∈ P) : ‖B p‖ *
      ((pathLinks e p.site (squareWord p)).map fun l ↦
        ν ((Pi.single b z : LatticeLink X ι → selfAdjoint A) l : A)).sum *
      pathMass e Y p.site (squareWord p) ^ 2 / 2 ≤
        ((pathLinks e p.site (squareWord p)).count b : ℝ) * (ν (z : A) * (8 * δ * a ^ 2)) := by
    rw [sum_seminorm_single]
    by_cases hb : b ∈ pathLinks e p.site (squareWord p)
    · have h0 := pathMass_nonneg e Y p.site (squareWord p)
      have h4 : pathMass e Y p.site (squareWord p) ≤ 4 * a := by
        rw [pathMass_eq]
        have h := List.sum_le_length_nsmul ((pathLinks e p.site (squareWord p)).map
          fun l ↦ ‖(Y l : A)‖) a fun x hx ↦ by
            obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
            exact ha p hp hb l hl
        simpa [squareWord, pathLinks] using h
      have hc : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) :=
        mul_nonneg (Nat.cast_nonneg _) hz
      have h2 : pathMass e Y p.site (squareWord p) ^ 2 ≤ (4 * a) ^ 2 := pow_le_pow_left₀ h0 h4 2
      calc _ = ‖B p‖ * (((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) *
            pathMass e Y p.site (squareWord p) ^ 2) / 2 := by ring
        _ ≤ δ * (((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) * (4 * a) ^ 2) /
            2 := by
          gcongr
          exact hB p hp hb
        _ = _ := by ring
    · rw [show (((pathLinks e p.site (squareWord p)).count b : ℕ) : ℝ) = 0 by
        exact_mod_cast List.count_eq_zero.2 hb]
      simp
  calc _ ≤ ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).count b : ℝ) *
        (ν (z : A) * (8 * δ * a ^ 2)) := Finset.sum_le_sum hp
    _ ≤ ∑ p, ((pathLinks e p.site (squareWord p)).count b : ℝ) *
        (ν (z : A) * (8 * δ * a ^ 2)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) fun _ _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hz (by positivity))
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_count_pathLinks_squareWord]
      push_cast
      ring

/-- **The derivative of the cubic Wilson term times the background defect at one link** (rs33
§10, the per-link unprojected bound `16 (d - 1) ε r² s⁻³` in lattice units, directional form):
on a finite lattice, for a field bounded by `u` in operator norm on every link and a background
with `‖W_p - 1‖ ≤ δ` on every plaquette, the derivative in the direction `z` at the link `b` is
at most `16 (d - 1) δ u² ν z`, for `ν`, `τ` as in `abs_deriv_quarticRemainder_le_seminorm`. -/
theorem abs_deriv_cubicTerm_mul_sub_one_single_le_seminorm [Fintype X] [DecidableEq X]
    [Fintype ι] {ν : Seminorm ℂ A} (hν : Continuous ν) (hl : ∀ a h : A, ν (a * h) ≤ ‖a‖ * ν h)
    (hr : ∀ h b : A, ν (h * b) ≤ ν h * ‖b‖) (τ : A →L[ℝ] ℝ) (hτ : ∀ a, |τ a| ≤ ν a)
    {Y : LatticeLink X ι → selfAdjoint A} {u δ : ℝ} (hY : ∀ l, ‖(Y l : A)‖ ≤ u)
    (hW : ∀ p, ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ)
    (b : LatticeLink X ι) (z : selfAdjoint A) :
    |deriv (fun t : ℝ ↦ ∑ p, τ ((List.expProdTaylor 4 (backgroundGenerators e W
        (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint A)) p.site (squareWord p)) -
          List.expProdTaylor 3 (backgroundGenerators e W
            (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint A)) p.site (squareWord p))) *
        (((plaquetteHolonomy e W p : unitary A) : A) - 1))) 0| ≤
      16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * u ^ 2 * ν (z : A) := by
  refine (abs_deriv_cubicTerm_mul_sub_one_le_seminorm e W hν hl hr τ hτ Finset.univ Y
    (Pi.single b z : LatticeLink X ι → selfAdjoint A)).trans ?_
  have hp (p : LatticePlaquette X ι) : ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
      ((pathLinks e p.site (squareWord p)).map fun l ↦
        ν ((Pi.single b z : LatticeLink X ι → selfAdjoint A) l : A)).sum *
      pathMass e Y p.site (squareWord p) ^ 2 / 2 ≤
        ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) * (8 * δ * u ^ 2) := by
    rw [sum_seminorm_single]
    have h0 := pathMass_nonneg e Y p.site (squareWord p)
    have h4 := pathMass_squareWord_le e hY p
    have hc : 0 ≤ ((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) :=
      mul_nonneg (Nat.cast_nonneg _) (apply_nonneg ν _)
    have h2 : pathMass e Y p.site (squareWord p) ^ 2 ≤ (4 * u) ^ 2 := pow_le_pow_left₀ h0 h4 2
    calc _ = ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
          (((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) *
            pathMass e Y p.site (squareWord p) ^ 2) / 2 := by ring
      _ ≤ ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
          (((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) * (4 * u) ^ 2) / 2 := by
          gcongr
      _ ≤ δ * (((pathLinks e p.site (squareWord p)).count b : ℝ) * ν (z : A) * (4 * u) ^ 2) /
          2 := by
          gcongr
          exact hW p
      _ = _ := by ring
  refine (Finset.sum_le_sum fun p _ ↦ hp p).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, sum_count_pathLinks_squareWord]
  push_cast
  ring

/-- **The derivative of a plaquette sum along a line is linear in the direction**: for summands
`Φ_p` of the background generators that are differentiable along every differentiable family on
`ℝ × ℝ`, `h ↦ d/dt ∑_{p ∈ P} Φ_p (z_p(Y + t h))|₀` is a linear map (`lineDeriv`, additive by
`lineDeriv_add_of_differentiableAt` on the plane of two directions, at backgrounds of any
flux and on any lattice). -/
theorem exists_linearMap_deriv_sum_backgroundGenerators {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (P : Finset (LatticePlaquette X ι)) (Φ : LatticePlaquette X ι → List A → F)
    (hΦ : ∀ p (M : List (ℝ × ℝ → A)), (∀ f ∈ M, Differentiable ℝ f) →
      Differentiable ℝ fun q ↦ Φ p (M.map (· q)))
    (Y : LatticeLink X ι → selfAdjoint A) :
    ∃ ℓ : (LatticeLink X ι → selfAdjoint A) →ₗ[ℝ] F, ∀ h, ℓ h = deriv (fun t : ℝ ↦
      ∑ p ∈ P, Φ p (backgroundGenerators e W (Y + t • h) p.site (squareWord p))) 0 := by
  refine ⟨{ toFun := lineDeriv ℝ (fun Y' ↦ ∑ p ∈ P, Φ p (backgroundGenerators e W Y' p.site
      (squareWord p))) Y, map_add' := fun h₁ h₂ ↦ ?_, map_smul' := fun c h ↦ lineDeriv_smul },
    fun h ↦ rfl⟩
  refine lineDeriv_add_of_differentiableAt (Differentiable.differentiableAt ?_)
  have hY (l : LatticeLink X ι) :
      Differentiable ℝ fun q : ℝ × ℝ ↦ ((Y + q.1 • h₁ + q.2 • h₂) l : A) := by
    simp only [Pi.add_apply, Pi.smul_apply, AddSubgroup.coe_add, selfAdjoint.val_smul]
    fun_prop
  choose M hMd hM using fun p : LatticePlaquette X ι ↦
    exists_differentiable_backgroundGenerators e W
      (Y := fun q : ℝ × ℝ ↦ Y + q.1 • h₁ + q.2 • h₂) hY p.site (squareWord p)
  simp only [hM]
  exact Differentiable.fun_sum fun p _ ↦ hΦ p (M p) (hMd p)

end Remainder

section Matrix

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [AddCommGroup X] [LinearOrder ι] (e : ι → X)
  (W : LatticeLink X ι → unitary (Matrix n n ℂ))

/-- **The gradient bound of the quartic remainder of the `U(n)` Wilson action at a background,
with the trace norm on the direction** (rs33 §10 (N2) in the trace normalization; the quartic
part of the remainder estimate in the proof of T. Bałaban, CMP 102 (1985), 277, Proposition 4):
for any plaquette set `P`, Hermitian fields `Y`, `h` and background `W` (any flux),
`|d/dt ∑_{p ∈ P} re tr (R₄(z_p(Y + t h)) W_p)|₀| ≤ ∑_p (∑_{l ∈ ∂p} ‖h l‖₁) m_p(Y)³ e^{m_p(Y)}/6`,
`m_p = pathMass` the operator-norm mass of `Y` on the boundary of `p`, independently of `n`. -/
theorem abs_deriv_reTrace_quarticRemainder_le (P : Finset (LatticePlaquette X ι))
    (Y h : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) :
    |deriv (fun t : ℝ ↦ ∑ p ∈ P, reTrace n ((((backgroundGenerators e W (Y + t • h) p.site
        (squareWord p)).map exp).prod - List.expProdTaylor 4
          (backgroundGenerators e W (Y + t • h) p.site (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) 0| ≤
      ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).map fun l ↦
        Matrix.traceNorm (h l : Matrix n n ℂ)).sum * pathMass e Y p.site (squareWord p) ^ 3 *
          Real.exp (pathMass e Y p.site (squareWord p)) / 6 :=
  abs_deriv_quarticRemainder_le_seminorm e W (ν := Matrix.traceNormSeminorm)
    Matrix.continuous_traceNormSeminorm Matrix.traceNorm_mul_le_norm_mul
    Matrix.traceNorm_mul_le_mul_norm
    (reTrace n) Matrix.abs_re_trace_le_traceNorm P Y h

/-- **The derivative of the quartic remainder of the `U(n)` Wilson action at one link, with the
trace norm on the direction** (rs33 §10 (N3)–(N4) before the traceless projection, in the trace
normalization, directional form: the operator-norm gradient bound by trace duality): on a finite
lattice, for a Hermitian field with `‖Y(l)‖ ≤ u` in operator norm on every link and a background
of any flux, the derivative of `∑_p re tr (R₄ W_p)` in the direction `z` at the link `b` is at
most `(64/3) (d - 1) u³ e^{4u} ‖z‖₁`, independently of `n`. -/
theorem abs_deriv_reTrace_quarticRemainder_single_le [Fintype X] [DecidableEq X] [Fintype ι]
    {Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)} {u : ℝ}
    (hY : ∀ l, ‖(Y l : Matrix n n ℂ)‖ ≤ u) (b : LatticeLink X ι) (z : selfAdjoint (Matrix n n ℂ)) :
    |deriv (fun t : ℝ ↦ ∑ p, reTrace n ((((backgroundGenerators e W
        (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
          (squareWord p)).map exp).prod - List.expProdTaylor 4 (backgroundGenerators e W
            (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
              (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) 0| ≤
      (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * u ^ 3 * Real.exp (4 * u) *
        Matrix.traceNorm (z : Matrix n n ℂ) :=
  abs_deriv_quarticRemainder_single_le_seminorm e W (ν := Matrix.traceNormSeminorm)
    Matrix.continuous_traceNormSeminorm Matrix.traceNorm_mul_le_norm_mul
    Matrix.traceNorm_mul_le_mul_norm
    (reTrace n) Matrix.abs_re_trace_le_traceNorm hY b z

/-- **The gradient bound of the cubic `U(n)` Wilson term times the background defect, with the
trace norm on the direction** (rs33 §10 in the trace normalization; the `W_p - I` part of the
cubic term in the proof of T. Bałaban, CMP 102 (1985), 277, Proposition 4):
`|d/dt ∑_{p ∈ P} re tr ((T₄ - T₃)(z_p(Y + t h)) (W_p - 1))|₀|
  ≤ ∑_p ‖W_p - 1‖ (∑_{l ∈ ∂p} ‖h l‖₁) m_p(Y)²/2`, independently of `n`. -/
theorem abs_deriv_reTrace_cubicTerm_mul_sub_one_le (P : Finset (LatticePlaquette X ι))
    (Y h : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) :
    |deriv (fun t : ℝ ↦ ∑ p ∈ P, reTrace n ((List.expProdTaylor 4
        (backgroundGenerators e W (Y + t • h) p.site (squareWord p)) - List.expProdTaylor 3
          (backgroundGenerators e W (Y + t • h) p.site (squareWord p))) *
        (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) 0| ≤
      ∑ p ∈ P, ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ *
        ((pathLinks e p.site (squareWord p)).map fun l ↦
          Matrix.traceNorm (h l : Matrix n n ℂ)).sum *
          pathMass e Y p.site (squareWord p) ^ 2 / 2 :=
  abs_deriv_cubicTerm_mul_sub_one_le_seminorm e W (ν := Matrix.traceNormSeminorm)
    Matrix.continuous_traceNormSeminorm Matrix.traceNorm_mul_le_norm_mul
    Matrix.traceNorm_mul_le_mul_norm (reTrace n) Matrix.abs_re_trace_le_traceNorm P Y h

/-- **The derivative of the cubic `U(n)` Wilson term times the background defect at one link,
with the trace norm on the direction** (rs33 §10, the per-link unprojected bound
`16 (d - 1) ε r² s⁻³` in lattice units and the trace normalization, directional form): for a
Hermitian field with `‖Y(l)‖ ≤ u` in operator norm and `‖W_p - 1‖ ≤ δ` on every plaquette, the
derivative in the direction `z` at the link `b` is at most `16 (d - 1) δ u² ‖z‖₁`, independently
of `n`. -/
theorem abs_deriv_reTrace_cubicTerm_mul_sub_one_single_le [Fintype X] [DecidableEq X]
    [Fintype ι] {Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)} {u δ : ℝ}
    (hY : ∀ l, ‖(Y l : Matrix n n ℂ)‖ ≤ u)
    (hW : ∀ p, ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ)
    (b : LatticeLink X ι) (z : selfAdjoint (Matrix n n ℂ)) :
    |deriv (fun t : ℝ ↦ ∑ p, reTrace n ((List.expProdTaylor 4 (backgroundGenerators e W
        (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
          (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
            (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
              (squareWord p))) *
        (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) 0| ≤
      16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * u ^ 2 * Matrix.traceNorm (z : Matrix n n ℂ) :=
  abs_deriv_cubicTerm_mul_sub_one_single_le_seminorm e W (ν := Matrix.traceNormSeminorm)
    Matrix.continuous_traceNormSeminorm Matrix.traceNorm_mul_le_norm_mul
    Matrix.traceNorm_mul_le_mul_norm (reTrace n) Matrix.abs_re_trace_le_traceNorm hY hW b z

/-- **The gradient of the quartic remainder of the `U(n)` Wilson action at one link** (rs33 §10
(N4), the gradient in the trace pairing): on a finite lattice, for a Hermitian field `Y`, a
background of any flux and a link `b`, a unique Hermitian `G` has `re tr (G z)` equal to the
derivative of `∑_p re tr (R₄ W_p)` in the direction `z` at `b`, for every Hermitian `z`. -/
theorem existsUnique_re_trace_mul_eq_deriv_quarticRemainder [Fintype X] [DecidableEq X]
    [Fintype ι] (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) (b : LatticeLink X ι) :
    ∃! G : selfAdjoint (Matrix n n ℂ), ∀ z : selfAdjoint (Matrix n n ℂ),
      ((G : Matrix n n ℂ) * z).trace.re =
        deriv (fun t : ℝ ↦ ∑ p, reTrace n ((((backgroundGenerators e W
        (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
          (squareWord p)).map exp).prod - List.expProdTaylor 4 (backgroundGenerators e W
            (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
              (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) 0 := by
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_deriv_sum_backgroundGenerators e W Finset.univ
    (fun p X ↦ reTrace n (((X.map exp).prod - List.expProdTaylor 4 X) *
      ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ)))
    (fun p M hM ↦ (reTrace n).differentiable.comp
      ((List.differentiable_prod_exp_sub_expProdTaylor_family 4 hM).mul_const _)) Y
  obtain ⟨G, hG, hu⟩ := Matrix.existsUnique_re_trace_mul_eq
    (ℓ ∘ₗ LinearMap.single ℝ (fun _ ↦ selfAdjoint (Matrix n n ℂ)) b)
  exact ⟨G, fun z ↦ (hG z).trans (hℓ _), fun G' hG' ↦ hu G' fun z ↦ (hG' z).trans (hℓ _).symm⟩

/-- **The gradient bound of the quartic remainder of the `U(n)` Wilson action at one link**
(rs33 §10 (N4)–(N5) in the trace normalization): if `G` is the gradient at `b` in the trace
pairing (`existsUnique_re_trace_mul_eq_deriv_quarticRemainder`) and `‖Y(l)‖ ≤ u` in operator
norm on every link, then `‖G‖ ≤ (64/3) (d - 1) u³ e^{4u}`, and its traceless part, the gradient
in `su(n)`, has `‖G - (re tr G / n) 1‖ ≤ (128/3) (d - 1) u³ e^{4u}`, independently of `n`. -/
theorem norm_le_of_re_trace_mul_eq_deriv_quarticRemainder [Fintype X] [DecidableEq X]
    [Fintype ι] {Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)} {u : ℝ}
    (hY : ∀ l, ‖(Y l : Matrix n n ℂ)‖ ≤ u) (b : LatticeLink X ι)
    {G : selfAdjoint (Matrix n n ℂ)} (hG : ∀ z : selfAdjoint (Matrix n n ℂ),
      ((G : Matrix n n ℂ) * z).trace.re =
        deriv (fun t : ℝ ↦ ∑ p, reTrace n ((((backgroundGenerators e W
        (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
          (squareWord p)).map exp).prod - List.expProdTaylor 4 (backgroundGenerators e W
            (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
              (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) 0) :
    ‖(G : Matrix n n ℂ)‖ ≤ (64 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * u ^ 3 * Real.exp (4 * u) ∧
      ‖(G : Matrix n n ℂ) - ((G : Matrix n n ℂ).trace.re / Fintype.card n) • 1‖ ≤
        (128 / 3) * ((Fintype.card ι - 1 : ℕ) : ℝ) * u ^ 3 * Real.exp (4 * u) := by
  have hu : 0 ≤ u := (norm_nonneg _).trans (hY b)
  have h := Matrix.norm_le_of_forall_re_trace_mul_eq hG (by positivity)
    fun z ↦ abs_deriv_reTrace_quarticRemainder_single_le e W hY b z
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-- **The gradient of the cubic `U(n)` Wilson term times the background defect at one link**
(rs33 §10, the gradient in the trace pairing): on a finite lattice, for a Hermitian field `Y`, a
background of any flux and a link `b`, a unique Hermitian `G` has `re tr (G z)` equal to the
derivative of `∑_p re tr ((T₄ - T₃)(z_p) (W_p - 1))` in the direction `z` at `b`. -/
theorem existsUnique_re_trace_mul_eq_deriv_cubicTerm_mul_sub_one [Fintype X] [DecidableEq X]
    [Fintype ι] (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) (b : LatticeLink X ι) :
    ∃! G : selfAdjoint (Matrix n n ℂ), ∀ z : selfAdjoint (Matrix n n ℂ),
      ((G : Matrix n n ℂ) * z).trace.re =
        deriv (fun t : ℝ ↦ ∑ p, reTrace n ((List.expProdTaylor 4 (backgroundGenerators e W
        (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
          (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
            (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
              (squareWord p))) *
        (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) 0 := by
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_deriv_sum_backgroundGenerators e W Finset.univ
    (fun p X ↦ reTrace n ((List.expProdTaylor 4 X - List.expProdTaylor 3 X) *
      (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1)))
    (fun p M hM ↦ (reTrace n).differentiable.comp
      (((List.differentiable_expProdTaylor_family 4 hM).sub
        (List.differentiable_expProdTaylor_family 3 hM)).mul_const _)) Y
  obtain ⟨G, hG, hu⟩ := Matrix.existsUnique_re_trace_mul_eq
    (ℓ ∘ₗ LinearMap.single ℝ (fun _ ↦ selfAdjoint (Matrix n n ℂ)) b)
  exact ⟨G, fun z ↦ (hG z).trans (hℓ _), fun G' hG' ↦ hu G' fun z ↦ (hG' z).trans (hℓ _).symm⟩

/-- **The gradient of the cubic `U(n)` Wilson term at one link, background holonomy kept**
(rs70 §10 (5), the gradient in the trace pairing): on any lattice, for a finite set `P` of
plaquettes, a Hermitian field `Y`, a background of any flux and a link `b`, a unique Hermitian `G`
has `re tr (G z)` equal to the derivative of `∑_{p ∈ P} re tr ((T₄ - T₃)(z_p) W_p)` in the
direction `z` at `b`, for every Hermitian `z` (`T₄ - T₃`: the cubic part of the expansion of the
product of the exponentials of the background generators). -/
theorem existsUnique_re_trace_mul_eq_deriv_cubicTerm [DecidableEq X]
    (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) (b : LatticeLink X ι) :
    ∃! G : selfAdjoint (Matrix n n ℂ), ∀ z : selfAdjoint (Matrix n n ℂ),
      ((G : Matrix n n ℂ) * z).trace.re =
        deriv (fun t : ℝ ↦ ∑ p ∈ P, reTrace n ((List.expProdTaylor 4 (backgroundGenerators e W
        (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
          (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
            (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
              (squareWord p))) *
        ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ))) 0 := by
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_deriv_sum_backgroundGenerators e W P
    (fun p X ↦ reTrace n ((List.expProdTaylor 4 X - List.expProdTaylor 3 X) *
      ((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ)))
    (fun p M hM ↦ (reTrace n).differentiable.comp
      (((List.differentiable_expProdTaylor_family 4 hM).sub
        (List.differentiable_expProdTaylor_family 3 hM)).mul_const _)) Y
  obtain ⟨G, hG, hu⟩ := Matrix.existsUnique_re_trace_mul_eq
    (ℓ ∘ₗ LinearMap.single ℝ (fun _ ↦ selfAdjoint (Matrix n n ℂ)) b)
  exact ⟨G, fun z ↦ (hG z).trans (hℓ _), fun G' hG' ↦ hu G' fun z ↦ (hG' z).trans (hℓ _).symm⟩

/-- **The gradient bound of the cubic `U(n)` Wilson term times the background defect at one
link** (rs33 §10 in the trace normalization, the per-link bound `16 (d - 1) ε r² s⁻³` and its
traceless form `32 (d - 1) ε r² s⁻³` in lattice units): if `G` is the gradient at `b`
(`existsUnique_re_trace_mul_eq_deriv_cubicTerm_mul_sub_one`), `‖Y(l)‖ ≤ u` and
`‖W_p - 1‖ ≤ δ`, then `‖G‖ ≤ 16 (d - 1) δ u²` and `‖G - (re tr G / n) 1‖ ≤ 32 (d - 1) δ u²`,
independently of `n`. -/
theorem norm_le_of_re_trace_mul_eq_deriv_cubicTerm_mul_sub_one [Fintype X] [DecidableEq X]
    [Fintype ι] {Y : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)} {u δ : ℝ}
    (hY : ∀ l, ‖(Y l : Matrix n n ℂ)‖ ≤ u)
    (hW : ∀ p, ‖((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ)
    (b : LatticeLink X ι) {G : selfAdjoint (Matrix n n ℂ)}
    (hG : ∀ z : selfAdjoint (Matrix n n ℂ), ((G : Matrix n n ℂ) * z).trace.re =
        deriv (fun t : ℝ ↦ ∑ p, reTrace n ((List.expProdTaylor 4 (backgroundGenerators e W
        (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
          (squareWord p)) - List.expProdTaylor 3 (backgroundGenerators e W
            (Y + t • (Pi.single b z : LatticeLink X ι → selfAdjoint (Matrix n n ℂ))) p.site
              (squareWord p))) *
        (((plaquetteHolonomy e W p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1))) 0) :
    ‖(G : Matrix n n ℂ)‖ ≤ 16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * u ^ 2 ∧
      ‖(G : Matrix n n ℂ) - ((G : Matrix n n ℂ).trace.re / Fintype.card n) • 1‖ ≤
        32 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * u ^ 2 := by
  have hC : 0 ≤ 16 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * u ^ 2 := by
    rcases Nat.lt_or_ge 1 (Fintype.card ι) with h1 | h1
    · obtain ⟨μ, ν, hμν⟩ := Fintype.exists_pair_of_one_lt_card h1
      have hδ : 0 ≤ δ := by
        rcases lt_or_gt_of_ne hμν with h | h
        · exact (norm_nonneg _).trans (hW ⟨b.site, μ, ν, h⟩)
        · exact (norm_nonneg _).trans (hW ⟨b.site, ν, μ, h⟩)
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hδ)
        (sq_nonneg u)
    · rw [Nat.sub_eq_zero_of_le h1, Nat.cast_zero, mul_zero, zero_mul, zero_mul]
  have h := Matrix.norm_le_of_forall_re_trace_mul_eq hG hC
    fun z ↦ abs_deriv_reTrace_cubicTerm_mul_sub_one_single_le e W hY hW b z
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

end Matrix

end LatticeGauge
