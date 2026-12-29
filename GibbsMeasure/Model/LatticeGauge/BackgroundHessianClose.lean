/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Local
public import GibbsMeasure.Model.LatticeGauge.CornerBox
public import GibbsMeasure.Model.LatticeGauge.CovariantCurlNorm
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.TraceNorm
public import GibbsMeasure.Mathlib.Analysis.SpecialFunctions.Exponential.ListProdInverse

/-!
# The Hessian at a background: the covariant decomposition and the flat comparison

For a background `W` whose links are within `δ` of `1` and a self-adjoint field `Y`, the Hessian
of the plaquette action at `W` (`backgroundHessian`) differs from the flat one by at most
`‖τ‖ (16 δ (2 + 8 δ) + 4 δ) ∑_p σ_p²`, `σ_p = ∑_{l ∈ ∂p} ‖Y(l)‖` (`pathMass`)
(`abs_backgroundHessian_sub_le`). This is the plaquette part of the `ℓ²` closeness of the
quadratic exponent at `W` to the flat one, the hypothesis `‖Δ_W - Δ_1‖ ≤ C δ` of the transported
coercivity (research note RS10 (6.12), `mul_norm_sq_le_inner_of_mem_ker_of_perturb`): with at most
`m` occurrences of every link on the boundaries of the plaquettes, `∑_p σ_p² ≤ 4 m ∑_l ‖Y(l)‖²`
(`sum_pathMass_sq_le`, for any link weight `sum_sq_sum_map_pathLinks_le`), with no dependence on
the volume. On any finite lattice every link occurs exactly `2 (d - 1)` times
(`sum_count_pathLinks_squareWord`), and two links share `8 (d - 1)` incidences summed over the
second (`sum_sum_count_mul_count_pathLinks_squareWord`); on the torus `(ℤ/M)^ι` the cruder
`m = 4 d² (d + 1)`
(`sum_count_pathLinks_le`) gives
`|H_W(Y) - H_1(Y)| ≤ ‖τ‖ (16 δ (2 + 8 δ) + 4 δ) 16 d² (d + 1) ∑_l ‖Y(l)‖²`
(`abs_backgroundHessian_sub_le_sum_sq`).

Global link closeness forces zero flux (the plaquette angles are coboundaries of small link
angles): the two statements above are the **zero-flux sector**.

**The covariant decomposition, at any flux** (T. Bałaban, CMP 99 (1985), 389, (3.10),
`Δ(U) = D_U⋆ D_U + Δ′(U)`; research note RS17 §39, (39.5)–(39.6)): for a trace `τ`,
`|H_W(Y) - ∑_p τ (C_p²)| ≤ 2 ‖τ‖ ∑_p ‖W_p - 1‖ σ_p²`, `C_p` the covariant curl `covariantCurlC`
(`abs_backgroundHessian_sub_sum_covariantCurlC_le`): only the plaquettes `W_p` enter, through
`f″(0) = (∑ zᵢ)² + ∑_{i<j} [zᵢ, zⱼ]` (`List.norm_expProdDeriv₂_sub_sum_mul_sum_le`) and the trace
cancellation of the commutators (`List.trace_expProdDeriv₂_sub_sum_mul_sum`). On the torus, with
every plaquette within `δ` of `1`, the error is at most `2 ‖τ‖ δ 16 d² (d + 1) ∑_l ‖Y(l)‖²`
(`abs_backgroundHessian_sub_sum_covariantCurlC_le_sum_sq`); the constant curvature torus fields
satisfy this hypothesis at nonzero flux
(`norm_plaquetteHolonomy_lineField_torusCurvatureField_sub_one_le`, `BackgroundHessianOperator`).
**In the trace seminorm** `‖y‖_τ = √(Re τ (y⋆ y))` (RS17 (39.6), representation-independent),
for a positive trace `τ : A →ₚ[ℂ] ℂ` and the Hessian taken for `Re τ`:
`|H_W(Y) - ∑_p Re τ (C_p²)| ≤ ∑_p ‖W_p - 1‖ (∑_{l ∈ ∂p} ‖Y(l)‖_τ)²`, coefficient one (research
note rs33 (3.5): the error is `-Re τ (f″(0) (W_p - 1))`, `List.norm_trace_expProdDeriv₂_mul_le`)
(`abs_backgroundHessian_sub_sum_covariantCurlC_le_traceNorm`, through the tracial Cauchy–Schwarz
inequality of the GNS seminorm, `Mathlib.Analysis.CStarAlgebra.TraceNorm`). With every plaquette
of `P` within `δ` of `1`, on any finite lattice, the **sharp nonflat defect** (rs33 (3.6)) is
`|H_W(Y) - ∑_{p ∈ P} Re τ (C_p²)| ≤ 8 (d - 1) δ ∑_l ‖Y(l)‖_τ²`
(`abs_backgroundHessian_sub_sum_covariantCurlC_le_traceNorm_sum_sq`).

**Not in this file.** The gauge-fixing part of the quadratic exponent and the real constraint
derivative `Q_W` of OBJ-POS (RS10 (6.11)); the norm here is `∑_l ‖Y(l)‖²` with the C⋆-norm of `A`,
which for `A = M_n(ℂ)` is at most the Hilbert–Schmidt `ℓ²` norm.

**Ingredients.**
* `List.norm_expProdDeriv₂_le` (`ListProdInverse.lean`), `List.norm_expProdDeriv₂_sub_le`: the
  second derivative at `0` of a product of exponentials is bounded by `σ²` and is Lipschitz,
  `‖f″(0) - f′″(0)‖ ≤ 2 (σ + σ′) ∑ ‖xᵢ - xᵢ′‖`.
* `forall₂_backgroundGenerators_sub_le`: the generators of the transport of `exp (i t Y) W` along
  a word of length `k` are within `2 k δ ‖z‖` of the flat generators `z` (conjugation by a unitary
  near `1`, `norm_unitaryConj_sub_le`).
* `norm_pathHolonomy_sub_one_le` (of `CornerBox.lean`): the transport of `W` along a word of
  length `k` is within `k δ` of `1`.
-/

@[expose] public section

open Complex NormedSpace
open scoped ComplexOrder

namespace List

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

omit [NormedAlgebra ℝ 𝔸] in
theorem sum_zipWith_norm_sub_nonneg (X X' : List 𝔸) :
    0 ≤ (zipWith (fun x x' ↦ ‖x - x'‖) X X').sum := by
  induction X generalizing X' with
  | nil => simp
  | cons x X ih =>
    cases X' with
    | nil => simp
    | cons x' X' => simpa using add_nonneg (norm_nonneg _) (ih X')

omit [NormedAlgebra ℝ 𝔸] in
/-- **The second derivative is the square of the sum up to commutators**: `f″(0) - (∑ xᵢ)²` is
`∑_{i<j} [xᵢ, xⱼ]`, of norm at most `σ² - ∑ ‖xᵢ‖²`, `σ = ∑ ‖xᵢ‖`. -/
theorem norm_expProdDeriv₂_sub_sum_mul_sum_le (X : List 𝔸) :
    ‖expProdDeriv₂ X - X.sum * X.sum‖ ≤
      (X.map (‖·‖)).sum ^ 2 - (X.map fun x ↦ ‖x‖ ^ 2).sum := by
  induction X with
  | nil => simp [expProdDeriv₂]
  | cons x X ih =>
    have hS := norm_sum_le_sum_map_norm X
    have e : expProdDeriv₂ (x :: X) - (x :: X).sum * (x :: X).sum =
        (x * X.sum - X.sum * x) + (expProdDeriv₂ X - X.sum * X.sum) := by
      simp only [expProdDeriv₂, sum_cons]
      noncomm_ring
    rw [e]
    simp only [map_cons, sum_cons]
    calc ‖x * X.sum - X.sum * x + (expProdDeriv₂ X - X.sum * X.sum)‖
        ≤ ‖x‖ * ‖X.sum‖ + ‖X.sum‖ * ‖x‖ + ((X.map (‖·‖)).sum ^ 2 -
          (X.map fun x ↦ ‖x‖ ^ 2).sum) :=
          (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) ih)
      _ ≤ ‖x‖ * (X.map (‖·‖)).sum + (X.map (‖·‖)).sum * ‖x‖ + ((X.map (‖·‖)).sum ^ 2 -
          (X.map fun x ↦ ‖x‖ ^ 2).sum) := by gcongr
      _ = (‖x‖ + (X.map (‖·‖)).sum) ^ 2 - (‖x‖ ^ 2 + (X.map fun x ↦ ‖x‖ ^ 2).sum) := by ring

/-- **A trace annihilates the commutator part**: `τ (f″(0) - (∑ xᵢ)²) = 0` for
`τ (a b) = τ (b a)`. -/
theorem trace_expProdDeriv₂_sub_sum_mul_sum (τ : 𝔸 →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (X : List 𝔸) : τ (expProdDeriv₂ X - X.sum * X.sum) = 0 := by
  induction X with
  | nil => simp [expProdDeriv₂]
  | cons x X ih =>
    have e : expProdDeriv₂ (x :: X) - (x :: X).sum * (x :: X).sum =
        (x * X.sum - X.sum * x) + (expProdDeriv₂ X - X.sum * X.sum) := by
      simp only [expProdDeriv₂, sum_cons]
      noncomm_ring
    rw [e, map_add, ih, map_sub, hτ x, sub_self, add_zero]

omit [NormedAlgebra ℝ 𝔸] in
/-- **The second derivative of a product of exponentials at `0` is Lipschitz**: for lists of the
same length, `‖f″(0) - f′″(0)‖ ≤ 2 (σ + σ′) ∑ ‖xᵢ - xᵢ′‖`. -/
theorem norm_expProdDeriv₂_sub_le {X X' : List 𝔸} (h : X.length = X'.length) :
    ‖expProdDeriv₂ X - expProdDeriv₂ X'‖ ≤
      2 * ((X.map (‖·‖)).sum + (X'.map (‖·‖)).sum) *
        (zipWith (fun x x' ↦ ‖x - x'‖) X X').sum := by
  induction X generalizing X' with
  | nil =>
    obtain rfl : X' = [] := length_eq_zero_iff.1 h.symm
    simp [expProdDeriv₂]
  | cons x X ih =>
    obtain _ | ⟨x', X'⟩ := X'
    · simp at h
    have hl : X.length = X'.length := by simpa using h
    have ih' := ih hl
    have hS := norm_sum_le_sum_map_norm X
    have hS' := norm_sum_le_sum_map_norm X'
    have hσ : 0 ≤ (X.map (‖·‖)).sum := sum_nonneg fun a ha ↦ by
      obtain ⟨b, -, rfl⟩ := mem_map.1 ha
      exact norm_nonneg b
    have hσ' : 0 ≤ (X'.map (‖·‖)).sum := sum_nonneg fun a ha ↦ by
      obtain ⟨b, -, rfl⟩ := mem_map.1 ha
      exact norm_nonneg b
    have hδ := sum_zipWith_norm_sub_nonneg X X'
    have hSd : ‖X.sum - X'.sum‖ ≤ (zipWith (fun x x' ↦ ‖x - x'‖) X X').sum := by
      clear ih ih' hS hS' hσ hσ' hδ h
      induction X generalizing X' with
      | nil =>
        obtain rfl : X' = [] := length_eq_zero_iff.1 hl.symm
        simp
      | cons y Y ihY =>
        obtain _ | ⟨y', Y'⟩ := X'
        · simp at hl
        simp only [sum_cons, zipWith_cons_cons]
        calc ‖y + Y.sum - (y' + Y'.sum)‖ = ‖(y - y') + (Y.sum - Y'.sum)‖ := by
              congr 1; abel
          _ ≤ ‖y - y'‖ + ‖Y.sum - Y'.sum‖ := norm_add_le _ _
          _ ≤ _ := add_le_add le_rfl (ihY Y' (by simpa using hl))
    simp only [expProdDeriv₂, map_cons, sum_cons, zipWith_cons_cons]
    set σ := (X.map (‖·‖)).sum
    set σ' := (X'.map (‖·‖)).sum
    set δ := (zipWith (fun x x' ↦ ‖x - x'‖) X X').sum
    have e : x * x + (x * X.sum + x * X.sum) + expProdDeriv₂ X -
        (x' * x' + (x' * X'.sum + x' * X'.sum) + expProdDeriv₂ X') =
        ((x - x') * x + x' * (x - x')) + 2 • ((x - x') * X.sum + x' * (X.sum - X'.sum)) +
          (expProdDeriv₂ X - expProdDeriv₂ X') := by
      simp only [two_smul]
      noncomm_ring
    rw [e]
    have h1 : ‖(x - x') * x + x' * (x - x')‖ ≤ ‖x - x'‖ * (‖x‖ + ‖x'‖) := by
      refine (norm_add_le _ _).trans ?_
      calc ‖(x - x') * x‖ + ‖x' * (x - x')‖ ≤ ‖x - x'‖ * ‖x‖ + ‖x'‖ * ‖x - x'‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = ‖x - x'‖ * (‖x‖ + ‖x'‖) := by ring
    have h2 : ‖(2 : ℕ) • ((x - x') * X.sum + x' * (X.sum - X'.sum))‖ ≤
        2 * (‖x - x'‖ * σ + ‖x'‖ * δ) := by
      rw [two_smul]
      refine (norm_add_le _ _).trans ?_
      have : ‖(x - x') * X.sum + x' * (X.sum - X'.sum)‖ ≤ ‖x - x'‖ * σ + ‖x'‖ * δ :=
        (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans (by gcongr))
          ((norm_mul_le _ _).trans (by gcongr)))
      linarith
    have hx := norm_nonneg x
    have hx' := norm_nonneg x'
    have hxx := norm_nonneg (x - x')
    calc ‖(x - x') * x + x' * (x - x') + (2 : ℕ) • ((x - x') * X.sum + x' * (X.sum - X'.sum)) +
          (expProdDeriv₂ X - expProdDeriv₂ X')‖
        ≤ ‖x - x'‖ * (‖x‖ + ‖x'‖) + 2 * (‖x - x'‖ * σ + ‖x'‖ * δ) + 2 * (σ + σ') * δ :=
          (norm_add₃_le).trans (add_le_add_three h1 h2 ih')
      _ ≤ 2 * (‖x‖ + σ + (‖x'‖ + σ')) * (‖x - x'‖ + δ) := by nlinarith

end List

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-- **The mass of a field along a word**: `∑ ‖z‖` over the flat generators `± i Y(l)`. -/
noncomputable def pathMass [AddGroup X] (e : ι → X) (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) : ℝ :=
  ((flatGenerators e Y x w).map (‖·‖)).sum

theorem pathMass_nonneg [AddGroup X] (e : ι → X) (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) : 0 ≤ pathMass e Y x w :=
  List.sum_nonneg fun a ha ↦ by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact norm_nonneg b

/-- The mass of a field along a word is the sum of the norms of its values on the links. -/
theorem pathMass_eq [AddGroup X] (e : ι → X) (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) :
    pathMass e Y x w = ((pathLinks e x w).map fun l ↦ ‖(Y l : A)‖).sum := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    simp only [pathMass, flatGenerators, List.map_cons, List.sum_cons, pathLinks_cons] at ih ⊢
    rw [ih]
    congr 1
    obtain ⟨μ, _ | _⟩ := s <;> simp [stepLink, norm_smul]

theorem length_backgroundGenerators [AddGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (w : List (ι × Bool)) :
    (backgroundGenerators e W Y x w).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih => simp [backgroundGenerators, ih]

theorem length_flatGenerators [AddGroup X] (e : ι → X) (Y : LatticeLink X ι → selfAdjoint A)
    (x : X) (w : List (ι × Bool)) : (flatGenerators e Y x w).length = w.length := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih => simp [flatGenerators, ih]

/-- A step transport of a background within `δ` of `1` is within `δ` of `1`. -/
theorem norm_stepTransport_sub_one_le [AddGroup X] (e : ι → X) {W : LatticeLink X ι → unitary A}
    {δ : ℝ} (hW : ∀ l, ‖(W l : A) - 1‖ ≤ δ) (x : X) (s : ι × Bool) :
    ‖((stepTransport e W x s : unitary A) : A) - 1‖ ≤ δ := by
  obtain ⟨μ, _ | _⟩ := s
  · simp only [stepTransport, Bool.false_eq_true, ↓reduceIte]
    rw [← Unitary.star_eq_inv, Unitary.coe_star, ← star_one A, ← star_sub, norm_star]
    exact hW _
  · simpa [stepTransport] using hW _

/-- **The generators at a background are close to the flat ones**: along a word of length `k`,
each generator `z_W` of the transport of `exp (i t Y) W` is within `2 k δ ‖z‖` of the flat
generator `z`. -/
theorem forall₂_backgroundGenerators_sub_le [AddGroup X] (e : ι → X)
    {W : LatticeLink X ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ) (hW : ∀ l, ‖(W l : A) - 1‖ ≤ δ)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (w : List (ι × Bool)) :
    List.Forall₂ (fun z z' ↦ ‖z - z'‖ ≤ 2 * w.length * δ * ‖z'‖)
      (backgroundGenerators e W Y x w) (flatGenerators e Y x w) := by
  induction w generalizing x with
  | nil => exact List.Forall₂.nil
  | cons s w ih =>
    rw [backgroundGenerators, flatGenerators]
    refine List.Forall₂.cons ?_ ?_
    · -- the generator of the first step
      obtain ⟨μ, _ | _⟩ := s
      · have hu : ‖(((W ⟨x - e μ, μ⟩)⁻¹ : unitary A) : A) - 1‖ ≤ δ := by
          rw [← Unitary.star_eq_inv, Unitary.coe_star, ← star_one A, ← star_sub, norm_star]
          exact hW _
        have h := norm_unitaryConj_sub_le (W ⟨x - e μ, μ⟩)⁻¹
          (I • ((Y ⟨x - e μ, μ⟩ : selfAdjoint A) : A))
        have hc : unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ (I • ((Y ⟨x - e μ, μ⟩ : selfAdjoint A) : A)) =
            I • unitaryConj (W ⟨x - e μ, μ⟩)⁻¹ ((Y ⟨x - e μ, μ⟩ : selfAdjoint A) : A) := by
          simp only [unitaryConj_apply, mul_smul_comm, smul_mul_assoc]
        rw [hc] at h
        simp only [stepTransportDeriv, Bool.false_eq_true, ↓reduceIte, smul_neg]
        rw [neg_sub_neg, norm_sub_rev, norm_neg]
        refine h.trans ?_
        have hn := norm_nonneg (I • ((Y ⟨x - e μ, μ⟩ : selfAdjoint A) : A))
        have hl : (1 : ℝ) ≤ ((μ, false) :: w).length := by simp
        calc 2 * ‖(((W ⟨x - e μ, μ⟩)⁻¹ : unitary A) : A) - 1‖ *
              ‖I • ((Y ⟨x - e μ, μ⟩ : selfAdjoint A) : A)‖
            ≤ 2 * δ * ‖I • ((Y ⟨x - e μ, μ⟩ : selfAdjoint A) : A)‖ := by gcongr
          _ ≤ 2 * ((μ, false) :: w).length * δ *
                ‖I • ((Y ⟨x - e μ, μ⟩ : selfAdjoint A) : A)‖ := by
              nlinarith [mul_le_mul_of_nonneg_right hl (mul_nonneg hδ hn)]
      · simp only [stepTransportDeriv, ↓reduceIte, sub_self, norm_zero]
        exact mul_nonneg (mul_nonneg (by positivity) hδ) (norm_nonneg _)
    · -- the remaining generators, conjugated by the first step
      set u : unitary A := stepTransport e W x s
      have hu := norm_stepTransport_sub_one_le e hW x s
      have ih' := ih (stepTarget e x s)
      rw [List.forall₂_map_left_iff]
      refine ih'.imp fun z z' hz ↦ ?_
      have h₁ : ‖unitaryConj u z - z'‖ ≤ ‖unitaryConj u (z - z')‖ + ‖unitaryConj u z' - z'‖ := by
        rw [map_sub]
        calc ‖unitaryConj u z - z'‖ = ‖(unitaryConj u z - unitaryConj u z') +
              (unitaryConj u z' - z')‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      rw [norm_unitaryConj_apply] at h₁
      have h₂ := norm_unitaryConj_sub_le u z'
      have hz' := norm_nonneg z'
      simp only [List.length_cons, Nat.cast_succ]
      calc ‖unitaryConj u z - z'‖ ≤ 2 * w.length * δ * ‖z'‖ + 2 * ‖(u : A) - 1‖ * ‖z'‖ :=
            h₁.trans (add_le_add hz h₂)
        _ ≤ 2 * w.length * δ * ‖z'‖ + 2 * δ * ‖z'‖ := by gcongr
        _ = 2 * (w.length + 1) * δ * ‖z'‖ := by ring

/-- From a relative bound on the entries to bounds on the masses and on the differences. -/
theorem List.sum_norm_le_of_forall₂ {𝔸 : Type*} [NormedAddCommGroup 𝔸] {ε : ℝ} {Z Z' : List 𝔸}
    (h : List.Forall₂ (fun z z' ↦ ‖z - z'‖ ≤ ε * ‖z'‖) Z Z') :
    (Z.map (‖·‖)).sum ≤ (1 + ε) * (Z'.map (‖·‖)).sum ∧
      (List.zipWith (fun z z' ↦ ‖z - z'‖) Z Z').sum ≤ ε * (Z'.map (‖·‖)).sum := by
  induction h with
  | nil => simp
  | @cons z z' Z Z' hz _ ih =>
    simp only [List.map_cons, List.sum_cons, List.zipWith_cons_cons]
    have hzz : ‖z‖ ≤ (1 + ε) * ‖z'‖ := by
      calc ‖z‖ = ‖(z - z') + z'‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - z'‖ + ‖z'‖ := norm_add_le _ _
        _ ≤ ε * ‖z'‖ + ‖z'‖ := add_le_add hz le_rfl
        _ = (1 + ε) * ‖z'‖ := by ring
    exact ⟨by nlinarith [ih.1], by nlinarith [ih.2]⟩

variable [AddCommGroup X] [LinearOrder ι] (e : ι → X)

/-- **The Hessian at a background is close to the flat one**: for a background with links within
`δ` of `1`, `|H_W(Y) - H_1(Y)| ≤ ‖τ‖ (16 δ (2 + 8 δ) + 4 δ) ∑_p σ_p²`, `σ_p` the mass of `Y` on
the boundary of `p` (`pathMass`). -/
theorem abs_backgroundHessian_sub_le {W : LatticeLink X ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ l, ‖(W l : A) - 1‖ ≤ δ) (τ : A →L[ℝ] ℝ) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint A) :
    |backgroundHessian e W τ P Y - backgroundHessian e 1 τ P Y| ≤
      ‖τ‖ * (16 * δ * (2 + 8 * δ) + 4 * δ) *
        ∑ p ∈ P, pathMass e Y p.site (squareWord p) ^ 2 := by
  rw [backgroundHessian_eq, backgroundHessian_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  set Z := backgroundGenerators e W Y p.site (squareWord p)
  set Z' := backgroundGenerators e 1 Y p.site (squareWord p)
  set σ := pathMass e Y p.site (squareWord p)
  have hZ' : Z' = flatGenerators e Y p.site (squareWord p) := by
    simp only [Z', backgroundGenerators_one]
  have hσ0 : 0 ≤ σ := pathMass_nonneg e Y _ _
  have hlen : (squareWord p).length = 4 := rfl
  have h4 : List.Forall₂ (fun z z' ↦ ‖z - z'‖ ≤ 2 * ((4 : ℕ) : ℝ) * δ * ‖z'‖) Z Z' := by
    rw [hZ']
    have := forall₂_backgroundGenerators_sub_le e hδ hW Y p.site (squareWord p)
    rwa [hlen] at this
  obtain ⟨hm, hd⟩ := List.sum_norm_le_of_forall₂ h4
  have hσ : (Z'.map (‖·‖)).sum = σ := by rw [hZ']; rfl
  rw [hσ] at hm hd
  simp only [Nat.cast_ofNat] at hm hd
  have hlZ : Z.length = Z'.length := by
    rw [length_backgroundGenerators, length_backgroundGenerators]
  have hE := List.norm_expProdDeriv₂_sub_le hlZ
  rw [hσ] at hE
  have hE' := List.norm_expProdDeriv₂_le Z'
  rw [hσ] at hE'
  have hWp : ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ 4 * δ := by
    have h := norm_pathHolonomy_sub_one_le (e := e) (U := W) (x := p.site) (w := squareWord p)
      fun l _ ↦ hW l
    rw [hlen] at h
    rw [plaquetteHolonomy, squareHolonomy_eq_pathHolonomy]
    exact_mod_cast h
  have h1p : ((plaquetteHolonomy e (1 : LatticeLink X ι → unitary A) p : unitary A) : A) = 1 := by
    simp [plaquetteHolonomy, squareHolonomy]
  rw [h1p, mul_one]
  set Wp := ((plaquetteHolonomy e W p : unitary A) : A)
  have e₁ : -τ (List.expProdDeriv₂ Z * Wp) - -τ (List.expProdDeriv₂ Z') =
      -τ ((List.expProdDeriv₂ Z - List.expProdDeriv₂ Z') * Wp +
        List.expProdDeriv₂ Z' * (Wp - 1)) := by
    rw [neg_sub_neg, ← map_sub, ← map_neg]
    congr 1
    noncomm_ring
  rw [e₁, abs_neg]
  have hτ : |τ ((List.expProdDeriv₂ Z - List.expProdDeriv₂ Z') * Wp +
      List.expProdDeriv₂ Z' * (Wp - 1))| ≤ ‖τ‖ *
        (‖List.expProdDeriv₂ Z - List.expProdDeriv₂ Z'‖ + ‖List.expProdDeriv₂ Z'‖ * ‖Wp - 1‖) := by
    rw [← Real.norm_eq_abs]
    refine (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
    simp only [Wp]
    rw [CStarRing.norm_mul_coe_unitary]
  have hsum : (Z.map (‖·‖)).sum + σ ≤ (2 + 8 * δ) * σ := by linarith
  have hδs := List.sum_zipWith_norm_sub_nonneg Z Z'
  have hZs : 0 ≤ (Z.map (‖·‖)).sum := List.sum_nonneg fun a ha ↦ by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact norm_nonneg b
  have hbound : ‖List.expProdDeriv₂ Z - List.expProdDeriv₂ Z'‖ +
      ‖List.expProdDeriv₂ Z'‖ * ‖Wp - 1‖ ≤ (16 * δ * (2 + 8 * δ) + 4 * δ) * σ ^ 2 := by
    calc ‖List.expProdDeriv₂ Z - List.expProdDeriv₂ Z'‖ + ‖List.expProdDeriv₂ Z'‖ * ‖Wp - 1‖
        ≤ 2 * ((2 + 8 * δ) * σ) * (2 * 4 * δ * σ) + σ ^ 2 * (4 * δ) := by
          refine add_le_add (hE.trans ?_) (mul_le_mul hE' hWp (norm_nonneg _) (sq_nonneg _))
          gcongr
      _ = (16 * δ * (2 + 8 * δ) + 4 * δ) * σ ^ 2 := by ring
  calc |τ ((List.expProdDeriv₂ Z - List.expProdDeriv₂ Z') * Wp +
        List.expProdDeriv₂ Z' * (Wp - 1))|
      ≤ ‖τ‖ * (‖List.expProdDeriv₂ Z - List.expProdDeriv₂ Z'‖ +
          ‖List.expProdDeriv₂ Z'‖ * ‖Wp - 1‖) := hτ
    _ ≤ ‖τ‖ * ((16 * δ * (2 + 8 * δ) + 4 * δ) * σ ^ 2) :=
        mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = ‖τ‖ * (16 * δ * (2 + 8 * δ) + 4 * δ) * σ ^ 2 := by ring

/-- **From plaquette masses to the `ℓ²` norm, for any link weight**: if every link occurs at most
`m` times on the boundaries of the plaquettes of `P`, then
`∑_p (∑_{l ∈ ∂p} g l)² ≤ 4 m ∑_l g l²`. -/
theorem sum_sq_sum_map_pathLinks_le [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
    (P : Finset (LatticePlaquette X ι)) (g : LatticeLink X ι → ℝ) {m : ℕ}
    (hm : ∀ l, ∑ p ∈ P, (pathLinks e p.site (squareWord p)).count l ≤ m) :
    ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).map g).sum ^ 2 ≤ 4 * m * ∑ l, g l ^ 2 := by
  have hcount (L : List (LatticeLink X ι)) :
      (L.map fun l ↦ g l ^ 2).sum = ∑ l, (L.count l : ℝ) * g l ^ 2 := by
    rw [Finset.sum_list_map_count]
    refine Finset.sum_subset (Finset.subset_univ _) (fun l _ hl ↦ ?_) |>.trans ?_
    · rw [List.count_eq_zero_of_not_mem (by simpa using hl), zero_smul]
    · exact Finset.sum_congr rfl fun l _ ↦ by rw [nsmul_eq_mul]
  have hp : ∀ p : LatticePlaquette X ι, ((pathLinks e p.site (squareWord p)).map g).sum ^ 2 ≤
      4 * ((pathLinks e p.site (squareWord p)).map fun l ↦ g l ^ 2).sum := fun p ↦ by
    simp only [squareWord, pathLinks_cons, pathLinks_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    set a := g (stepLink e p.site (p.dir1, true))
    set b := g (stepLink e (stepTarget e p.site (p.dir1, true)) (p.dir2, true))
    set c := g (stepLink e (stepTarget e (stepTarget e p.site (p.dir1, true)) (p.dir2, true))
      (p.dir1, false))
    set d := g (stepLink e (stepTarget e (stepTarget e (stepTarget e p.site (p.dir1, true))
      (p.dir2, true)) (p.dir1, false)) (p.dir2, false))
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d)]
  calc ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).map g).sum ^ 2
      ≤ ∑ p ∈ P, 4 * ((pathLinks e p.site (squareWord p)).map fun l ↦ g l ^ 2).sum :=
        Finset.sum_le_sum fun p _ ↦ hp p
    _ = 4 * ∑ l, (∑ p ∈ P, ((pathLinks e p.site (squareWord p)).count l : ℝ)) * g l ^ 2 := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [hcount, Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ 4 * ∑ l, (m : ℝ) * g l ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by norm_num)
        exact_mod_cast hm l
    _ = 4 * m * ∑ l, g l ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

/-- **From plaquette masses to the `ℓ²` norm**: if every link occurs at most `m` times on the
boundaries of the plaquettes of `P`, then `∑_p σ_p² ≤ 4 m ∑_l ‖Y(l)‖²`. -/
theorem sum_pathMass_sq_le [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
    (P : Finset (LatticePlaquette X ι)) (Y : LatticeLink X ι → selfAdjoint A) {m : ℕ}
    (hm : ∀ l, ∑ p ∈ P, (pathLinks e p.site (squareWord p)).count l ≤ m) :
    ∑ p ∈ P, pathMass e Y p.site (squareWord p) ^ 2 ≤ 4 * m * ∑ l, ‖(Y l : A)‖ ^ 2 := by
  simpa only [pathMass_eq] using sum_sq_sum_map_pathLinks_le e P (fun l ↦ ‖(Y l : A)‖) hm

/-- **Every link lies on exactly `2 (d - 1)` plaquette boundaries**, counted with multiplicity, on
any finite lattice (research note rs33 §3.3): for each `ν ≠ μ` the link `⟨y, μ⟩` is an edge of
the two plaquettes in the plane `{μ, ν}` based at `y` and at `y - e ν` (their first and third
edges if `μ < ν`, their fourth and second edges if `ν < μ`). -/
theorem sum_count_pathLinks_squareWord [Fintype X] [DecidableEq X] [Fintype ι]
    (l : LatticeLink X ι) :
    ∑ p : LatticePlaquette X ι, (pathLinks e p.site (squareWord p)).count l =
      2 * (Fintype.card ι - 1) := by
  obtain ⟨y, μ⟩ := l
  have hsite (ν : ι) (c : X) (g : X → X) (hg : ∀ x, g x = x + c) :
      ∑ x : X, (if (⟨g x, ν⟩ : LatticeLink X ι) = ⟨y, μ⟩ then 1 else 0 : ℕ) =
        if ν = μ then 1 else 0 := by
    have h (x : X) : ((⟨g x, ν⟩ : LatticeLink X ι) = ⟨y, μ⟩) ↔ (x = y - c ∧ ν = μ) := by
      rw [LatticeLink.mk.injEq, hg, eq_sub_iff_add_eq]
    simp_rw [h, ite_and]
    rw [Finset.sum_ite_eq' Finset.univ (y - c)]
    simp
  have hp (p : LatticePlaquette X ι) : (pathLinks e p.site (squareWord p)).count ⟨y, μ⟩ =
      (if (⟨p.site + e p.dir1 + e p.dir2 - e p.dir1 - e p.dir2, p.dir2⟩ : LatticeLink X ι) =
          ⟨y, μ⟩ then 1 else 0) +
        (if (⟨p.site + e p.dir1 + e p.dir2 - e p.dir1, p.dir1⟩ : LatticeLink X ι) = ⟨y, μ⟩
          then 1 else 0) +
        (if (⟨p.site + e p.dir1, p.dir2⟩ : LatticeLink X ι) = ⟨y, μ⟩ then 1 else 0) +
        (if (⟨p.site, p.dir1⟩ : LatticeLink X ι) = ⟨y, μ⟩ then 1 else 0) := by
    simp [squareWord, pathLinks_cons, stepLink, stepTarget, List.count_cons]
  have hdir : ∑ s : {q : ι × ι // q.1 < q.2},
      ((if s.1.2 = μ then 1 else 0) + (if s.1.1 = μ then 1 else 0) : ℕ) =
        Fintype.card ι - 1 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun q : ι × ι ↦ q.1 < q.2) (by simp)
      (fun q : ι × ι ↦ ((if q.2 = μ then 1 else 0) + (if q.1 = μ then 1 else 0) : ℕ)),
      Finset.sum_filter, Fintype.sum_prod_type]
    have h (a b : ι) : (if a < b then (if b = μ then 1 else 0) + (if a = μ then 1 else 0)
        else 0 : ℕ) = (if b = μ then if a < μ then 1 else 0 else 0) +
          (if a = μ then if μ < b then 1 else 0 else 0) := by
      by_cases ha : a = μ <;> by_cases hb : b = μ <;> simp_all
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (f := fun a b ↦ if a = μ then if μ < b then 1 else 0 else 0)]
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← Finset.sum_add_distrib]
    have h2 (ν : ι) : ((if ν < μ then 1 else 0) + (if μ < ν then 1 else 0) : ℕ) =
        if ν ≠ μ then 1 else 0 := by
      rcases lt_trichotomy ν μ with h | rfl | h
      · simp [h, h.ne, not_lt_of_gt h]
      · simp
      · simp [h, h.ne', not_lt_of_gt h]
    simp_rw [h2, Finset.sum_boole, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Nat.cast_id]
  have hsplit (F : LatticePlaquette X ι → ℕ) :
      ∑ p, F p = ∑ s : {q : ι × ι // q.1 < q.2}, ∑ x : X, F ⟨x, s.1.1, s.1.2, s.2⟩ := by
    rw [← Equiv.sum_comp LatticePlaquette.equivProd.symm, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  have e3 (s : {q : ι × ι // q.1 < q.2}) : ∑ x : X, (if (⟨x + e s.1.1 + e s.1.2 - e s.1.1 -
      e s.1.2, s.1.2⟩ : LatticeLink X ι) = ⟨y, μ⟩ then 1 else 0) = if s.1.2 = μ then 1 else 0 :=
    hsite _ 0 _ fun x ↦ by abel
  have e2 (s : {q : ι × ι // q.1 < q.2}) : ∑ x : X, (if (⟨x + e s.1.1 + e s.1.2 - e s.1.1,
      s.1.1⟩ : LatticeLink X ι) = ⟨y, μ⟩ then 1 else 0) = if s.1.1 = μ then 1 else 0 :=
    hsite _ (e s.1.2) _ fun x ↦ by abel
  have e1 (s : {q : ι × ι // q.1 < q.2}) : ∑ x : X, (if (⟨x + e s.1.1, s.1.2⟩ : LatticeLink X ι) =
      ⟨y, μ⟩ then 1 else 0) = if s.1.2 = μ then 1 else 0 := hsite _ _ _ fun _ ↦ rfl
  have e0 (s : {q : ι × ι // q.1 < q.2}) : ∑ x : X, (if (⟨x, s.1.1⟩ : LatticeLink X ι) =
      ⟨y, μ⟩ then 1 else 0) = if s.1.1 = μ then 1 else 0 :=
    hsite _ 0 _ fun x ↦ (add_zero x).symm
  simp_rw [hp, Finset.sum_add_distrib]
  rw [hsplit, hsplit, hsplit, hsplit, Finset.sum_congr rfl fun s _ ↦ e3 s,
    Finset.sum_congr rfl fun s _ ↦ e2 s, Finset.sum_congr rfl fun s _ ↦ e1 s,
    Finset.sum_congr rfl fun s _ ↦ e0 s, ← hdir, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- **Two links share `8 (d - 1)` plaquette incidences, summed over the second link**: on a
finite lattice, `∑_{b'} ∑_p #(b ∈ ∂p) #(b' ∈ ∂p) = 8 (d - 1)` (each of the `2 (d - 1)`
plaquettes through `b`, `sum_count_pathLinks_squareWord`, has four boundary links). -/
theorem sum_sum_count_mul_count_pathLinks_squareWord [Fintype X] [DecidableEq X] [Fintype ι]
    (b : LatticeLink X ι) :
    ∑ b' : LatticeLink X ι, ∑ p : LatticePlaquette X ι,
        (pathLinks e p.site (squareWord p)).count b * (pathLinks e p.site (squareWord p)).count b' =
      4 * (2 * (Fintype.card ι - 1)) := by
  have hlen (p : LatticePlaquette X ι) :
      ∑ b' : LatticeLink X ι, (pathLinks e p.site (squareWord p)).count b' = 4 := by
    rw [← Finset.sum_subset (Finset.subset_univ (pathLinks e p.site (squareWord p)).toFinset)
      fun x _ hx ↦ List.count_eq_zero.2 fun h ↦ hx (List.mem_toFinset.2 h),
      List.sum_toFinset_count_eq_length]
    simp [squareWord, pathLinks]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hlen]
  rw [← Finset.sum_mul, sum_count_pathLinks_squareWord, mul_comm]

/-- **The covariant decomposition of the Hessian at a background** (T. Bałaban, CMP 99 (1985),
389, (3.10), `Δ(U) = D_U⋆ D_U + Δ′(U)`; research note RS17 §39, (39.5)–(39.6)): for a trace `τ`,
the Hessian of the plaquette action at `W` is `∑_p τ (C_p²)`, `C_p` the covariant curl
(`covariantCurlC`, the linearised plaquette holonomy `F_U`), up to an error at most
`2 ‖τ‖ ∑_p ‖W_p - 1‖ σ_p²`, `σ_p` the mass of `Y` on the boundary of `p` (`pathMass`). Per plaquette
it is `τ (C_p² (W_p - 1)) - τ (∑_{i<j} [z_i, z_j] (W_p - 1))`: the plaquette smallness enters, not
the closeness of the links to `1`, so this holds at backgrounds of any flux. -/
theorem abs_backgroundHessian_sub_sum_covariantCurlC_le (W : LatticeLink X ι → unitary A)
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι))
    (Y : LatticeLink X ι → selfAdjoint A) :
    |backgroundHessian e W τ P Y - ∑ p ∈ P, τ (covariantCurlC e W (fun l ↦ (Y l : A)) p *
        covariantCurlC e W (fun l ↦ (Y l : A)) p)| ≤
      2 * ‖τ‖ * ∑ p ∈ P, ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
        pathMass e Y p.site (squareWord p) ^ 2 := by
  rw [backgroundHessian_eq, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  set G := backgroundGenerators e W Y p.site (squareWord p)
  set C := covariantCurlC e W (fun l ↦ (Y l : A)) p with hCdef
  set Wp : A := ((plaquetteHolonomy e W p : unitary A) : A)
  set σ := pathMass e Y p.site (squareWord p)
  have hGsum : G.sum = I • C := by
    rw [sum_backgroundGenerators, hCdef, covariantCurlC_coe]
    rfl
  have hσ : (G.map (‖·‖)).sum = σ := by
    rw [sum_norm_backgroundGenerators, ← pathMass_eq]
  have hC : ‖C‖ ≤ σ := by
    have h := List.norm_sum_le_sum_map_norm G
    rwa [hGsum, norm_smul, Complex.norm_I, one_mul, hσ] at h
  have hsq0 : 0 ≤ (G.map fun x ↦ ‖x‖ ^ 2).sum := List.sum_nonneg fun a ha ↦ by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    positivity
  have hD : ‖List.expProdDeriv₂ G - G.sum * G.sum‖ ≤ σ ^ 2 := by
    have h := List.norm_expProdDeriv₂_sub_sum_mul_sum_le G
    rw [hσ] at h
    linarith
  have hτD := List.trace_expProdDeriv₂_sub_sum_mul_sum τ hτ G
  have hsq : G.sum * G.sum = -(C * C) := by
    rw [hGsum, smul_mul_smul_comm, I_mul_I, neg_one_smul]
  have key : -τ (List.expProdDeriv₂ G * Wp) - τ (C * C) =
      τ (C * C * (Wp - 1)) - τ ((List.expProdDeriv₂ G - G.sum * G.sum) * (Wp - 1)) := by
    have hE : List.expProdDeriv₂ G = (List.expProdDeriv₂ G - G.sum * G.sum) - C * C := by
      rw [hsq]
      abel
    conv_lhs => rw [hE]
    simp only [sub_mul, mul_sub, mul_one, map_sub, hτD]
    ring
  rw [key]
  have h1 : |τ (C * C * (Wp - 1))| ≤ ‖τ‖ * (‖C‖ * ‖C‖ * ‖Wp - 1‖) := by
    refine (τ.le_opNorm _).trans ?_
    gcongr
    exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
  have h2 : |τ ((List.expProdDeriv₂ G - G.sum * G.sum) * (Wp - 1))| ≤
      ‖τ‖ * (σ ^ 2 * ‖Wp - 1‖) :=
    (τ.le_opNorm _).trans (by gcongr; exact (norm_mul_le _ _).trans (by gcongr))
  have hCC : ‖C‖ * ‖C‖ ≤ σ ^ 2 := by nlinarith [norm_nonneg C]
  have hτ0 := norm_nonneg τ
  have hW0 := norm_nonneg (Wp - 1)
  calc |τ (C * C * (Wp - 1)) - τ ((List.expProdDeriv₂ G - G.sum * G.sum) * (Wp - 1))|
      ≤ ‖τ‖ * (‖C‖ * ‖C‖ * ‖Wp - 1‖) + ‖τ‖ * (σ ^ 2 * ‖Wp - 1‖) :=
        (abs_sub _ _).trans (add_le_add h1 h2)
    _ ≤ 2 * ‖τ‖ * (‖Wp - 1‖ * σ ^ 2) := by nlinarith [mul_le_mul_of_nonneg_right hCC hW0]

/-! ### The trace-seminorm form -/

section TraceNorm

variable [PartialOrder A] [StarOrderedRing A]

omit [PartialOrder A] [StarOrderedRing A] in
/-- **`i z` has the trace seminorm of `z`**: `(i z)⋆ (i z) = z⋆ z`. -/
theorem star_I_smul_mul_I_smul (z : A) : star (I • z) * (I • z) = star z * z := by
  rw [star_smul, smul_mul_smul_comm, Complex.star_def, Complex.conj_I, neg_mul, I_mul_I, neg_neg,
    one_smul]

omit [StarOrderedRing A] [LinearOrder ι] in
/-- **The trace mass of the generators is the trace mass of the field**: the trace seminorms of the
generators of the transport of `exp (i t Y) W` along a word sum to `∑_l ‖Y(l)‖_τ` over its links. -/
theorem sum_sqrt_trace_backgroundGenerators (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (w : List (ι × Bool)) :
    ((backgroundGenerators e W Y x w).map fun z ↦ √(τ (star z * z)).re).sum =
      ((pathLinks e x w).map fun l ↦ √(τ ((Y l : A) * (Y l : A))).re).sum := by
  induction w generalizing x with
  | nil => simp [backgroundGenerators]
  | cons s w ih =>
    rw [backgroundGenerators, pathLinks_cons, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, List.map_map, ← ih]
    have h : (fun z : A ↦ √(τ (star z * z)).re) ∘ unitaryConj (stepTransport e W x s) =
        fun z ↦ √(τ (star z * z)).re := funext fun z ↦ by
      simp only [Function.comp_apply, unitaryConj_apply]
      rw [τ.map_star_unitary_conj_mul htr (stepTransport e W x s).2]
    rw [h, star_I_smul_mul_I_smul]
    congr 1
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTransportDeriv, stepLink, Bool.false_eq_true, ↓reduceIte, star_neg,
        neg_mul_neg, unitaryConj_apply]
      rw [τ.map_star_unitary_conj_mul htr ((W ⟨x - e μ, μ⟩)⁻¹).2, selfAdjoint.star_val_eq]
    · simp only [stepTransportDeriv, stepLink, ↓reduceIte, selfAdjoint.star_val_eq]

/-- **The commutator part in the trace seminorm**: for a positive trace `τ`,
`‖τ ((f″(0) - (∑ xᵢ)²) b)‖ ≤ ‖b‖ (σ_τ² - ∑ ‖xᵢ‖_τ²)`, `σ_τ = ∑ ‖xᵢ‖_τ`. -/
theorem _root_.List.abs_trace_expProdDeriv₂_sub_sum_mul_sum_mul_le (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (X : List A) (b : A) :
    ‖τ ((List.expProdDeriv₂ X - X.sum * X.sum) * b)‖ ≤
      ‖b‖ * ((X.map fun x ↦ √(τ (star x * x)).re).sum ^ 2 -
        (X.map fun x ↦ √(τ (star x * x)).re ^ 2).sum) := by
  induction X with
  | nil => simp [List.expProdDeriv₂]
  | cons x X ih =>
    have e : List.expProdDeriv₂ (x :: X) - (x :: X).sum * (x :: X).sum =
        (x * X.sum - X.sum * x) + (List.expProdDeriv₂ X - X.sum * X.sum) := by
      simp only [List.expProdDeriv₂, List.sum_cons]
      noncomm_ring
    have hS := τ.sqrt_re_map_star_sum_mul_sum_le X
    have h1 := τ.norm_map_mul_mul_le htr x X.sum b
    have h2 := τ.norm_map_mul_mul_le htr X.sum x b
    have hb := norm_nonneg b
    have hnx := Real.sqrt_nonneg (τ (star x * x)).re
    have hSτ := Real.sqrt_nonneg (τ (star X.sum * X.sum)).re
    rw [e, add_mul, sub_mul, map_add, map_sub]
    simp only [List.map_cons, List.sum_cons]
    calc ‖τ (x * X.sum * b) - τ (X.sum * x * b) + τ ((List.expProdDeriv₂ X - X.sum * X.sum) * b)‖
        ≤ ‖τ (x * X.sum * b)‖ + ‖τ (X.sum * x * b)‖ +
            ‖τ ((List.expProdDeriv₂ X - X.sum * X.sum) * b)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ‖b‖ * (√(τ (star x * x)).re * (X.map fun x ↦ √(τ (star x * x)).re).sum) +
            ‖b‖ * ((X.map fun x ↦ √(τ (star x * x)).re).sum * √(τ (star x * x)).re) +
            ‖b‖ * ((X.map fun x ↦ √(τ (star x * x)).re).sum ^ 2 -
              (X.map fun x ↦ √(τ (star x * x)).re ^ 2).sum) := by
          gcongr
          · exact h1.trans (by gcongr)
          · exact h2.trans (by gcongr)
      _ = ‖b‖ * ((√(τ (star x * x)).re + (X.map fun x ↦ √(τ (star x * x)).re).sum) ^ 2 -
            (√(τ (star x * x)).re ^ 2 + (X.map fun x ↦ √(τ (star x * x)).re ^ 2).sum)) := by ring

/-- **The second derivative of a product of exponentials in the trace seminorm**: for a positive
trace `τ`, `‖τ (f″(0) b)‖ ≤ ‖b‖ σ_τ²`, `σ_τ = ∑ ‖xᵢ‖_τ`, where `f″(0) = ∑ xᵢ² + 2 ∑_{i<j} xᵢ xⱼ`
(`List.expProdDeriv₂`); research note rs33 (3.5). -/
theorem _root_.List.norm_trace_expProdDeriv₂_mul_le (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (X : List A) (b : A) :
    ‖τ (List.expProdDeriv₂ X * b)‖ ≤ ‖b‖ * (X.map fun x ↦ √(τ (star x * x)).re).sum ^ 2 := by
  induction X with
  | nil => simp [List.expProdDeriv₂]
  | cons x X ih =>
    have hS := τ.sqrt_re_map_star_sum_mul_sum_le X
    have h1 := τ.norm_map_mul_mul_le htr x x b
    have h2 := τ.norm_map_mul_mul_le htr x X.sum b
    have hb := norm_nonneg b
    have hnx := Real.sqrt_nonneg (τ (star x * x)).re
    simp only [List.expProdDeriv₂, add_mul, map_add, List.map_cons, List.sum_cons]
    calc ‖τ (x * x * b) + (τ (x * X.sum * b) + τ (x * X.sum * b)) + τ (List.expProdDeriv₂ X * b)‖
        ≤ ‖τ (x * x * b)‖ + (‖τ (x * X.sum * b)‖ + ‖τ (x * X.sum * b)‖) +
            ‖τ (List.expProdDeriv₂ X * b)‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add le_rfl (norm_add_le _ _))) le_rfl)
      _ ≤ ‖b‖ * (√(τ (star x * x)).re * √(τ (star x * x)).re) +
            (‖b‖ * (√(τ (star x * x)).re * (X.map fun x ↦ √(τ (star x * x)).re).sum) +
              ‖b‖ * (√(τ (star x * x)).re * (X.map fun x ↦ √(τ (star x * x)).re).sum)) +
            ‖b‖ * (X.map fun x ↦ √(τ (star x * x)).re).sum ^ 2 := by
          gcongr
          · exact h2.trans (by gcongr)
          · exact h2.trans (by gcongr)
      _ = ‖b‖ * (√(τ (star x * x)).re + (X.map fun x ↦ √(τ (star x * x)).re).sum) ^ 2 := by ring

/-- **The covariant decomposition of the Hessian in the trace seminorm, sharp** (T. Bałaban,
CMP 99 (1985), 389, (3.10), constant unspecified there; research note rs33 (3.5), the
representation-independent form of RS17 (39.5)–(39.6)): for a positive trace `τ` (the Hessian
taken for its real part `Re τ`),
`|H_W(Y) - ∑_p Re τ (C_p²)| ≤ ∑_p ‖W_p - 1‖ (∑_{l ∈ ∂p} ‖Y(l)‖_τ)²`,
`‖y‖_τ = √(Re τ (y²))`, at backgrounds of any flux, with coefficient one: per plaquette the error
is `-Re τ (f″(0) (W_p - 1))`, `Re τ (f″(0)) = -Re τ (C_p²)` by trace cyclicity
(`List.norm_trace_expProdDeriv₂_mul_le`). With `M_p² = ∑_{l ∈ ∂p} ‖Y(l)‖_τ²` the summand is at
most `4 ‖W_p - 1‖ M_p²`. -/
theorem abs_backgroundHessian_sub_sum_covariantCurlC_le_traceNorm
    (W : LatticeLink X ι → unitary A) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette X ι)) (Y : LatticeLink X ι → selfAdjoint A) :
    |backgroundHessian e W (Complex.reCLM.comp
        ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)) P Y -
        ∑ p ∈ P, (τ (covariantCurlC e W (fun l ↦ (Y l : A)) p *
          covariantCurlC e W (fun l ↦ (Y l : A)) p)).re| ≤
      ∑ p ∈ P, ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
        ((pathLinks e p.site (squareWord p)).map fun l ↦
          √(τ ((Y l : A) * (Y l : A))).re).sum ^ 2 := by
  set τℝ : A →L[ℝ] ℝ :=
    Complex.reCLM.comp ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)
  have hτℝ : ∀ a, τℝ a = (τ a).re := fun _ ↦ rfl
  have htrℝ : ∀ a b, τℝ (a * b) = τℝ (b * a) := fun a b ↦ by rw [hτℝ, hτℝ, htr]
  rw [backgroundHessian_eq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  set G := backgroundGenerators e W Y p.site (squareWord p)
  set C := covariantCurlC e W (fun l ↦ (Y l : A)) p with hCdef
  set Wp : A := ((plaquetteHolonomy e W p : unitary A) : A)
  have hGsum : G.sum = I • C := by
    rw [sum_backgroundGenerators, hCdef, covariantCurlC_coe]
    rfl
  have hσ : (G.map fun z ↦ √(τ (star z * z)).re).sum =
      ((pathLinks e p.site (squareWord p)).map fun l ↦ √(τ ((Y l : A) * (Y l : A))).re).sum :=
    sum_sqrt_trace_backgroundGenerators e τ htr W Y _ _
  have hK : τℝ (List.expProdDeriv₂ G) = -(τ (C * C)).re := by
    have h := List.trace_expProdDeriv₂_sub_sum_mul_sum τℝ htrℝ G
    rw [map_sub, sub_eq_zero, hGsum, smul_mul_smul_comm, I_mul_I, neg_one_smul, map_neg] at h
    rw [h, hτℝ]
  have key : -τℝ (List.expProdDeriv₂ G * Wp) - (τ (C * C)).re =
      -τℝ (List.expProdDeriv₂ G * (Wp - 1)) := by
    rw [mul_sub, mul_one, map_sub, hK]
    ring
  rw [key, abs_neg]
  have hD := List.norm_trace_expProdDeriv₂_mul_le τ htr G (Wp - 1)
  rw [hσ] at hD
  exact (Complex.abs_re_le_norm _).trans hD

/-- **The sharp nonflat Hessian defect, uniformly in the volume** (research note rs33 (3.6)): on a
finite lattice, for plaquettes `P` each within `δ` of `1` in a background of any flux and a
positive trace `τ`, `|H_W(Y) - ∑_{p ∈ P} Re τ (C_p²)| ≤ 8 (d - 1) δ ∑_l ‖Y(l)‖_τ²`,
`‖y‖_τ² = Re τ (y²)`: the sharp per-plaquette bound
(`abs_backgroundHessian_sub_sum_covariantCurlC_le_traceNorm`), `σ_p² ≤ 4 ∑_{l ∈ ∂p} ‖Y(l)‖_τ²`, and
the exact occurrence count `2 (d - 1)` (`sum_count_pathLinks_squareWord`). The constant has no
rank, depth or volume dependence. -/
theorem abs_backgroundHessian_sub_sum_covariantCurlC_le_traceNorm_sum_sq [Fintype X]
    [Fintype ι] (W : LatticeLink X ι → unitary A) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι)) {δ : ℝ}
    (hδ : 0 ≤ δ) (hW : ∀ p ∈ P, ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ)
    (Y : LatticeLink X ι → selfAdjoint A) :
    |backgroundHessian e W (Complex.reCLM.comp
        ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)) P Y -
        ∑ p ∈ P, (τ (covariantCurlC e W (fun l ↦ (Y l : A)) p *
          covariantCurlC e W (fun l ↦ (Y l : A)) p)).re| ≤
      8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * δ * ∑ l, (τ ((Y l : A) * (Y l : A))).re := by
  classical
  have h := abs_backgroundHessian_sub_sum_covariantCurlC_le_traceNorm e W τ htr P Y
  have h2 := sum_sq_sum_map_pathLinks_le e P (fun l ↦ √(τ ((Y l : A) * (Y l : A))).re)
    (m := 2 * (Fintype.card ι - 1)) fun l ↦
      (Finset.sum_le_sum_of_subset (Finset.subset_univ P)).trans
        (sum_count_pathLinks_squareWord e l).le
  have hg (l : LatticeLink X ι) :
      √(τ ((Y l : A) * (Y l : A))).re ^ 2 = (τ ((Y l : A) * (Y l : A))).re := by
    refine Real.sq_sqrt ?_
    have h0 := τ.re_map_star_mul_self_nonneg (Y l : A)
    rwa [selfAdjoint.star_val_eq] at h0
  have h3 : ∑ p ∈ P, ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ *
      ((pathLinks e p.site (squareWord p)).map fun l ↦ √(τ ((Y l : A) * (Y l : A))).re).sum ^ 2
        ≤ δ * ∑ p ∈ P, ((pathLinks e p.site (squareWord p)).map fun l ↦
          √(τ ((Y l : A) * (Y l : A))).re).sum ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_right (hW p hp) (sq_nonneg _)
  refine h.trans (h3.trans ((mul_le_mul_of_nonneg_left h2 hδ).trans (le_of_eq ?_)))
  simp only [hg]
  push_cast
  ring

end TraceNorm

section Torus

variable [Fintype ι] {M : ℕ} [NeZero M]

/-- On the torus every link occurs at most `4 d² (d + 1)` times on the boundaries of the
plaquettes (exactly `2 (d - 1)` times, `sum_count_pathLinks_squareWord`). -/
theorem sum_count_pathLinks_le (l : LatticeLink (ι → ZMod M) ι) :
    ∑ p, (pathLinks (Pi.single · (1 : ZMod M)) p.site (squareWord p)).count l ≤
      4 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1)) := by
  rw [sum_count_pathLinks_squareWord]
  have h : Fintype.card ι ≤ Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1) := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · simp [h]
    · calc Fintype.card ι = Fintype.card ι * 1 * 1 := by ring
        _ ≤ _ := by gcongr <;> omega
  generalize Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1) = K at h ⊢
  omega

/-- **The covariant decomposition on the torus, uniformly in the volume**: for a background with
every plaquette within `δ` of `1` (no condition on the links, so at any flux, e.g. the constant
curvature backgrounds), `|H_W(Y) - ∑_p τ (C_p²)| ≤ 2 ‖τ‖ δ 16 d² (d + 1) ∑_l ‖Y(l)‖²`. -/
theorem abs_backgroundHessian_sub_sum_covariantCurlC_le_sum_sq
    {W : LatticeLink (ι → ZMod M) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ)
    (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (Y : LatticeLink (ι → ZMod M) ι → selfAdjoint A) :
    |backgroundHessian (Pi.single · 1) W τ Finset.univ Y - ∑ p, τ (covariantCurlC (Pi.single · 1) W
        (fun l ↦ (Y l : A)) p * covariantCurlC (Pi.single · 1) W (fun l ↦ (Y l : A)) p)| ≤
      2 * ‖τ‖ * δ * (16 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1))) *
        ∑ l, ‖(Y l : A)‖ ^ 2 := by
  classical
  have h := abs_backgroundHessian_sub_sum_covariantCurlC_le (Pi.single · (1 : ZMod M)) W τ hτ
    Finset.univ Y
  have h2 := sum_pathMass_sq_le (Pi.single · (1 : ZMod M)) Finset.univ Y
    (m := 4 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1)))
    fun l ↦ sum_count_pathLinks_le l
  have h3 : ∑ p, ‖((plaquetteHolonomy (Pi.single · (1 : ZMod M)) W p : unitary A) : A) - 1‖ *
      pathMass (Pi.single · (1 : ZMod M)) Y p.site (squareWord p) ^ 2 ≤
        δ * ∑ p, pathMass (Pi.single · (1 : ZMod M)) Y p.site (squareWord p) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_right (hW p) (sq_nonneg _)
  have hτ0 : 0 ≤ 2 * ‖τ‖ := by positivity
  refine h.trans ((mul_le_mul_of_nonneg_left h3 hτ0).trans ?_)
  have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hτ0 hδ)
  refine (le_of_eq (by ring)).trans (h4.trans (le_of_eq ?_))
  push_cast
  ring

/-- **The zero-flux sector: the Hessian at a background with every link near `1` is `ℓ²`-close to
the flat Hessian, uniformly in the volume**: on the torus `(ℤ/M)^ι`, for a background with links
within `δ` of `1` (global link closeness forces zero flux; at any flux use
`abs_backgroundHessian_sub_sum_covariantCurlC_le_sum_sq`),
`|H_W(Y) - H_1(Y)| ≤ ‖τ‖ (16 δ (2 + 8 δ) + 4 δ) 16 d² (d + 1) ∑_l ‖Y(l)‖²`. -/
theorem abs_backgroundHessian_sub_le_sum_sq {W : LatticeLink (ι → ZMod M) ι → unitary A} {δ : ℝ}
    (hδ : 0 ≤ δ) (hW : ∀ l, ‖(W l : A) - 1‖ ≤ δ) (τ : A →L[ℝ] ℝ)
    (Y : LatticeLink (ι → ZMod M) ι → selfAdjoint A) :
    |backgroundHessian (Pi.single · 1) W τ Finset.univ Y -
        backgroundHessian (Pi.single · 1) 1 τ Finset.univ Y| ≤
      ‖τ‖ * (16 * δ * (2 + 8 * δ) + 4 * δ) *
        (16 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1))) *
          ∑ l, ‖(Y l : A)‖ ^ 2 := by
  classical
  have h := abs_backgroundHessian_sub_le (Pi.single · (1 : ZMod M)) hδ hW τ Finset.univ Y
  have h2 := sum_pathMass_sq_le (Pi.single · (1 : ZMod M)) Finset.univ Y
    (m := 4 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1)))
    fun l ↦ sum_count_pathLinks_le l
  have hC : 0 ≤ ‖τ‖ * (16 * δ * (2 + 8 * δ) + 4 * δ) := by positivity
  refine h.trans ((mul_le_mul_of_nonneg_left h2 hC).trans (le_of_eq ?_))
  push_cast
  ring

end Torus

end LatticeGauge
