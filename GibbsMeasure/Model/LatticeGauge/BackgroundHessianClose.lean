/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Local
public import GibbsMeasure.Model.LatticeGauge.CornerBox

/-!
# The Hessian at a background is close to the flat Hessian, uniformly in the volume

For a background `W` whose links are within `δ` of `1` and a self-adjoint field `Y`, the Hessian
of the plaquette action at `W` (`backgroundHessian`) differs from the flat one by at most
`‖τ‖ (16 δ (2 + 8 δ) + 4 δ) ∑_p σ_p²`, `σ_p = ∑_{l ∈ ∂p} ‖Y(l)‖` (`pathMass`)
(`abs_backgroundHessian_sub_le`). This is the plaquette part of the `ℓ²` closeness of the
quadratic exponent at `W` to the flat one, the hypothesis `‖Δ_W - Δ_1‖ ≤ C δ` of the transported
coercivity (research note RS10 (6.12), `mul_norm_sq_le_inner_of_mem_ker_of_perturb`): with at most
`m` occurrences of every link on the boundaries of the plaquettes, `∑_p σ_p² ≤ 4 m ∑_l ‖Y(l)‖²`
(`sum_pathMass_sq_le`), with no dependence on the volume. On the torus `(ℤ/M)^ι`, `m = 4 d² (d + 1)`
(`sum_count_pathLinks_le`), and
`|H_W(Y) - H_1(Y)| ≤ ‖τ‖ (16 δ (2 + 8 δ) + 4 δ) 16 d² (d + 1) ∑_l ‖Y(l)‖²`
(`abs_backgroundHessian_sub_le_sum_sq`).

**Not in this file.** The gauge-fixing part of the quadratic exponent and the real constraint
derivative `Q_W` of OBJ-POS (RS10 (6.11)); the norm here is `∑_l ‖Y(l)‖²` with the C⋆-norm of `A`,
which for `A = M_n(ℂ)` is at most the Hilbert–Schmidt `ℓ²` norm.

**Ingredients.**
* `List.norm_expProdDeriv₂_le`, `List.norm_expProdDeriv₂_sub_le`: the second derivative at `0` of
  a product of exponentials is bounded by `σ²` and is Lipschitz,
  `‖f″(0) - f′″(0)‖ ≤ 2 (σ + σ′) ∑ ‖xᵢ - xᵢ′‖`.
* `forall₂_backgroundGenerators_sub_le`: the generators of the transport of `exp (i t Y) W` along
  a word of length `k` are within `2 k δ ‖z‖` of the flat generators `z` (conjugation by a unitary
  near `1`, `norm_unitaryConj_sub_le`).
* `norm_pathHolonomy_sub_one_le` (of `CornerBox.lean`): the transport of `W` along a word of
  length `k` is within `k δ` of `1`.
-/

@[expose] public section

open Complex NormedSpace

namespace List

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

omit [NormedAlgebra ℝ 𝔸] in
theorem norm_sum_le_sum_map_norm (X : List 𝔸) : ‖X.sum‖ ≤ (X.map (‖·‖)).sum := by
  induction X with
  | nil => simp
  | cons x X ih => simpa using (norm_add_le _ _).trans (add_le_add le_rfl ih)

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
/-- **The second derivative of a product of exponentials at `0` is bounded by `σ²`**,
`σ = ∑ ‖xᵢ‖`. -/
theorem norm_expProdDeriv₂_le (X : List 𝔸) :
    ‖expProdDeriv₂ X‖ ≤ (X.map (‖·‖)).sum ^ 2 := by
  induction X with
  | nil => simp [expProdDeriv₂]
  | cons x X ih =>
    have hS := norm_sum_le_sum_map_norm X
    have hσ : 0 ≤ (X.map (‖·‖)).sum := sum_nonneg fun a ha ↦ by
      obtain ⟨b, -, rfl⟩ := mem_map.1 ha
      exact norm_nonneg b
    simp only [expProdDeriv₂, map_cons, sum_cons]
    calc ‖x * x + (x * X.sum + x * X.sum) + expProdDeriv₂ X‖
        ≤ ‖x‖ * ‖x‖ + (‖x‖ * ‖X.sum‖ + ‖x‖ * ‖X.sum‖) + ‖expProdDeriv₂ X‖ :=
          (norm_add₃_le).trans (add_le_add_three (norm_mul_le _ _)
            ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) le_rfl)
      _ ≤ ‖x‖ * ‖x‖ + (‖x‖ * (X.map (‖·‖)).sum + ‖x‖ * (X.map (‖·‖)).sum) +
            (X.map (‖·‖)).sum ^ 2 := by gcongr
      _ = (‖x‖ + (X.map (‖·‖)).sum) ^ 2 := by ring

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

/-- **From plaquette masses to the `ℓ²` norm**: if every link occurs at most `m` times on the
boundaries of the plaquettes of `P`, then `∑_p σ_p² ≤ 4 m ∑_l ‖Y(l)‖²`. -/
theorem sum_pathMass_sq_le [Fintype X] [Fintype ι] [DecidableEq X] [DecidableEq ι]
    (P : Finset (LatticePlaquette X ι)) (Y : LatticeLink X ι → selfAdjoint A) {m : ℕ}
    (hm : ∀ l, ∑ p ∈ P, (pathLinks e p.site (squareWord p)).count l ≤ m) :
    ∑ p ∈ P, pathMass e Y p.site (squareWord p) ^ 2 ≤ 4 * m * ∑ l, ‖(Y l : A)‖ ^ 2 := by
  set g : LatticeLink X ι → ℝ := fun l ↦ ‖(Y l : A)‖ ^ 2
  have hcount (L : List (LatticeLink X ι)) :
      (L.map g).sum = ∑ l, (L.count l : ℝ) * g l := by
    rw [Finset.sum_list_map_count]
    refine Finset.sum_subset (Finset.subset_univ _) (fun l _ hl ↦ ?_) |>.trans ?_
    · rw [List.count_eq_zero_of_not_mem (by simpa using hl), zero_smul]
    · exact Finset.sum_congr rfl fun l _ ↦ by rw [nsmul_eq_mul]
  have hp : ∀ p : LatticePlaquette X ι, pathMass e Y p.site (squareWord p) ^ 2 ≤
      4 * ((pathLinks e p.site (squareWord p)).map g).sum := fun p ↦ by
    rw [pathMass_eq]
    simp only [squareWord, pathLinks_cons, pathLinks_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, g]
    set a := ‖(Y (stepLink e p.site (p.dir1, true)) : A)‖
    set b := ‖(Y (stepLink e (stepTarget e p.site (p.dir1, true)) (p.dir2, true)) : A)‖
    set c := ‖(Y (stepLink e (stepTarget e (stepTarget e p.site (p.dir1, true)) (p.dir2, true))
      (p.dir1, false)) : A)‖
    set d := ‖(Y (stepLink e (stepTarget e (stepTarget e (stepTarget e p.site (p.dir1, true))
      (p.dir2, true)) (p.dir1, false)) (p.dir2, false)) : A)‖
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c),
      sq_nonneg (b - d), sq_nonneg (c - d)]
  calc ∑ p ∈ P, pathMass e Y p.site (squareWord p) ^ 2
      ≤ ∑ p ∈ P, 4 * ((pathLinks e p.site (squareWord p)).map g).sum :=
        Finset.sum_le_sum fun p _ ↦ hp p
    _ = 4 * ∑ l, (∑ p ∈ P, ((pathLinks e p.site (squareWord p)).count l : ℝ)) * g l := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [hcount, Finset.sum_mul]
        exact Finset.sum_comm
    _ ≤ 4 * ∑ l, (m : ℝ) * g l := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (by norm_num)
        exact_mod_cast hm l
    _ = 4 * m * ∑ l, ‖(Y l : A)‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

section Torus

variable [Fintype ι] {M : ℕ} [NeZero M]

/-- On the torus every link occurs at most `4 d² (d + 1)` times on the boundaries of the
plaquettes. -/
theorem sum_count_pathLinks_le (l : LatticeLink (ι → ZMod M) ι) :
    ∑ p, (pathLinks (Pi.single · (1 : ZMod M)) p.site (squareWord p)).count l ≤
      4 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1)) := by
  classical
  have hsub : ∑ p, (pathLinks (Pi.single · (1 : ZMod M)) p.site (squareWord p)).count l =
      ∑ p ∈ plaquettesAt ι (Pi.single · (1 : ZMod M)) l,
        (pathLinks (Pi.single · (1 : ZMod M)) p.site (squareWord p)).count l := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
    refine List.count_eq_zero_of_not_mem fun hl ↦ hp ?_
    simpa [plaquettesAt, plaquetteWord, squareWord] using hl
  rw [hsub]
  calc ∑ p ∈ plaquettesAt ι (Pi.single · (1 : ZMod M)) l,
        (pathLinks (Pi.single · (1 : ZMod M)) p.site (squareWord p)).count l
      ≤ ∑ _p ∈ plaquettesAt ι (Pi.single · (1 : ZMod M)) l, 4 :=
        Finset.sum_le_sum fun p _ ↦ (List.count_le_length).trans (by
          simp [squareWord, pathLinks_cons])
    _ = 4 * (plaquettesAt ι (Pi.single · (1 : ZMod M)) l).card := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 4 * (Fintype.card ι * Fintype.card ι * (Fintype.card ι + 1)) :=
        Nat.mul_le_mul_left _ (card_plaquettesAt_le l)

/-- **The Hessian at a background is `ℓ²`-close to the flat Hessian, uniformly in the volume**:
on the torus `(ℤ/M)^ι`, for a background with links within `δ` of `1`,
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
