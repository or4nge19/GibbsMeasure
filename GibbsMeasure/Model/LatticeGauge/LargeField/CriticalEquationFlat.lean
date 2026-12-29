/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementInverseWitness

/-!
# The operator of (111) of CMP 102 on a nondegenerate tangent line

T. Bałaban, CMP 102 (1985), 277, (99)–(111), p. 294: the operator premises of
`Multiscale.exists_isCriticalConfiguration_re_iff_dualGradient_covariantGrad` (an operator `𝔊`
with values in `ker G` inverting `⟨·, Δ₁ ·⟩` there, nondegenerate on `ker G`) hold on a line
`ker G = ℂ ∙ u` spanned by a nonzero real tangent vector `u` of the rows (75)–(76).

* `Matrix.exists_ne_zero_mulVec_ofReal_eq_zero`: two complex matrices with `2 (|p| + |q|) < |m|`
  rows have a common nonzero real kernel vector;
* `exists_ker_eq_span_singleton_and_forall_apply_smulRight_eq`,
  `exists_ker_eq_span_singleton_of_apply_ne_zero`: a nonisotropic vector of a bilinear form (of a
  symmetrised pullback) gives a constraint with kernel `ℂ ∙ u` and the rank-one operator of (111);
* `Multiscale.card_levelBond_const_univ_le`, `Multiscale.card_blockCorner_eq_self_mul_pow`,
  `Multiscale.two_mul_card_levelBond_add_card_lt_card_const_univ`: the bonds of the levels at
  constant domains, the corners of the blocks, and the count of the rows;
* `Multiscale.dotProduct_gaugeComplementHessian_mulVec_ne_zero`: `v ⬝ Δ_π v ≠ 0` at a nonzero
  real `v` with `Qb v = 0` and `Dᴴ v = 0` when `Δ + D R Dᴴ + Qbᴴ Wb Qb` is positive definite;
  `Multiscale.exists_ne_zero_dotProduct_gaugeComplementHessian_flat`: such a `v` at `W = 1`;
* `Multiscale.apply_self_eq_fderiv_fderiv_wilsonActionC_of_landau`: the form `P` of the lift is
  `𝒜″(0)` on the diagonal of the complexified Landau gauge ((74));
* `Multiscale.exists_ker_eq_span_singleton_flat_witness`: at the flat background on `(ℤ/n)⁴`
  and every large torus, the operator premises hold with `ker G = ℂ ∙ u`.
-/

@[expose] public section

open Finset Matrix Filter Topology
open scoped ComplexOrder

/-- **A common nonzero real kernel vector of two complex matrices with few rows**: if
`2 (|p| + |q|) < |m|`, some nonzero `w : m → ℝ` has `A₁ w = 0` and `A₂ w = 0`. -/
theorem Matrix.exists_ne_zero_mulVec_ofReal_eq_zero {m p q : Type*} [Fintype m] [Fintype p]
    [Fintype q] (A₁ : Matrix p m ℂ) (A₂ : Matrix q m ℂ)
    (h : 2 * (Fintype.card p + Fintype.card q) < Fintype.card m) :
    ∃ w : m → ℝ, w ≠ 0 ∧ A₁ *ᵥ (fun i ↦ (w i : ℂ)) = 0 ∧ A₂ *ᵥ (fun i ↦ (w i : ℂ)) = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : (m → ℝ) →ₗ[ℝ] (m → ℂ), ∀ w, c w = fun i ↦ (w i : ℂ) :=
    ⟨LinearMap.pi fun i ↦ Complex.ofRealCLM.toLinearMap ∘ₗ LinearMap.proj i, fun _ ↦ rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : (m → ℝ) →ₗ[ℝ] (p → ℂ) × (q → ℂ),
      ∀ w, f w = (A₁ *ᵥ c w, A₂ *ᵥ c w) :=
    ⟨((A₁.mulVecLin.restrictScalars ℝ) ∘ₗ c).prod ((A₂.mulVecLin.restrictScalars ℝ) ∘ₗ c),
      fun _ ↦ rfl⟩
  have hrank : Module.finrank ℝ ((p → ℂ) × (q → ℂ)) < Module.finrank ℝ (m → ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_pi_fintype, Complex.finrank_real_complex, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
    omega
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt hrank)
  have h0 := LinearMap.mem_ker.1 hw
  rw [hf, hc, Prod.mk_eq_zero] at h0
  exact ⟨w, hw0, h0.1, h0.2⟩

/-- **A constraint with a nonisotropic line as kernel, and its operator of (111)**: for a bilinear
form `Bc` on a normed space and `u` with `Bc u u ≠ 0`, `G = 1 - ℓ(·) u` (`ℓ u = 1`) has kernel
`ℂ ∙ u`, `𝔊 w = (Bc u u)⁻¹ p u w • u` has values in it with `Bc δ (𝔊 w) = p δ w` on it, and `Bc`
is nondegenerate on it. -/
theorem exists_ker_eq_span_singleton_and_forall_apply_smulRight_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] (Bc : E →ₗ[ℂ] E →ₗ[ℂ] ℂ) (p : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) {u : E}
    (hu : Bc u u ≠ 0) :
    ∃ (G : E →L[ℂ] E) (𝔊 : F →L[ℂ] E), (∀ x, G x = 0 ↔ x ∈ Submodule.span ℂ {u}) ∧
      (∀ w, G (𝔊 w) = 0) ∧ (∀ δ, G δ = 0 → ∀ w, Bc δ (𝔊 w) = p δ w) ∧
      (∀ x, G x = 0 → (∀ δ, G δ = 0 → Bc δ x = 0) → x = 0) := by
  have hu0 : u ≠ 0 := fun h ↦ hu (by simp [h])
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℂ u (norm_ne_zero_iff.2 hu0)
  have hnu : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu0)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : E →L[ℂ] ℂ, ℓ u = 1 := ⟨(‖u‖ : ℂ)⁻¹ • g, by simp [hg, hnu]⟩
  have hGx : ∀ x, (ContinuousLinearMap.id ℂ E - ℓ.smulRight u) x = 0 ↔
      x ∈ Submodule.span ℂ {u} := by
    intro x
    rw [Submodule.mem_span_singleton]
    constructor
    · intro h
      have h1 : x - ℓ x • u = 0 := h
      exact ⟨ℓ x, (sub_eq_zero.1 h1).symm⟩
    · rintro ⟨c, rfl⟩
      change c • u - ℓ (c • u) • u = 0
      rw [map_smul, hℓ, smul_eq_mul, mul_one, sub_self]
  refine ⟨ContinuousLinearMap.id ℂ E - ℓ.smulRight u,
    LinearMap.toContinuousLinearMap (((Bc u u)⁻¹ • p u).smulRight u), hGx,
    fun w ↦ (hGx _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)),
    fun δ hδ w ↦ Submodule.apply_smulRight_eq_of_mem_span_singleton hu p ((hGx δ).1 hδ) w,
    fun x hx h ↦ Submodule.eq_zero_of_mem_span_singleton_of_forall_apply_eq_zero hu
      ((hGx x).1 hx) fun δ hδ ↦ h δ ((hGx δ).2 hδ)⟩

/-- **The operator of (111) for a symmetrised pullback on a nonisotropic line**: for
`P (T u) (T u) ≠ 0` and `β δ x = (P (T x) (T δ) + P (T δ) (T x)) / 2`, a constraint `G` with
kernel `ℂ ∙ u` and a rank-one `𝔊` with values in it satisfy `β δ (𝔊 w) = p δ w` there, and `β`
is nondegenerate on it. -/
theorem exists_ker_eq_span_singleton_of_apply_ne_zero {X E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] (P : E →L[ℂ] E →L[ℂ] ℂ) (T : X →L[ℂ] E)
    (p : X →ₗ[ℂ] F →ₗ[ℂ] ℂ) {β : X → X → ℂ}
    (hβ : ∀ δ x, β δ x = (1 / 2 : ℂ) * (P (T x) (T δ) + P (T δ) (T x))) {u : X}
    (hu : P (T u) (T u) ≠ 0) :
    ∃ (G : X →L[ℂ] X) (𝔊 : F →L[ℂ] X), (∀ x, G x = 0 ↔ x ∈ Submodule.span ℂ {u}) ∧
      (∀ w, G (𝔊 w) = 0) ∧ (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = p δ w) ∧
      (∀ x, G x = 0 → (∀ δ, G δ = 0 → β δ x = 0) → x = 0) := by
  obtain ⟨Bc, hBc⟩ : ∃ Bc : X →ₗ[ℂ] X →ₗ[ℂ] ℂ, ∀ δ x, Bc δ x = β δ x :=
    ⟨LinearMap.mk₂ ℂ β (fun δ δ' x ↦ by simp only [hβ, map_add, _root_.add_apply]; ring)
      (fun c δ x ↦ by simp only [hβ, map_smul, _root_.smul_apply, smul_eq_mul]; ring)
      (fun δ x x' ↦ by simp only [hβ, map_add, _root_.add_apply]; ring)
      (fun c δ x ↦ by simp only [hβ, map_smul, _root_.smul_apply, smul_eq_mul]; ring),
      fun _ _ ↦ rfl⟩
  have hBu : Bc u u ≠ 0 := by
    rw [hBc, hβ]
    intro h
    exact hu (by linear_combination h)
  obtain ⟨G, 𝔊, hGx, hG1, hG2, hG3⟩ :=
    exists_ker_eq_span_singleton_and_forall_apply_smulRight_eq Bc p hBu
  exact ⟨G, 𝔊, hGx, hG1, fun δ hδ w ↦ (hBc δ (𝔊 w)).symm.trans (hG2 δ hδ w),
    fun x hx h ↦ hG3 x hx fun δ hδ ↦ (hBc δ x).trans (h δ hδ)⟩

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- **The bonds of the levels at constant domains are at block corners**: for `Ω_j = (ℤ/n)^ι` at
depth one a bond of the levels is a corner of a block of side `L` with a direction. -/
theorem card_levelBond_const_univ_le {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
    (L : ℕ) :
    Fintype.card (LevelBond (univ : Finset (ι → ZMod n)) L 1 (fun _ ↦ univ)) ≤
      Fintype.card {y : ι → ZMod n // blockCorner L 1 y = y} * Fintype.card ι := by
  have hj : ∀ r : LevelBond (univ : Finset (ι → ZMod n)) L 1 (fun _ ↦ univ),
      (r.1.1.1 : ℕ) = 1 := fun r ↦ by
    rcases r.2.2.2.2.1 with h | h <;> rw [layer_const_univ] at h <;> exact h.symm
  rw [← Fintype.card_prod]
  refine Fintype.card_le_of_injective (fun r ↦ (⟨r.1.1.2, by
    have h1 := r.2.1
    rwa [hj r] at h1⟩, r.1.2)) fun r r' h ↦ ?_
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
  exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext ((hj r).trans (hj r').symm)) h.1) h.2)

/-- **The corners of the blocks of side `L` count the sites**: for `L ∣ n` the corners times
`L^|ι|`, the sites of a block, are the sites of `(ℤ/n)^ι`. -/
theorem card_blockCorner_eq_self_mul_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {n L : ℕ}
    [NeZero n] (hL : 0 < L) (hLn : L ∣ n) :
    Fintype.card {y : ι → ZMod n // blockCorner L 1 y = y} * L ^ Fintype.card ι =
      Fintype.card (ι → ZMod n) := by
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (ι → ZMod n)))
    (t := univ.filter fun y : ι → ZMod n ↦ blockCorner L 1 y = y) (f := blockCorner L 1)
    fun x _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, blockCorner_blockCorner hL 1 x⟩
  rw [Finset.sum_const_nat fun c hc ↦ ?_] at hsum
  · rw [Fintype.card_subtype, ← hsum, Finset.card_univ]
  · have h := card_filter_blockCorner_eq (ι := ι) (L := L) (j := 1) hL (by rwa [pow_one]) c
    rwa [(Finset.mem_filter.1 hc).2, pow_one] at h

/-- **Few rows at constant domains**: at depth one on `(ℤ/n)^ι` with `|ι| = 4`, `L ≥ 3` and
`L ∣ n`, twice the rows of `Qb` and `Dᴴ` are fewer than the link coordinates. -/
theorem two_mul_card_levelBond_add_card_lt_card_const_univ {ι κ : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [Nonempty κ] {n : ℕ} [NeZero n] (hι : Fintype.card ι = 4)
    {L : ℕ} (hL : 3 ≤ L) (hLn : L ∣ n) :
    2 * (Fintype.card (LevelBond (univ : Finset (ι → ZMod n)) L 1 (fun _ ↦ univ) × κ) +
      Fintype.card {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}) <
      Fintype.card (((ι → ZMod n) × ι) × κ) := by
  have hcorner := card_blockCorner_eq_self_mul_pow (ι := ι) (by omega : 0 < L) hLn
  have hLB := card_levelBond_const_univ_le (ι := ι) (n := n) L
  have hL4 : 81 ≤ L ^ Fintype.card ι := by
    rw [hι]
    calc 81 = 3 ^ 4 := by norm_num
      _ ≤ L ^ 4 := Nat.pow_le_pow_left hL 4
  have h1 : 81 * Fintype.card {y : ι → ZMod n // blockCorner L 1 y = y} ≤
      Fintype.card (ι → ZMod n) :=
    calc _ = Fintype.card {y : ι → ZMod n // blockCorner L 1 y = y} * 81 := mul_comm _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hL4
      _ = _ := hcorner
  rw [hι] at hLB
  have hs : 0 < Fintype.card (ι → ZMod n) := Fintype.card_pos
  have h2 : Fintype.card (LevelBond (univ : Finset (ι → ZMod n)) L 1 (fun _ ↦ univ)) <
      Fintype.card (ι → ZMod n) := by omega
  have h3 := Nat.mul_lt_mul_of_pos_right h2 (Fintype.card_pos (α := κ))
  have hsub : Fintype.card {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} =
      Fintype.card (ι → ZMod n) * Fintype.card κ := by
    rw [Fintype.card_subtype]
    simp [Fintype.card_prod]
  rw [hsub]
  simp only [Fintype.card_prod, hι]
  linarith

section Hessian

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **`Δ_π` is nonzero on the real tangent vectors of the rows**: if
`Δ + D R Dᴴ + Qbᴴ Wb Qb` is positive definite, a nonzero real `v` with `Qb v = 0` and `Dᴴ v = 0`
has `v ⬝ Δ_π v ≠ 0` (`Δ_π = Πᴴ Δ Π` and `Π v = v`). -/
theorem dotProduct_gaugeComplementHessian_mulVec_ne_zero (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) {ρ : Type*} [Fintype ρ]
    {Qb : Matrix ρ (((ι → ZMod n) × ι) × κ) ℂ} {Wb : Matrix ρ ρ ℂ}
    (hT : (torusHessianMatrix b τᵣ W +
      (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id (Subtype.val :
          {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
        multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
      Qbᴴ * Wb * Qb).PosDef)
    {v : ((ι → ZMod n) × ι) × κ → ℂ} (hv : v ≠ 0) (hre : star v = v) (hQ : Qb *ᵥ v = 0)
    (hD : ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id (Subtype.val :
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _))ᴴ *ᵥ v = 0) :
    v ⬝ᵥ (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ v) ≠ 0 := by
  rw [gaugeComplementHessian_eq_pullback]
  have hPi : (1 - (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id (Subtype.val :
        {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
      (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ *
      multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
      ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ) *ᵥ v = v := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hD, mulVec_zero, sub_zero]
  rw [← mulVec_mulVec, ← mulVec_mulVec, hPi, dotProduct_mulVec, vecMul_conjTranspose]
  nth_rw 1 [hre]
  rw [hPi]
  have h2 : star v ⬝ᵥ ((torusHessianMatrix b τᵣ W +
      (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id (Subtype.val :
          {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
        multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
      Qbᴴ * Wb * Qb) *ᵥ v) = star v ⬝ᵥ (torusHessianMatrix b τᵣ W *ᵥ v) := by
    have hX : ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id (Subtype.val :
          {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) *
        multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *
        ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ) *ᵥ v = 0 := by
      rw [← mulVec_mulVec, hD, mulVec_zero]
    have hY : (Qbᴴ * Wb * Qb) *ᵥ v = 0 := by rw [← mulVec_mulVec, hQ, mulVec_zero]
    rw [add_mulVec, add_mulVec, hX, hY, add_zero, add_zero]
  rw [← h2]
  exact (hT.dotProduct_mulVec_pos hv).ne'


/-- **The bilinear form of the lift is `𝒜″(0)` on the complexified Landau gauge** (CMP 102, (74),
(76)): for `P Z Z′ = v(Z) ⬝ Δ_π v(Z′)` in the coordinates `v` of `b`, `P Z Z = 𝒜″(0) Z Z` when the
real and imaginary parts of `Z` satisfy the Landau condition `R D⋆ = 0`. -/
theorem apply_self_eq_fderiv_fderiv_wilsonActionC_of_landau (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (P : (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] (LatticeLink (ι → ZMod n) ι → A) →L[ℂ] ℂ)
    (hP : ∀ Z Z', P Z Z' = (fun r : ((ι → ZMod n) × ι) × κ ↦
        b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
      (gaugeComplementHessian L k Ω b τ htr hb W Q' a *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2))
    (Z : LatticeLink (ι → ZMod n) ι → A)
    (hre : multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (realPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) = 0)
    (him : multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a *ᵥ
      (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ *ᵥ
        fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) = 0) :
    P Z Z = fderiv ℂ (fderiv ℂ (wilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) W)) 0 Z Z := by
  have hZv : (fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) =
      (fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (realPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ)) +
        Complex.I • fun r : ((ι → ZMod n) × ι) × κ ↦
          ((b.repr (imaginaryPart (Z ⟨r.1.1, r.1.2⟩)) r.2 : ℝ) : ℂ) :=
    funext fun r ↦ by
      simp only [Module.Basis.ofSelfAdjoint_repr_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hP, hZv, fderiv_fderiv_wilsonActionC_zero_apply_eq_gaugeComplementHessian_of_landau L k Ω
    b τ htr hb W Q' a Z hre him]

/-- **A real tangent vector of the rows on which `Δ_π` is nonzero, at the flat background**: at
depth one, the constant domains `Ω_j = (ℤ/n)⁴` and `W = 1`, for every large torus some nonzero
real `v` has `Qb v = 0`, `Dᴴ v = 0` and `v ⬝ Δ_π v ≠ 0`. -/
theorem exists_ne_zero_dotProduct_gaugeComplementHessian_flat [Nonempty κ]
    (hι : Fintype.card ι = 4) {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ₀ : ℝ, ∀ (N K : ℕ) [NeZero N], K = 1 →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), ϱ₀ ≤ ϱ → Ω = (fun _ ↦ univ) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∃ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℝ, v ≠ 0 ∧
        Qb *ᵥ (fun r ↦ (v r : ℂ)) = 0 ∧ Dᴴ *ᵥ (fun r ↦ (v r : ℂ)) = 0 ∧
        (fun r ↦ (v r : ℂ)) ⬝ᵥ
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ fun r ↦ (v r : ℂ)) ≠ 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by rw [hι]; norm_num)
  obtain ⟨ϱ₀, ε₁, hε₁, Hprem⟩ := exists_gaugeComplementHessian_premises_of_plaquette (ι := ι)
    (κ := κ) b τ htr hb hL ha
  refine ⟨ϱ₀, fun N K _ hK hN1 hN2 ϱ Ω hϱ hΩ W hW Qb hQb Q' hQ' D hD ↦ ?_⟩
  subst hK hΩ hW hQ'
  have hdvd : L ∣ towerSize L N 1 := by
    rw [towerSize_eq, pow_one]
    exact dvd_mul_right L N
  have hN4 : 4 * L ^ 1 ≤ towerSize L N 1 := by
    rw [towerSize_eq, pow_one, mul_comm 4 L]
    exact Nat.mul_le_mul_left L (by omega)
  obtain ⟨v, hv0, hvQ, hvD⟩ := Matrix.exists_ne_zero_mulVec_ofReal_eq_zero Qb Dᴴ
    (two_mul_card_levelBond_add_card_lt_card_const_univ hι hL hdvd)
  subst hD
  have hT := (Hprem N 1 hN1 hN2 1 (fun _ ↦ univ) le_rfl
    (isMultiscaleGeometry_const_univ NeZero.one_le (by rwa [pow_one])) hN4 ϱ hϱ
    (fun j h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) 1
    (fun p ↦ (norm_plaquetteHolonomy_one_sub_one_le (A := A) _ p).trans
      (div_nonneg hε₁.le (sq_nonneg _))) Qb hQb).2.2.2
  have hv0' : (fun r ↦ (v r : ℂ)) ≠ 0 := fun h ↦ hv0 (funext fun r ↦ by
    simpa using congrFun h r)
  exact ⟨v, hv0, hvQ, hvD, dotProduct_gaugeComplementHessian_mulVec_ne_zero
    (n := towerSize L N 1) b τ htr hb L 1 (fun _ ↦ univ) 1 _ a hT hv0'
    (funext fun r ↦ by simp) hvQ hvD⟩

/-- **The operator premises of Proposition 5 at the lift hold on a nondegenerate tangent line**:
at depth one, the constant domains `Ω_j = (ℤ/n)⁴` and the flat background, for every large torus,
every `α > 0` and every `P = Δ_π` there are a nonzero real tangent vector `u` of the rows (75)–(76)
(`Qb u = 0`, `Dᴴ u = 0`), a constraint `G` with `ker G = ℂ ∙ u` and an operator `𝔊` with values in
`ker G` and `⟨δ, Δ₁ 𝔊 w⟩ = ⟨δ, w⟩` there, `⟨·, Δ₁ ·⟩` being nondegenerate on `ker G`: the premises
of `exists_isCriticalConfiguration_re_iff_dualGradient_covariantGrad` beyond its regime, which
holds at every choice of its thresholds (`N`, `ϱ` large, `0 < α ≤ α_*`).
Exercises: (iii) NON-DEGENERACY: `ker G = ℂ ∙ u ≠ 0` on a tangent vector, `⟨u, Δ₁ u⟩ ≠ 0` from the
positivity of `Δ + D R Dᴴ + Qbᴴ Wb Qb`. Not shown: a curved background, a nonzero current
(`𝒜′(0) = 0` at `W = 1`), the rows (75)–(76) as `G` itself. -/
theorem exists_ker_eq_span_singleton_flat_witness [Nonempty κ] [Nontrivial A]
    [FiniteDimensional ℂ A] (hι : Fintype.card ι = 4) {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], K = 1 →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), ϱ₀ ≤ ϱ → Ω = (fun _ ↦ univ) →
      IsDomainSequence L N K Mc ϱ Ω ∧
      ∀ (hΩ : IsDomainSequence L N K Mc ϱ Ω) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι →
        unitary A), W = 1 →
      (∀ α : ℝ, 0 < α → W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1)
        L (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) A,
        S = covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _) →
        let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
        ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
          (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
              fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
                b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
          let Act := weightedWilsonActionC (Pi.single · 1)
            (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W
          let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
            ScaledSup.equiv S
          let H := retainedLift S b (retainedBonds L N K Ω) H₀
          let Y₃ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Empty A :=
            ScaledSupData.ofScale (fun l ↦ layerScale L K Ω l.site)
              (fun l ↦ layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
              (fun _ ↦ 0) (fun _ ↦ le_rfl) 0 0
          let β : ScaledSup S → ScaledSup S → ℂ := fun δ x ↦ (1 / 2 : ℂ) * (P (T x) (T δ) +
            P (T δ) (T x) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 x δ +
              fderiv ℂ (fderiv ℂ Φ) 0 δ x))))
          ∃ (G : ScaledSup S →L[ℂ] ScaledSup S) (𝔊 : ScaledSup Y₃ →L[ℂ] ScaledSup S)
            (u : ScaledSup S) (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℝ), u ≠ 0 ∧
            (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (T u ⟨r.1.1, r.1.2⟩) r.2) = (fun r ↦ (v r : ℂ)) ∧
            Qb *ᵥ (fun r ↦ (v r : ℂ)) = 0 ∧ Dᴴ *ᵥ (fun r ↦ (v r : ℂ)) = 0 ∧
            (∀ x, G x = 0 ↔ x ∈ Submodule.span ℂ {u}) ∧ (∀ w, G (𝔊 w) = 0) ∧
            (∀ δ, G δ = 0 → ∀ w, β δ (𝔊 w) = ∑ l, (PositiveContinuousLinearMap.ofClass τ :
              A →L[ℂ] ℂ) (ScaledSup.toFun δ l * ScaledSup.toFun w l)) ∧
            (∀ x, G x = 0 → (∀ δ, G δ = 0 → β δ x = 0) → x = 0) := by
  refine (exists_ne_zero_dotProduct_gaugeComplementHessian_flat b τ htr hb hι hL ha).elim
    fun ϱ₀ HP ↦ ⟨ϱ₀, fun N K Mc _ hK hN1 hN2 ϱ Ω hϱ hΩu ↦ ?_⟩
  subst hK hΩu
  refine ⟨LargeField.isDomainSequence_univ 1 Mc ϱ, fun hΩ W hW ↦ ?_⟩
  subst hW
  refine ⟨fun α hα ↦ one_mem_domainRegularSet (Pi.single · 1)
    (fun l ↦ plaquetteDivergence_one (Pi.single · 1) 1 l) (NeZero.pos L) _ 1 _
    (fun _ _ ↦ hα) (fun _ _ ↦ hα), fun Qb hQb Wb _hWb Q' hQ' D hD Rℓ _hRℓ H₀ _hH₀ S _hS ↦ ?_⟩
  intro Φ P hP Act T H Y₃ β
  refine (HP N 1 rfl hN1 hN2 ϱ (fun _ ↦ univ) hϱ rfl 1 rfl Qb hQb Q' hQ' D hD).elim
    fun v hv ↦ ?_
  have hJ : fderiv ℂ Act 0 = 0 :=
    fderiv_wilsonActionC_zero (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
  obtain ⟨Z, hZ⟩ : ∃ Z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A,
      ∀ l c, b.ofSelfAdjoint.repr (Z l) c = (v ((l.site, l.dir), c) : ℂ) :=
    ⟨fun l ↦ b.ofSelfAdjoint.repr.symm (Finsupp.equivFunOnFinite.symm fun c ↦
      (v ((l.site, l.dir), c) : ℂ)), fun l c ↦ by simp⟩
  obtain ⟨u, hu⟩ : ∃ u : ScaledSup S, T u = Z :=
    ⟨(ScaledSup.equiv S).symm Z, (ScaledSup.equiv S).apply_symm_apply Z⟩
  have hcoord : (fun r : ((ι → ZMod (towerSize L N 1)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (T u ⟨r.1.1, r.1.2⟩) r.2) = fun r ↦ (v r : ℂ) :=
    funext fun r ↦ by rw [hu, hZ]
  have hu0 : u ≠ 0 := fun h ↦ hv.1 (funext fun r ↦ by
    have h' := congrFun hcoord r
    rw [h, map_zero] at h'
    simpa using h'.symm)
  have hβ : ∀ δ x, β δ x = (1 / 2 : ℂ) * (P (T x) (T δ) + P (T δ) (T x)) := fun δ x ↦ by
    change (1 / 2 : ℂ) * (P (T x) (T δ) + P (T δ) (T x) - fderiv ℂ Act 0 _) = _
    rw [hJ, _root_.zero_apply, sub_zero]
  have hPu : P (T u) (T u) ≠ 0 := by
    rw [hP, hcoord]
    exact hv.2.2.2
  refine (exists_ker_eq_span_singleton_of_apply_ne_zero P T (LinearMap.mk₂ ℂ
    (fun (δ : ScaledSup S) (w : ScaledSup Y₃) ↦ ∑ l,
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun w l))
    (fun δ δ' w ↦ by
      simp only [ScaledSup.toFun_add, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib])
    (fun c δ w ↦ by
      simp only [ScaledSup.toFun_smul, Pi.smul_apply, smul_mul_assoc, map_smul,
        Finset.smul_sum])
    (fun δ w w' ↦ by
      simp only [ScaledSup.toFun_add, Pi.add_apply, mul_add, map_add, Finset.sum_add_distrib])
    (fun c δ w ↦ by
      simp only [ScaledSup.toFun_smul, Pi.smul_apply, mul_smul_comm, map_smul,
        Finset.smul_sum])) hβ hPu).elim fun G hG ↦ hG.elim fun 𝔊 h𝔊 ↦ ?_
  exact ⟨G, 𝔊, u, v, hu0, hcoord, hv.2.1, hv.2.2.1, h𝔊⟩

end Hessian

end LatticeGauge.Multiscale

/-- info:
'Matrix.exists_ne_zero_mulVec_ofReal_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.exists_ne_zero_mulVec_ofReal_eq_zero

/-- info:
'exists_ker_eq_span_singleton_and_forall_apply_smulRight_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_ker_eq_span_singleton_and_forall_apply_smulRight_eq

/-- info:
'LatticeGauge.Multiscale.card_levelBond_const_univ_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.card_levelBond_const_univ_le

/-- info:
'LatticeGauge.Multiscale.card_blockCorner_eq_self_mul_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.card_blockCorner_eq_self_mul_pow

/-- info:
'LatticeGauge.Multiscale.dotProduct_gaugeComplementHessian_mulVec_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.dotProduct_gaugeComplementHessian_mulVec_ne_zero

/-- info:
'LatticeGauge.Multiscale.exists_ker_eq_span_singleton_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_ker_eq_span_singleton_flat_witness

/-- info:
'LatticeGauge.Multiscale.apply_self_eq_fderiv_fderiv_wilsonActionC_of_landau'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.apply_self_eq_fderiv_fderiv_wilsonActionC_of_landau

/-- info:
'exists_ker_eq_span_singleton_of_apply_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_ker_eq_span_singleton_of_apply_ne_zero

/-- info:
'LatticeGauge.Multiscale.two_mul_card_levelBond_add_card_lt_card_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.two_mul_card_levelBond_add_card_lt_card_const_univ

/-- info:
'LatticeGauge.Multiscale.exists_ne_zero_dotProduct_gaugeComplementHessian_flat'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_ne_zero_dotProduct_gaugeComplementHessian_flat
