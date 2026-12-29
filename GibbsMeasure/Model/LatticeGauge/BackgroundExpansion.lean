/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Covariant
public import GibbsMeasure.Mathlib.Analysis.Normed.Group.List

public import GibbsMeasure.Model.LatticeGauge.BackgroundHessian
public import GibbsMeasure.Model.LatticeGauge.RegularClass

/-!
# The expansion of a twisted field at a general background

T. Bałaban, *Spaces of regular gauge field configurations on a lattice and gauge fixing
conditions*, CMP 99 (1985), 75, §C (1.43)–(1.54) and §G (1.139)–(1.144), at a general background.

Fields have values in the unitaries of a C⋆-algebra `A`. A background `W` is twisted by a
self-adjoint field `Y` (Bałaban's `η A`) to `U = exp (i Y) W` (`twistField`, (1.21)). Along a path
the transport of `U` is `exp (i H₁) ⋯ exp (i Hₘ) W_w` with `Hₖ` the field on the `k`-th link
conjugated by the transport of `W` along the earlier steps (`coe_pathHolonomy_twistField`,
`backgroundGenerators`); `∑ Hₖ` is the linearised transport `h_w(Y)` (`pathHolonomyDeriv`,
`pathHolonomyDeriv_eq_sum`), around a plaquette the covariant curl `η² (D_W A)(p)` of (1.47).

**Algebra, in a C⋆-algebra.**
* `imaginaryPart_prod_exp_mul_sub` ((1.47)–(1.49)): for self-adjoint `Hₖ` and
  `E = ∏ exp (i Hₖ)`, `ℑ (E S) - ℑ S - ∑ Hₖ = -½ ℑ (f''(0) - (∑ Hₖ)²) + ℑ (R + (E - 1)(S - 1))`:
  the square `(∑ Hₖ)²` is self-adjoint and drops, only the commutators `∑_{i<j} [Hᵢ, Hⱼ]` stay;
  the remainder is at most `2 σ³ / 9 + 2 σ ε` (`norm_prod_exp_I_smul_remainder_le`, from the
  second-order Taylor formula `List.norm_prod_exp_sub_taylor_le`).
* `norm_imaginaryPart_staplePair_sub_le` ((1.50)–(1.53)): the commutators `2 [a, c]` of the two
  staples of a link along `±ν` (`expProdDeriv₂_sub_sum_mul_sum_staple`) cancel up to
  `[a, c - c′]`, a covariant difference, so the second-order term contributes `r γ`, not `r²`.

**The lattice.** On any lattice `X` with unit steps `e`:
* the generators of the staples of a link (`backgroundGenerators_stapleWord_true`,
  `backgroundGenerators_stapleWord_false`) in terms of the covariant differences
  `ξ ∇^ξ_{W,ν} Y` (`covariantGrad`, `smul_covariantGrad`), and the staple transports as
  plaquette transports (`pathHolonomy_stapleWord`, `norm_pathHolonomy_stapleWord_sub_one_le`);
* **(1.141) at a background** (`norm_plaquetteHolonomy_twistField_sub_one_le`):
  `‖U(∂p) - 1‖ ≤ ‖W(∂p) - 1‖ + ‖h_p(Y)‖ + (e^{s} - 1 - s)`, with
  `‖h_p(Y)‖ ≤ 2 γ + 4 ε r` (`norm_pathHolonomyDeriv_squareWord_le`);
* **the basic estimate (1.54)** for the current `J = D⋆ ξ⁻² π Im ∂U` of CMP 109 (1.8)
  (`current`): `‖J(U) - J(W) - π ξ⁻³ ∑ h(Y)‖ ≤ |ξ|⁻³ ‖π‖ d K(r, γ, ε)`
  (`norm_current_twistField_sub_sub_le`; `ξ⁻³ ∑ h(Y)` over the staples is `covariantCurlCurl`,
  the term `i η² D⋆_{U₀} D_{U₀} A` of (1.54) in the normalisation of the current, i.e.
  `D⋆_{U₀} D_{U₀} A` for `Y = η A`), `K` of order `r³ + r ε + r γ + γ²`: the error terms
  `α₂³, α₀ α₂, α₂ |∇ A|` of (1.54); the a priori bound (1.55) on `D⋆ D A`
  (`norm_proj_covariantCurlCurl_le`);
* **the regularity class** `𝔘_k({Ω_j}, α₀)` of (1.7)–(1.9) (`domainRegularSet` in
  `RegularClass.lean`, with the current for `D⋆ ∂U`), gauge invariant
  (`gaugeTransform_mem_domainRegularSet_iff`), and **the regularity half of Proposition 7**
  (`twistField_mem_domainRegularSet`): (1.139)–(1.140) give
  `exp (i Y) W ∈ 𝔘_k({Ω_j}, α₀ + 3 α₂)`.

**Bałaban's `D⋆ ∂U` and the current.** `plaquetteDivergence` is `D⋆_U ∂U` of (1.1)–(1.2), the
quantity of (1.9); through the staples (`smul_plaquetteDivergence`) its imaginary part is `η²`
times the current `J` with `π = id`, and its real part `D⋆ (Re ∂U)` is second order:
`‖D⋆ ∂U - i η² J‖ ≤ η⁻¹ d ε²` for staple transports within `ε` of `1`
(`norm_plaquetteDivergence_sub_le`, from `‖Re u - 1‖ ≤ ½ ‖u - 1‖²` for a unitary). At the scales
of the domains this is `d α₀² L^{-2j} (L^j η)⁻¹ L^{-j}`, so the class (1.7)–(1.9) with `D⋆ ∂U`
and the class with the current (`domainRegularSet`, `π = id`) agree up to `α₀ ↦ α₀ (1 + d α₀)`,
both ways (`mem_domainRegularSet_of_plaquetteDivergence`,
`norm_plaquetteDivergence_lt_of_mem_domainRegularSet`).

**Hypotheses on neighbourhoods.** The bounds at a link use the field on the links of its staples,
whose sites (`x`, `x + e μ`, `x ± e ν`, `x + e μ - e ν`) leave `Ω_j` at its boundary; the
theorems take the bounds on a set `Ξ` (`Ξ_j`) containing these sites.

**Not in this file.** The axial half of (1.144), `U′U₀ ∈ Ax_k(𝔅_k, U₀)`, and (1.143), (1.145):
the relative axial gauge (1.19) on nested domains reads the averages `Ū^n` of CMP 98 (52)–(53)
and the averages `Ū₁^n` of (89)–(92), and (1.143) is CMP 98 Proposition 4; owed. Propositions
1–2 of CMP 98 are in `AveragePlaquette.lean`.
-/

@[expose] public section

open Complex ComplexStarModule

namespace LatticeGauge

variable {A : Type*} [CStarAlgebra A]

/-! ### Conjugation and imaginary parts -/

section Algebra

/-- **Conjugation by a unitary near `1`**: `‖u z u⋆ - z‖ ≤ 2 ‖u - 1‖ ‖z‖`. -/
theorem norm_unitaryConj_sub_le (u : unitary A) (z : A) :
    ‖unitaryConj u z - z‖ ≤ 2 * ‖(u : A) - 1‖ * ‖z‖ := by
  have e : unitaryConj u z - z =
      ((u : A) - 1) * z * star (u : A) + z * star ((u : A) - 1) := by
    rw [unitaryConj_apply, star_sub, star_one]
    noncomm_ring
  have h₁ : ‖((u : A) - 1) * z * star (u : A)‖ ≤ ‖(u : A) - 1‖ * ‖z‖ := by
    rw [show star (u : A) = ((star u : unitary A) : A) from rfl, CStarRing.norm_mul_coe_unitary]
    exact norm_mul_le _ _
  have h₂ : ‖z * star ((u : A) - 1)‖ ≤ ‖z‖ * ‖(u : A) - 1‖ :=
    (norm_mul_le _ _).trans_eq (by rw [norm_star])
  rw [e]
  linarith [norm_add_le (((u : A) - 1) * z * star (u : A)) (z * star ((u : A) - 1))]

/-- `‖x y - y x‖ ≤ 2 ‖x‖ ‖y‖`. -/
theorem norm_mul_sub_mul_le (x y : A) : ‖x * y - y * x‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  have h := norm_sub_le (x * y) (y * x)
  have h₁ := norm_mul_le x y
  have h₂ := norm_mul_le y x
  linarith [mul_comm ‖x‖ ‖y‖]

theorem isSelfAdjoint_list_sum {H : List A} (hH : ∀ h ∈ H, IsSelfAdjoint h) :
    IsSelfAdjoint H.sum := by
  induction H with
  | nil => exact IsSelfAdjoint.zero A
  | cons h H ih =>
    rw [List.sum_cons]
    exact (hH h (List.mem_cons_self ..)).add (ih fun k hk ↦ hH k (List.mem_cons_of_mem _ hk))

theorem expProdDeriv₂_map_I_smul (H : List A) :
    List.expProdDeriv₂ (H.map (I • ·)) = -List.expProdDeriv₂ H := by
  induction H with
  | nil => simp [List.expProdDeriv₂]
  | cons h H ih =>
    have hs : (H.map (I • ·)).sum = I • H.sum := (List.smul_sum ..).symm
    simp only [List.map_cons, List.expProdDeriv₂, ih, hs, smul_mul_smul_comm, I_mul_I, neg_smul,
      one_smul, neg_add]

/-- `‖exp x₁ ⋯ exp xₘ - 1‖ ≤ e^{σ} - 1`, `σ = ∑ ‖xᵢ‖`. -/
theorem norm_prod_exp_sub_one_le (X : List A) :
    ‖(X.map NormedSpace.exp).prod - 1‖ ≤ Real.exp (X.map (‖·‖)).sum - 1 := by
  calc ‖(X.map NormedSpace.exp).prod - 1‖ =
        ‖((X.map NormedSpace.exp).prod - 1 - X.sum) + X.sum‖ := by rw [sub_add_cancel]
    _ ≤ ‖(X.map NormedSpace.exp).prod - 1 - X.sum‖ + ‖X.sum‖ := norm_add_le _ _
    _ ≤ (Real.exp (X.map (‖·‖)).sum - 1 - (X.map (‖·‖)).sum) + (X.map (‖·‖)).sum :=
        add_le_add (NormedSpace.norm_prod_exp_sub_one_sub_sum_le X)
          (List.norm_sum_le_sum_map_norm X)
    _ = Real.exp (X.map (‖·‖)).sum - 1 := by ring

/-- **The imaginary part of a twisted transport** (T. Bałaban, CMP 99 (1985), 75, (1.47)–(1.49)):
for self-adjoint `H₁, …, Hₘ`, `E = exp (i H₁) ⋯ exp (i Hₘ)` and any `S`,
`ℑ (E S) - ℑ S - ∑ Hᵢ = -½ ℑ (f''(0) - (∑ Hᵢ)²) + ℑ (R + (E - 1) (S - 1))`, `f''(0)` the second
derivative of `t ↦ exp (t H₁) ⋯ exp (t Hₘ)` (`List.expProdDeriv₂`) and `R` the remainder of
the second-order Taylor formula of `E`. The square `(∑ Hᵢ)²` is self-adjoint and drops out: of the
second-order term only the commutators `∑_{i<j} [Hᵢ, Hⱼ]` remain. -/
theorem imaginaryPart_prod_exp_mul_sub {H : List A} (hH : ∀ h ∈ H, IsSelfAdjoint h) (S : A) :
    (ℑ (((H.map (I • ·)).map NormedSpace.exp).prod * S) : A) - ℑ S - H.sum =
      -((2 : ℝ)⁻¹ • (ℑ (List.expProdDeriv₂ H - H.sum * H.sum) : A)) +
        ℑ ((((H.map (I • ·)).map NormedSpace.exp).prod - 1 - (H.map (I • ·)).sum -
          (2 : ℝ)⁻¹ • List.expProdDeriv₂ (H.map (I • ·))) +
          (((H.map (I • ·)).map NormedSpace.exp).prod - 1) * (S - 1)) := by
  set E := ((H.map (I • ·)).map NormedSpace.exp).prod
  have hsa := isSelfAdjoint_list_sum hH
  have hs : (H.map (I • ·)).sum = I • H.sum := (List.smul_sum ..).symm
  have hsq : ℑ (H.sum * H.sum) = 0 := by
    rw [imaginaryPart_eq_zero_iff]
    simpa [hsa.star_eq] using IsSelfAdjoint.mul_star_self H.sum
  have hlin : (ℑ (I • H.sum) : A) = H.sum := by
    rw [imaginaryPart_I_smul, hsa.coe_realPart]
  have e : E * S - S = (I • H.sum + (2 : ℝ)⁻¹ • -List.expProdDeriv₂ H) +
      ((E - 1 - (H.map (I • ·)).sum - (2 : ℝ)⁻¹ • List.expProdDeriv₂ (H.map (I • ·))) +
        (E - 1) * (S - 1)) := by
    rw [hs, expProdDeriv₂_map_I_smul]
    noncomm_ring
  have hsub : (ℑ (E * S) : A) - ℑ S = ℑ (E * S - S) := by
    rw [map_sub, AddSubgroupClass.coe_sub]
  rw [hsub, e, map_add, map_add, AddMemClass.coe_add, AddMemClass.coe_add, hlin,
    map_smul, map_neg, map_sub, hsq, sub_zero]
  simp only [selfAdjoint.val_smul, NegMemClass.coe_neg, smul_neg]
  abel

theorem real_exp_sub_taylor_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp s - 1 - s - s ^ 2 / 2 ≤ 2 / 9 * s ^ 3 := by
  have h := Real.exp_bound' hs0 hs1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

theorem real_exp_sub_one_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Real.exp s - 1 ≤ 2 * s := by
  have h := Real.abs_exp_sub_one_le (x := s) (by rwa [abs_of_nonneg hs0])
  rw [abs_of_nonneg hs0] at h
  exact (le_abs_self _).trans h

theorem real_exp_sub_one_sub_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp s - 1 - s ≤ 3 / 4 * s ^ 2 := by
  have h := Real.exp_bound' hs0 hs1 (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-- **The remainder of a twisted transport**: for `E = exp (i H₁) ⋯ exp (i Hₘ)` with
`∑ ‖Hᵢ‖ ≤ σ ≤ 1` and `‖S - 1‖ ≤ ε`, the remainder `R + (E - 1) (S - 1)` of
`imaginaryPart_prod_exp_mul_sub` is at most `2 σ³ / 9 + 2 σ ε`. -/
theorem norm_prod_exp_I_smul_remainder_le {H : List A} {σ ε : ℝ}
    (hσ : (H.map (‖·‖)).sum ≤ σ) (hσ1 : σ ≤ 1) {S : A} (hS : ‖S - 1‖ ≤ ε) :
    ‖(((H.map (I • ·)).map NormedSpace.exp).prod - 1 - (H.map (I • ·)).sum -
        (2 : ℝ)⁻¹ • List.expProdDeriv₂ (H.map (I • ·))) +
        (((H.map (I • ·)).map NormedSpace.exp).prod - 1) * (S - 1)‖ ≤
      2 / 9 * σ ^ 3 + 2 * σ * ε := by
  have hn : ((H.map (I • ·)).map (‖·‖)).sum = (H.map (‖·‖)).sum := by
    simp [Function.comp_def, norm_smul]
  have h0 : 0 ≤ (H.map (‖·‖)).sum := List.sum_nonneg (by simp)
  have hε : 0 ≤ ε := (norm_nonneg _).trans hS
  have hR := List.norm_prod_exp_sub_taylor_le (H.map (I • ·))
  have hE := norm_prod_exp_sub_one_le (H.map (I • ·))
  rw [hn] at hR hE
  have h1 := real_exp_sub_taylor_le h0 (hσ.trans hσ1)
  have h2 := real_exp_sub_one_le h0 (hσ.trans hσ1)
  have h3 : (H.map (‖·‖)).sum ^ 3 ≤ σ ^ 3 := pow_le_pow_left₀ h0 hσ 3
  refine (norm_add_le _ _).trans ?_
  refine add_le_add (hR.trans (h1.trans (by linarith))) ((norm_mul_le _ _).trans ?_)
  exact mul_le_mul (hE.trans (h2.trans (by linarith))) hS (norm_nonneg _) (by linarith)

/-- **A twisted transport to second order** (`imaginaryPart_prod_exp_mul_sub` with the remainder
`norm_prod_exp_I_smul_remainder_le`): `ℑ (E S) - ℑ S - ∑ Hᵢ = -½ ℑ (f''(0) - (∑ Hᵢ)²) + X` with
`‖X‖ ≤ 2 σ³ / 9 + 2 σ ε`. -/
theorem exists_imaginaryPart_prod_exp_mul_sub {H : List A} (hH : ∀ h ∈ H, IsSelfAdjoint h)
    {σ ε : ℝ} (hσ : (H.map (‖·‖)).sum ≤ σ) (hσ1 : σ ≤ 1) {S : A} (hS : ‖S - 1‖ ≤ ε) :
    ∃ X : A, (ℑ (((H.map (I • ·)).map NormedSpace.exp).prod * S) : A) - ℑ S - H.sum =
      -((2 : ℝ)⁻¹ • (ℑ (List.expProdDeriv₂ H - H.sum * H.sum) : A)) + X ∧
      ‖X‖ ≤ 2 / 9 * σ ^ 3 + 2 * σ * ε :=
  ⟨_, imaginaryPart_prod_exp_mul_sub hH S,
    (imaginaryPart.norm_le _).trans (norm_prod_exp_I_smul_remainder_le hσ hσ1 hS)⟩

/-- **The commutators of a staple** (the structure behind CMP 99 (1985), 75, (1.49)–(1.53)): for
`H = (a, c + d₂, -a + d₃, -c + d₄)`, `f''(0) - (∑ H)² = ∑_{i<j} [Hᵢ, Hⱼ]` is `2 [a, c]` up to
commutators with the `dᵢ`. -/
theorem expProdDeriv₂_sub_sum_mul_sum_staple (a c d₂ d₃ d₄ : A) :
    List.expProdDeriv₂ [a, c + d₂, -a + d₃, -c + d₄] -
        [a, c + d₂, -a + d₃, -c + d₄].sum * [a, c + d₂, -a + d₃, -c + d₄].sum =
      2 • (a * c - c * a) + (2 • (a * d₂ - d₂ * a) + (a * d₃ - d₃ * a) +
        2 • (c * d₃ - d₃ * c) + (c * d₄ - d₄ * c) + (c * d₂ - d₂ * c) + (d₂ * d₃ - d₃ * d₂) +
        (d₂ * d₄ - d₄ * d₂) + (d₃ * d₄ - d₄ * d₃)) := by
  simp only [List.expProdDeriv₂, List.sum_cons, List.sum_nil]
  noncomm_ring

theorem norm_stapleCommutator_le {a c d₂ d₃ d₄ : A} {r δ : ℝ} (ha : ‖a‖ ≤ r) (hc : ‖c‖ ≤ r)
    (h₂ : ‖d₂‖ ≤ δ) (h₃ : ‖d₃‖ ≤ δ) (h₄ : ‖d₄‖ ≤ δ) :
    ‖2 • (a * d₂ - d₂ * a) + (a * d₃ - d₃ * a) + 2 • (c * d₃ - d₃ * c) + (c * d₄ - d₄ * c) +
        (c * d₂ - d₂ * c) + (d₂ * d₃ - d₃ * d₂) + (d₂ * d₄ - d₄ * d₂) + (d₃ * d₄ - d₄ * d₃)‖ ≤
      14 * r * δ + 6 * δ ^ 2 := by
  have k {x y : A} {u v : ℝ} (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ v) : ‖x * y - y * x‖ ≤ 2 * u * v := by
    have hv : 0 ≤ v := (norm_nonneg _).trans hy
    refine (norm_mul_sub_mul_le x y).trans ?_
    have := mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
    linarith
  have k2 {x y : A} {u v : ℝ} (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ v) :
      ‖2 • (x * y - y * x)‖ ≤ 2 * (2 * u * v) :=
    (norm_nsmul_le ..).trans (by push_cast; gcongr; exact k hx hy)
  have := norm_add₃_le (a := 2 • (a * d₂ - d₂ * a) + (a * d₃ - d₃ * a) + 2 • (c * d₃ - d₃ * c) +
    (c * d₄ - d₄ * c) + (c * d₂ - d₂ * c)) (b := (d₂ * d₃ - d₃ * d₂) + (d₂ * d₄ - d₄ * d₂))
    (c := d₃ * d₄ - d₄ * d₃)
  have e1 := norm_add_le (d₂ * d₃ - d₃ * d₂) (d₂ * d₄ - d₄ * d₂)
  have e2 := norm_add₃_le (a := 2 • (a * d₂ - d₂ * a) + (a * d₃ - d₃ * a))
    (b := 2 • (c * d₃ - d₃ * c) + (c * d₄ - d₄ * c)) (c := c * d₂ - d₂ * c)
  have e3 := norm_add_le (2 • (a * d₂ - d₂ * a)) (a * d₃ - d₃ * a)
  have e4 := norm_add_le (2 • (c * d₃ - d₃ * c)) (c * d₄ - d₄ * c)
  have f1 := k2 ha h₂
  have f2 := k ha h₃
  have f3 := k2 hc h₃
  have f4 := k hc h₄
  have f5 := k hc h₂
  have f6 := k h₂ h₃
  have f7 := k h₂ h₄
  have f8 := k h₃ h₄
  simp only [add_assoc] at this e2 ⊢
  nlinarith

/-- **The basic estimate for a pair of staples** (T. Bałaban, CMP 99 (1985), 75, (1.44)–(1.53), in
a C⋆-algebra). Let `a, c, c′, p₁, …, p₄` be self-adjoint and `S, S′` unitary, and let the two
staples through a link be twisted by `exp (i Hᵢ)` with
`H = (a, c + p₁, -S (a + p₂) S⋆, -S c S⋆)` and `H′ = (a, -S′ (c′ + p₃) S′⋆, -S′ (a - p₄) S′⋆,
S′ c′ S′⋆)` (the shape of the generators of the two staples of a link at a background, the `pᵢ`
covariant differences of the field and `S, S′` the staple transports of the background). Then
the imaginary parts of the twisted staples `E S`, `E′ S′` differ from those of `S, S′` by the
linear terms `∑ H + ∑ H′` up to
`256 r³ / 9 + 16 r ε + 2 r γ + 14 r δ + 6 δ²`, `δ = γ + 2 ε r`, where `r` bounds the field, `γ`
its covariant differences and `c - c′`, and `ε` the distance of the staple transports to `1`.
The commutator `[a, c]` of the second-order terms (1.50) appears with opposite signs in the two
staples and cancels to `[a, c - c′]`, a covariant difference: this is why the remainder has no
term `r²`. -/
theorem norm_imaginaryPart_staplePair_sub_le {a c c' p₁ p₂ p₃ p₄ : A} (S S' : unitary A)
    (ha : IsSelfAdjoint a) (hc : IsSelfAdjoint c) (hc' : IsSelfAdjoint c')
    (hp₁ : IsSelfAdjoint p₁) (hp₂ : IsSelfAdjoint p₂) (hp₃ : IsSelfAdjoint p₃)
    (hp₄ : IsSelfAdjoint p₄) {r γ ε : ℝ} (hr : 4 * r ≤ 1) (hra : ‖a‖ ≤ r) (hrc : ‖c‖ ≤ r)
    (hrc' : ‖c'‖ ≤ r) (hr₁ : ‖c + p₁‖ ≤ r) (hr₂ : ‖a + p₂‖ ≤ r) (hr₃ : ‖c' + p₃‖ ≤ r)
    (hr₄ : ‖a - p₄‖ ≤ r) (hγ₁ : ‖p₁‖ ≤ γ) (hγ₂ : ‖p₂‖ ≤ γ) (hγ₃ : ‖p₃‖ ≤ γ) (hγ₄ : ‖p₄‖ ≤ γ)
    (hγ : ‖c - c'‖ ≤ γ) (hS : ‖(S : A) - 1‖ ≤ ε) (hS' : ‖(S' : A) - 1‖ ≤ ε)
    {Ht Hf : List A} (hHt : Ht = [a, c + p₁, -unitaryConj S (a + p₂), -unitaryConj S c])
    (hHf : Hf = [a, -unitaryConj S' (c' + p₃), -unitaryConj S' (a - p₄), unitaryConj S' c']) :
    ‖(ℑ (((Ht.map (I • ·)).map NormedSpace.exp).prod * S) : A) - ℑ (S : A) - Ht.sum +
        ((ℑ (((Hf.map (I • ·)).map NormedSpace.exp).prod * S') : A) - ℑ (S' : A) - Hf.sum)‖ ≤
      256 / 9 * r ^ 3 + 16 * r * ε + 2 * r * γ + 14 * r * (γ + 2 * ε * r) +
        6 * (γ + 2 * ε * r) ^ 2 := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hra
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans hγ
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hS
  -- self-adjointness
  have hsat : ∀ h ∈ Ht, IsSelfAdjoint h := by
    simp only [hHt, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ha, hc.add hp₁, (isSelfAdjoint_unitaryConj S (ha.add hp₂)).neg,
      (isSelfAdjoint_unitaryConj S hc).neg⟩
  have hsaf : ∀ h ∈ Hf, IsSelfAdjoint h := by
    simp only [hHf, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ha, (isSelfAdjoint_unitaryConj S' (hc'.add hp₃)).neg,
      (isSelfAdjoint_unitaryConj S' (ha.sub hp₄)).neg, isSelfAdjoint_unitaryConj S' hc'⟩
  -- the sums of norms
  have hσt : (Ht.map (‖·‖)).sum ≤ 4 * r := by
    simp only [hHt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, norm_neg,
      norm_unitaryConj_apply]
    linarith
  have hσf : (Hf.map (‖·‖)).sum ≤ 4 * r := by
    simp only [hHf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, norm_neg,
      norm_unitaryConj_apply]
    linarith
  obtain ⟨Xt, hXt_eq, hXt⟩ := exists_imaginaryPart_prod_exp_mul_sub hsat hσt hr hS
  obtain ⟨Xf, hXf_eq, hXf⟩ := exists_imaginaryPart_prod_exp_mul_sub hsaf hσf hr hS'
  rw [hXt_eq, hXf_eq]
  -- the commutators
  set δ := γ + 2 * ε * r with hδdef
  have hεr : 0 ≤ ε * r := mul_nonneg hε0 hr0
  have hγδ : γ ≤ δ := by rw [hδdef]; linarith
  have hconj {u : unitary A} {z : A} (hu : ‖(u : A) - 1‖ ≤ ε) (hz : ‖z‖ ≤ r) :
      ‖unitaryConj u z - z‖ ≤ 2 * ε * r := by
    refine (norm_unitaryConj_sub_le u z).trans ?_
    have := mul_le_mul hu hz (norm_nonneg _) hε0
    linarith
  have hd {u : unitary A} {z p : A} (hu : ‖(u : A) - 1‖ ≤ ε) (hz : ‖z‖ ≤ r) (hp : ‖p‖ ≤ γ) :
      ‖-(unitaryConj u z - z) - p‖ ≤ δ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    linarith [hconj hu hz]
  have hd' {u : unitary A} {z : A} (hu : ‖(u : A) - 1‖ ≤ ε) (hz : ‖z‖ ≤ r) :
      ‖unitaryConj u z - z‖ ≤ δ := (hconj hu hz).trans (by rw [hδdef]; linarith)
  have hHt' : Ht = [a, c + p₁, -a + (-(unitaryConj S (a + p₂) - (a + p₂)) - p₂),
      -c + -(unitaryConj S c - c)] := by
    rw [hHt]
    simp only [List.cons.injEq, and_true, true_and]
    constructor <;> abel
  have hHf' : Hf = [a, -c' + (-(unitaryConj S' (c' + p₃) - (c' + p₃)) - p₃),
      -a + (-(unitaryConj S' (a - p₄) - (a - p₄)) - -p₄), -(-c') + (unitaryConj S' c' - c')] := by
    rw [hHf]
    simp only [List.cons.injEq, and_true, true_and]
    refine ⟨by abel, by abel, by abel⟩
  have hCt := expProdDeriv₂_sub_sum_mul_sum_staple a c p₁
    (-(unitaryConj S (a + p₂) - (a + p₂)) - p₂) (-(unitaryConj S c - c))
  have hCf := expProdDeriv₂_sub_sum_mul_sum_staple a (-c')
    (-(unitaryConj S' (c' + p₃) - (c' + p₃)) - p₃) (-(unitaryConj S' (a - p₄) - (a - p₄)) - -p₄)
    (unitaryConj S' c' - c')
  rw [← hHt'] at hCt
  rw [← hHf'] at hCf
  have hEt := norm_stapleCommutator_le (d₂ := p₁)
    (d₄ := -(unitaryConj S c - c)) hra hrc (hγ₁.trans hγδ) (hd hS hr₂ hγ₂)
    (by rw [norm_neg]; exact hd' hS hrc)
  have hEf := norm_stapleCommutator_le (c := -c') (d₄ := unitaryConj S' c' - c') hra
    (by rwa [norm_neg]) (hd hS' hr₃ hγ₃) (hd (p := -p₄) hS' hr₄ (by rwa [norm_neg])) (hd' hS' hrc')
  set Ct := List.expProdDeriv₂ Ht - Ht.sum * Ht.sum
  set Cf := List.expProdDeriv₂ Hf - Hf.sum * Hf.sum
  obtain ⟨Et, hCt₁, hEt₁⟩ : ∃ E : A, Ct = 2 • (a * c - c * a) + E ∧
      ‖E‖ ≤ 14 * r * δ + 6 * δ ^ 2 := ⟨_, hCt, hEt⟩
  obtain ⟨Ef, hCf₁, hEf₁⟩ : ∃ E : A, Cf = 2 • (a * -c' - -c' * a) + E ∧
      ‖E‖ ≤ 14 * r * δ + 6 * δ ^ 2 := ⟨_, hCf, hEf⟩
  have hC : ‖Ct + Cf‖ ≤ 4 * r * γ + 2 * (14 * r * δ + 6 * δ ^ 2) := by
    have e : Ct + Cf = 2 • (a * (c - c') - (c - c') * a) + (Et + Ef) := by
      rw [hCt₁, hCf₁]
      simp only [mul_sub, sub_mul, mul_neg, neg_mul, smul_sub, sub_neg_eq_add]
      abel
    rw [e]
    have hac := norm_mul_sub_mul_le a (c - c')
    have hac' : ‖a‖ * ‖c - c'‖ ≤ r * γ := mul_le_mul hra hγ (norm_nonneg _) hr0
    have h2 : ‖2 • (a * (c - c') - (c - c') * a)‖ ≤ 2 * ‖a * (c - c') - (c - c') * a‖ := by
      rw [two_nsmul, two_mul]
      exact norm_add_le _ _
    linarith [norm_add_le (2 • (a * (c - c') - (c - c') * a)) (Et + Ef), norm_add_le Et Ef]
  have e : -((2 : ℝ)⁻¹ • (ℑ Ct : A)) + Xt + (-((2 : ℝ)⁻¹ • (ℑ Cf : A)) + Xf) =
      -((2 : ℝ)⁻¹ • (ℑ (Ct + Cf) : A)) + (Xt + Xf) := by
    rw [map_add, AddMemClass.coe_add, smul_add]
    abel
  rw [e]
  have hI : ‖(2 : ℝ)⁻¹ • (ℑ (Ct + Cf) : A)‖ ≤ 2⁻¹ * ‖Ct + Cf‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left (imaginaryPart.norm_le (Ct + Cf)) (by norm_num)
  have := norm_add_le (-((2 : ℝ)⁻¹ • (ℑ (Ct + Cf) : A))) (Xt + Xf)
  rw [norm_neg] at this
  linarith [norm_add_le Xt Xf]

/-- `ℑ a⋆ = -ℑ a`. -/
theorem coe_imaginaryPart_star (a : A) : (ℑ (star a) : A) = -(ℑ a : A) := by
  simp only [imaginaryPart_apply_coe, star_star, ← smul_neg, neg_sub]

/-- `ℜ a⋆ = ℜ a`. -/
theorem coe_realPart_star (a : A) : (ℜ (star a) : A) = (ℜ a : A) := by
  simp only [realPart_apply_coe, star_star, add_comm]

/-- For a unitary `u`, `ℜ u - 1 = -½ (u - 1)⋆ (u - 1)`. -/
theorem coe_realPart_sub_one_unitary (u : unitary A) :
    (ℜ (u : A) : A) - 1 = -((2 : ℝ)⁻¹ • (star ((u : A) - 1) * ((u : A) - 1))) := by
  have h : star (u : A) * (u : A) = 1 := Unitary.star_mul_self_of_mem u.2
  rw [realPart_apply_coe, star_sub, star_one, sub_mul, mul_sub, mul_sub, h, mul_one, one_mul,
    one_mul]
  have e : (1 : A) = (2 : ℝ)⁻¹ • (2 : ℝ) • (1 : A) := by
    rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  conv_lhs => rw [e]
  rw [two_smul]
  simp only [smul_sub, smul_add]
  abel_nf

/-- **The real part of a unitary is `1` to second order**: `‖ℜ u - 1‖ ≤ ½ ‖u - 1‖²`. -/
theorem norm_coe_realPart_sub_one_le (u : unitary A) :
    ‖(ℜ (u : A) : A) - 1‖ ≤ 2⁻¹ * ‖(u : A) - 1‖ ^ 2 := by
  rw [coe_realPart_sub_one_unitary, norm_neg, norm_smul, CStarRing.norm_star_mul_self,
    Real.norm_of_nonneg (by norm_num), sq]

end Algebra

/-! ### The staples of a link at a background -/

section Staple

variable {X ι : Type*} [AddCommGroup X] (e : ι → X)

theorem unitaryConj_mul_apply (u v : unitary A) (z : A) :
    unitaryConj (u * v) z = unitaryConj u (unitaryConj v z) := by
  simp only [unitaryConj_apply, Submonoid.coe_mul, star_mul, mul_assoc]

theorem unitaryConj_inv_unitaryConj (u : unitary A) (z : A) :
    unitaryConj u⁻¹ (unitaryConj u z) = z := by
  rw [← unitaryConj_mul_apply, inv_mul_cancel, unitaryConj_apply]
  simp

/-- The covariant difference of `CMP 109 (1.13)` times the spacing:
`ξ ∇^ξ_{W, ν} Y(l) = W(x, ν) Y(l + e ν) W(x, ν)⋆ - Y(l)`. -/
theorem smul_covariantGrad {ξ : ℝ} (hξ : ξ ≠ 0) (U : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → A) (ν : ι) (l : LatticeLink X ι) :
    ξ • covariantGrad e ξ U Y ν l =
      unitaryConj (U ⟨l.site, ν⟩) (Y ⟨l.site + e ν, l.dir⟩) - Y l := by
  rw [covariantGrad_apply, smul_smul, mul_inv_cancel₀ hξ, one_smul, unitaryConj_apply]

theorem isSelfAdjoint_smul_covariantGrad {ξ : ℝ} (hξ : ξ ≠ 0) (U : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) (ν : ι) (l : LatticeLink X ι) :
    IsSelfAdjoint (ξ • covariantGrad e ξ U (fun l ↦ (Y l : A)) ν l) := by
  rw [smul_covariantGrad e hξ]
  exact (isSelfAdjoint_unitaryConj _ (Y _).2).sub (Y l).2

/-- **The linearised transport is the sum of the background generators over `i`**:
`∑ zₖ = i h_w(Y)` (`pathHolonomyDeriv`). -/
theorem sum_backgroundGenerators (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (w : List (ι × Bool)) :
    (backgroundGenerators e W Y x w).sum = I • pathHolonomyDeriv W e Y x w := by
  induction w generalizing x with
  | nil => simp [backgroundGenerators, pathHolonomyDeriv]
  | cons s w ih =>
    rw [backgroundGenerators, pathHolonomyDeriv, List.sum_cons, ← map_list_sum, ih, smul_add,
      unitaryConj_I_smul]

theorem pathHolonomyDeriv_eq_sum {W : LatticeLink X ι → unitary A}
    {Y : LatticeLink X ι → selfAdjoint A} {x : X} {w : List (ι × Bool)} {H : List A}
    (hG : backgroundGenerators e W Y x w = H.map (I • ·)) :
    pathHolonomyDeriv W e Y x w = H.sum := by
  have h := sum_backgroundGenerators e W Y x w
  rw [hG, ← List.smul_sum] at h
  exact smul_right_injective A I_ne_zero h.symm

/-- **The generators have the norms of the field on the links of the path**. -/
theorem sum_norm_backgroundGenerators (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (w : List (ι × Bool)) :
    ((backgroundGenerators e W Y x w).map (‖·‖)).sum =
      ((pathLinks e x w).map fun l ↦ ‖(Y l : A)‖).sum := by
  induction w generalizing x with
  | nil => simp [backgroundGenerators]
  | cons s w ih =>
    rw [backgroundGenerators, pathLinks_cons, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, List.map_map, ← ih]
    have h : (fun z : A ↦ ‖z‖) ∘ unitaryConj (stepTransport e W x s) = fun z ↦ ‖z‖ :=
      funext fun z ↦ norm_unitaryConj_apply _ z
    rw [h, norm_smul, Complex.norm_I, one_mul]
    congr 1
    obtain ⟨μ, _ | _⟩ := s <;>
      simp [stepTransportDeriv, stepLink, norm_neg, norm_unitaryConj_apply]

/-- **The generators of the staple along `+ν`** at a background `W`: with `a = Y(x, μ)`,
`c = Y(x, ν)`, `S` the transport of `W` around the staple, the generators are `i Hₖ` with
`H = (a, c + ξ ∇_μ Y_ν(x), -S (a + ξ ∇_ν Y_μ(x)) S⋆, -S c S⋆)`. -/
theorem backgroundGenerators_stapleWord_true {ξ : ℝ} (hξ : ξ ≠ 0)
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A) (x : X) (μ ν : ι) :
    backgroundGenerators e W Y x (stapleWord μ ν true) =
      [(Y ⟨x, μ⟩ : A), (Y ⟨x, ν⟩ : A) + ξ • covariantGrad e ξ W (fun l ↦ (Y l : A)) μ ⟨x, ν⟩,
        -unitaryConj (pathHolonomy e W x (stapleWord μ ν true))
          ((Y ⟨x, μ⟩ : A) + ξ • covariantGrad e ξ W (fun l ↦ (Y l : A)) ν ⟨x, μ⟩),
        -unitaryConj (pathHolonomy e W x (stapleWord μ ν true)) (Y ⟨x, ν⟩ : A)].map (I • ·) := by
  have s₁ : x + e μ + e ν - e μ = x + e ν := by abel
  have s₂ : x + e ν - e ν = x := by abel
  rw [smul_covariantGrad e hξ, smul_covariantGrad e hξ]
  simp only [backgroundGenerators, pathHolonomy, stapleWord, stepTarget, ↓reduceIte,
    Bool.false_eq_true, Bool.not_true, List.map_cons, List.map_nil, stepTransportDeriv,
    stepTransport, map_neg, s₁, s₂, add_sub_cancel, unitaryConj_I_smul, smul_neg, mul_one]
  simp only [← unitaryConj_mul_apply, List.cons.injEq, and_true, true_and]
  congr 4
  group

/-- **The generators of the staple along `-ν`** at a background `W`: with `a = Y(x, μ)`,
`V = W(x - e ν, ν)`, `c′ = V⋆ Y(x - e ν, ν) V`, `S′` the transport of `W` around the staple, the
generators are `i Hₖ` with `H = (a, -S′ (c′ + V⋆ ξ ∇_μ Y_ν(x - e ν) V) S′⋆,
-S′ (a - V⋆ ξ ∇_ν Y_μ(x - e ν) V) S′⋆, S′ c′ S′⋆)`. -/
theorem backgroundGenerators_stapleWord_false {ξ : ℝ} (hξ : ξ ≠ 0)
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A) (x : X) (μ ν : ι) :
    backgroundGenerators e W Y x (stapleWord μ ν false) =
      [(Y ⟨x, μ⟩ : A),
        -unitaryConj (pathHolonomy e W x (stapleWord μ ν false))
          (unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (Y ⟨x - e ν, ν⟩ : A) + unitaryConj (W ⟨x - e ν, ν⟩)⁻¹
            (ξ • covariantGrad e ξ W (fun l ↦ (Y l : A)) μ ⟨x - e ν, ν⟩)),
        -unitaryConj (pathHolonomy e W x (stapleWord μ ν false))
          ((Y ⟨x, μ⟩ : A) - unitaryConj (W ⟨x - e ν, ν⟩)⁻¹
            (ξ • covariantGrad e ξ W (fun l ↦ (Y l : A)) ν ⟨x - e ν, μ⟩)),
        unitaryConj (pathHolonomy e W x (stapleWord μ ν false))
          (unitaryConj (W ⟨x - e ν, ν⟩)⁻¹ (Y ⟨x - e ν, ν⟩ : A))].map (I • ·) := by
  have s₁ : x + e μ - e ν - e μ = x - e ν := by abel
  have s₂ : x - e ν + e μ = x + e μ - e ν := by abel
  have s₃ : x - e ν + e ν = x := by abel
  have ha : (Y ⟨x, μ⟩ : A) = unitaryConj (W ⟨x - e ν, ν⟩)⁻¹
      (unitaryConj (W ⟨x - e ν, ν⟩) (Y ⟨x, μ⟩ : A)) :=
    (unitaryConj_inv_unitaryConj _ _).symm
  rw [smul_covariantGrad e hξ, smul_covariantGrad e hξ, ← map_add]
  nth_rw 2 [ha]
  rw [← map_sub]
  simp only [backgroundGenerators, pathHolonomy, stapleWord, stepTarget, ↓reduceIte,
    Bool.false_eq_true, Bool.not_false, List.map_cons, List.map_nil, stepTransportDeriv,
    stepTransport, map_neg, s₁, s₂, s₃, add_sub_cancel, sub_sub_cancel, unitaryConj_I_smul,
    smul_neg, mul_one]
  simp only [← unitaryConj_mul_apply, List.cons.injEq, and_true, true_and]
  refine ⟨by congr 4; group, by congr 4; group, by congr 3; group⟩

/-- **The basic estimate for the two staples of a link in one direction** (T. Bałaban, CMP 99
(1985), 75, (1.44)–(1.53), for the staples of the link `⟨x, μ⟩` along `±ν`). Let `Ξ` contain the
sites `x`, `x + e μ`, `x ± e ν`, `x + e μ - e ν`; let the twisting field `Y` be at most `r` on
the links with site in `Ξ`, its covariant differences times the spacing at most `γ` there, and
the two staple transports of `W` within `ε` of `1`. Then the imaginary parts of the staple
transports of `exp (i Y) W` differ from those of `W` by the linearised transports
`h_w(Y)` (`pathHolonomyDeriv`) up to `256 r³ / 9 + 16 r ε + 2 r γ + 14 r δ + 6 δ²`,
`δ = γ + 2 ε r` (`norm_imaginaryPart_staplePair_sub_le`). -/
theorem norm_staplePair_twistField_sub_le {ξ : ℝ} (hξ : ξ ≠ 0) (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) (x : X) (μ ν : ι) {Ξ : Set X}
    (hΞ : x ∈ Ξ ∧ x + e μ ∈ Ξ ∧ x + e ν ∈ Ξ ∧ x - e ν ∈ Ξ ∧ x + e μ - e ν ∈ Ξ)
    {r γ ε : ℝ} (hr : 4 * r ≤ 1) (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖(Y l' : A)‖ ≤ r)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      |ξ| * ‖covariantGrad e ξ W (fun l ↦ (Y l : A)) ν l'‖ ≤ γ)
    (hS : ∀ b, ‖((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) - 1‖ ≤ ε) :
    ‖∑ b : Bool, ((ℑ ((pathHolonomy e (twistField W Y) x (stapleWord μ ν b) : unitary A) : A) :
        A) - ℑ ((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) -
        pathHolonomyDeriv W e Y x (stapleWord μ ν b))‖ ≤
      256 / 9 * r ^ 3 + 16 * r * ε + 2 * r * γ + 14 * r * (γ + 2 * ε * r) +
        6 * (γ + 2 * ε * r) ^ 2 := by
  obtain ⟨hx, hxμ, hxν, hxν', hxμν⟩ := hΞ
  have s₂ : x - e ν + e μ = x + e μ - e ν := by abel
  have s₃ : x - e ν + e ν = x := by abel
  set V := W ⟨x - e ν, ν⟩
  have hU (b : Bool) : ((pathHolonomy e (twistField W Y) x (stapleWord μ ν b) : unitary A) : A) =
      (((backgroundGenerators e W Y x (stapleWord μ ν b))).map NormedSpace.exp).prod *
        ((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) := by
    have h := coe_pathHolonomy_twistField e W Y 1 x (stapleWord μ ν b)
    rw [one_smul] at h
    rw [h]
    simp [List.expProd]
  have hGt := backgroundGenerators_stapleWord_true e hξ W Y x μ ν
  have hGf := backgroundGenerators_stapleWord_false e hξ W Y x μ ν
  rw [Fintype.sum_bool, hU, hU, pathHolonomyDeriv_eq_sum e hGt, pathHolonomyDeriv_eq_sum e hGf,
    hGt, hGf]
  have hgr {ν' : ι} {l' : LatticeLink X ι} (hl' : l'.site ∈ Ξ) :
      ‖ξ • covariantGrad e ξ W (fun l ↦ (Y l : A)) ν' l'‖ ≤ γ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact hg ν' l' hl'
  refine norm_imaginaryPart_staplePair_sub_le _ _ (Y ⟨x, μ⟩).2 (Y ⟨x, ν⟩).2
    (isSelfAdjoint_unitaryConj _ (Y _).2) (isSelfAdjoint_smul_covariantGrad e hξ W Y _ _)
    (isSelfAdjoint_smul_covariantGrad e hξ W Y _ _)
    (isSelfAdjoint_unitaryConj _ (isSelfAdjoint_smul_covariantGrad e hξ W Y _ _))
    (isSelfAdjoint_unitaryConj _ (isSelfAdjoint_smul_covariantGrad e hξ W Y _ _)) hr
    (hY _ hx) (hY _ hx) (by rw [norm_unitaryConj_apply]; exact hY _ hxν') ?_ ?_ ?_ ?_
    (hgr hx) (hgr hx) (by rw [norm_unitaryConj_apply]; exact hgr hxν')
    (by rw [norm_unitaryConj_apply]; exact hgr hxν') ?_ (hS true) (hS false) rfl rfl
  · rw [smul_covariantGrad e hξ, add_sub_cancel, norm_unitaryConj_apply]
    exact hY _ hxμ
  · rw [smul_covariantGrad e hξ, add_sub_cancel, norm_unitaryConj_apply]
    exact hY _ hxν
  · rw [← map_add, norm_unitaryConj_apply, smul_covariantGrad e hξ, add_sub_cancel,
      norm_unitaryConj_apply]
    exact hY _ (by simpa [s₂] using hxμν)
  · have e₄ : (Y ⟨x, μ⟩ : A) - unitaryConj V⁻¹
        (ξ • covariantGrad e ξ W (fun l ↦ (Y l : A)) ν ⟨x - e ν, μ⟩) =
        unitaryConj V⁻¹ (Y ⟨x - e ν, μ⟩ : A) := by
      rw [smul_covariantGrad e hξ, map_sub]
      simp only [s₃]
      rw [unitaryConj_inv_unitaryConj]
      abel
    rw [e₄, norm_unitaryConj_apply]
    exact hY _ hxν'
  · have e₅ : (Y ⟨x, ν⟩ : A) - unitaryConj V⁻¹ (Y ⟨x - e ν, ν⟩ : A) =
        unitaryConj V⁻¹ (ξ • covariantGrad e ξ W (fun l ↦ (Y l : A)) ν ⟨x - e ν, ν⟩) := by
      rw [smul_covariantGrad e hξ, map_sub]
      simp only [s₃]
      rw [unitaryConj_inv_unitaryConj]
    rw [e₅, norm_unitaryConj_apply]
    exact hgr hxν'

end Staple

/-! ### Plaquettes and staples -/

section Plaquette

variable {X ι : Type*} [AddCommGroup X] (e : ι → X)

/-- **The transports of the generators of a link's staples by a field are the conjugates of
plaquette transports or of their inverses**: the staple of `⟨x, μ⟩` along `+ν` is the square
`x → x + e μ → x + e μ + e ν → x + e ν → x`, along `-ν` the conjugate by `W(x - e ν, ν)` of the
inverse of the square at `x - e ν`. -/
theorem pathHolonomy_stapleWord {G : Type*} [Group G] (W : LatticeLink X ι → G) (x : X)
    (μ ν : ι) :
    pathHolonomy e W x (stapleWord μ ν true) = squareHolonomy e W x μ ν ∧
      pathHolonomy e W x (stapleWord μ ν false) =
        (W ⟨x - e ν, ν⟩)⁻¹ * (squareHolonomy e W (x - e ν) μ ν)⁻¹ * W ⟨x - e ν, ν⟩ := by
  have s₁ : x + e μ - e ν - e μ = x - e ν := by abel
  have s₂ : x - e ν + e μ = x + e μ - e ν := by abel
  have s₃ : x - e ν + e ν = x := by abel
  refine ⟨by rw [squareHolonomy_eq_pathHolonomy]; rfl, ?_⟩
  simp only [pathHolonomy, stapleWord, stepTarget, stepTransport, ↓reduceIte,
    Bool.false_eq_true, Bool.not_false, squareHolonomy, s₁, s₂, s₃, mul_one]
  group

/-- **The staple transports of a field with small plaquettes are near `1`**: if the plaquettes
at `x` and `x - e ν` are within `ε` of `1`, so are the two staple transports of `⟨x, μ⟩` along
`±ν`. -/
theorem norm_pathHolonomy_stapleWord_sub_one_le [LinearOrder ι] (W : LatticeLink X ι → unitary A)
    (x : X) (μ ν : ι) {ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ p : LatticePlaquette X ι, (p.site = x ∨ p.site = x - e ν) →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ ε) (b : Bool) :
    ‖((pathHolonomy e W x (stapleWord μ ν b) : unitary A) : A) - 1‖ ≤ ε := by
  have hsq (y : X) (hy : y = x ∨ y = x - e ν) :
      ‖((squareHolonomy e W y μ ν : unitary A) : A) - 1‖ ≤ ε := by
    rcases lt_trichotomy μ ν with h | rfl | h
    · exact hp ⟨y, μ, ν, h⟩ hy
    · have h1 : squareHolonomy e W y μ μ = 1 := by simp [squareHolonomy]
      rw [h1, OneMemClass.coe_one, sub_self, norm_zero]
      exact hε
    · have h1 : squareHolonomy e W y μ ν = (squareHolonomy e W y ν μ)⁻¹ := by
        simp only [squareHolonomy]
        group
      rw [h1, CStarRing.norm_coe_unitary_inv_sub_one]
      exact hp ⟨y, ν, μ, h⟩ hy
  obtain ⟨ht, hf⟩ := pathHolonomy_stapleWord e W x μ ν
  cases b
  · rw [hf, CStarRing.norm_coe_unitary_inv_mul_mul_sub_one,
      CStarRing.norm_coe_unitary_inv_sub_one]
    exact hsq _ (Or.inr rfl)
  · rw [ht]
    exact hsq _ (Or.inl rfl)

/-- **The plaquettes of a twisted field at a general background** (T. Bałaban, CMP 99 (1985), 75,
(1.141), here at any background `W`; (1.21), (1.43), (1.47)): for a self-adjoint field `Y`,
`‖U(∂p) - 1‖ ≤ ‖W(∂p) - 1‖ + ‖h_p(Y)‖ + (e^{s} - 1 - s)` for `U = exp (i Y) W`, where
`h_p(Y)` is the linearised transport of `W` around `p` in the direction `Y` (`pathHolonomyDeriv`,
the covariant curl `η² (D_W A)(p)` for `Y = η A`) and `s` the sum of `‖Y‖` over the four links
of `p`. -/
theorem norm_plaquetteHolonomy_twistField_sub_one_le [LinearOrder ι]
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) :
    ‖((plaquetteHolonomy e (twistField W Y) p : unitary A) : A) - 1‖ ≤
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ +
        ‖pathHolonomyDeriv W e Y p.site (squareWord p)‖ +
        (Real.exp ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖(Y l : A)‖).sum - 1 -
          ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖(Y l : A)‖).sum) := by
  set G := backgroundGenerators e W Y p.site (squareWord p)
  have hU := coe_plaquetteHolonomy_twistField e W Y 1 p
  rw [one_smul] at hU
  have hE : List.expProd G 1 = (G.map NormedSpace.exp).prod := by simp [List.expProd]
  have hσ : (G.map (‖·‖)).sum =
      ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖(Y l : A)‖).sum :=
    sum_norm_backgroundGenerators e W Y _ _
  have hG : ‖G.sum‖ = ‖pathHolonomyDeriv W e Y p.site (squareWord p)‖ := by
    rw [sum_backgroundGenerators, norm_smul, Complex.norm_I, one_mul]
  have e₁ : ((plaquetteHolonomy e (twistField W Y) p : unitary A) : A) - 1 =
      ((G.map NormedSpace.exp).prod - 1) * ((plaquetteHolonomy e W p : unitary A) : A) +
        (((plaquetteHolonomy e W p : unitary A) : A) - 1) := by
    rw [hU, hE]
    noncomm_ring
  have h₁ : ‖(G.map NormedSpace.exp).prod - 1‖ ≤ ‖G.sum‖ +
      ‖(G.map NormedSpace.exp).prod - 1 - G.sum‖ := by
    calc ‖(G.map NormedSpace.exp).prod - 1‖ = ‖G.sum + ((G.map NormedSpace.exp).prod - 1 -
          G.sum)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have h₂ := NormedSpace.norm_prod_exp_sub_one_sub_sum_le G
  rw [e₁, hσ.symm]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mul_coe_unitary, ← hG]
  linarith

/-- **The covariant curl of a plaquette by covariant differences**: for `p` at `x` with
directions `μ < ν`, `h_p(Y) = ξ ∇_μ Y_ν(x) - ξ ∇_ν Y_μ(x)` up to the conjugation by the plaquette
transport `S` of `W`, so `‖h_p(Y)‖ ≤ 2 γ + 4 ε r` if `|ξ|` times the covariant differences at `x`
are at most `γ`, `Y` at most `r` at `x` and `x + e ν`, and `‖S - 1‖ ≤ ε`. -/
theorem norm_pathHolonomyDeriv_squareWord_le [LinearOrder ι] {ξ : ℝ} (hξ : ξ ≠ 0)
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
    (p : LatticePlaquette X ι) {Ξ : Set X} (hx : p.site ∈ Ξ) (hxν : p.site + e p.dir2 ∈ Ξ)
    {r γ ε : ℝ} (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖(Y l' : A)‖ ≤ r)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      |ξ| * ‖covariantGrad e ξ W (fun l ↦ (Y l : A)) ν l'‖ ≤ γ)
    (hp : ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ ε) :
    ‖pathHolonomyDeriv W e Y p.site (squareWord p)‖ ≤ 2 * γ + 4 * ε * r := by
  have hw : squareWord p = stapleWord p.dir1 p.dir2 true := rfl
  have hS : pathHolonomy e W p.site (stapleWord p.dir1 p.dir2 true) = plaquetteHolonomy e W p :=
    (pathHolonomy_stapleWord e W p.site p.dir1 p.dir2).1
  have hG := backgroundGenerators_stapleWord_true e hξ W Y p.site p.dir1 p.dir2
  have ha₂ : ‖(Y ⟨p.site, p.dir1⟩ : A) +
      ξ • covariantGrad e ξ W (fun l ↦ (Y l : A)) p.dir2 ⟨p.site, p.dir1⟩‖ ≤ r := by
    rw [smul_covariantGrad e hξ, add_sub_cancel, norm_unitaryConj_apply]
    exact hY _ hxν
  rw [hw, pathHolonomyDeriv_eq_sum e hG, hS]
  set S := plaquetteHolonomy e W p
  set a : A := (Y ⟨p.site, p.dir1⟩ : A)
  set c : A := (Y ⟨p.site, p.dir2⟩ : A)
  set p₁ := ξ • covariantGrad e ξ W (fun l ↦ (Y l : A)) p.dir1 ⟨p.site, p.dir2⟩
  set p₂ := ξ • covariantGrad e ξ W (fun l ↦ (Y l : A)) p.dir2 ⟨p.site, p.dir1⟩
  have e₁ : [a, c + p₁, -unitaryConj S (a + p₂), -unitaryConj S c].sum =
      p₁ - p₂ - (unitaryConj S (a + p₂) - (a + p₂)) - (unitaryConj S c - c) := by
    simp only [List.sum_cons, List.sum_nil]
    abel
  have hε : 0 ≤ ε := (norm_nonneg _).trans hp
  have hp₁ : ‖p₁‖ ≤ γ := by rw [norm_smul, Real.norm_eq_abs]; exact hg _ _ hx
  have hp₂ : ‖p₂‖ ≤ γ := by rw [norm_smul, Real.norm_eq_abs]; exact hg _ _ hx
  have hc : ‖c‖ ≤ r := hY _ hx
  have h₁ := norm_unitaryConj_sub_le S (a + p₂)
  have h₂ := norm_unitaryConj_sub_le S c
  have k₁ := mul_le_mul hp ha₂ (norm_nonneg _) hε
  have k₂ := mul_le_mul hp hc (norm_nonneg _) hε
  have t₁ := norm_sub_le (p₁ - p₂ - (unitaryConj S (a + p₂) - (a + p₂))) (unitaryConj S c - c)
  have t₂ := norm_sub_le (p₁ - p₂) (unitaryConj S (a + p₂) - (a + p₂))
  have t₃ := norm_sub_le p₁ p₂
  rw [e₁]
  linarith

end Plaquette

/-! ### The current of a twisted field -/

section Current

variable {X ι : Type*} [AddCommGroup X] (e : ι → X) [Fintype ι]

/-- **The covariant curl-curl** read through the staples (the term `i η² D⋆_{U₀} D_{U₀} A` of
T. Bałaban, CMP 99 (1985), 75, (1.54), in the normalisation of the current `current`): at the
link `l`, `ξ⁻³ ∑_{ν, ±} h_w(Y)`, `h_w` the linearised transport of `W` in the direction `Y`
(`pathHolonomyDeriv`) around the staple `w` of `l` along `±ν`, read from the site of `l` along
`l` first. -/
noncomputable def covariantCurlCurl (ξ : ℝ) (W : LatticeLink X ι → unitary A)
    (Y : LatticeLink X ι → selfAdjoint A) (l : LatticeLink X ι) : A :=
  (ξ ^ 3)⁻¹ • ∑ ν, ∑ b : Bool, pathHolonomyDeriv W e Y l.site (stapleWord l.dir ν b)

/-- **The basic estimate** (T. Bałaban, CMP 99 (1985), 75, (1.54), for the current of CMP 109
(1.8), `J = D⋆ ξ⁻² π Im ∂U`, `current`). Let `Ξ` contain the sites `x`, `x + e μ`, `x ± e ν`,
`x + e μ - e ν` of the staples of the link `l = ⟨x, μ⟩` for every `ν`; let the twisting field `Y`
be at most `r ≤ 1/4` on the links with site in `Ξ`, `|ξ|` times its covariant differences at
most `γ` there, and the staple transports of the background `W` at `l` within `ε` of `1`. Then

`‖J(exp (i Y) W)(l) - J(W)(l) - π ξ⁻³ ∑_{ν, ±} h(Y)‖ ≤`
`|ξ|⁻³ ‖π‖ d (256 r³ / 9 + 16 r ε + 2 r γ + 14 r δ + 6 δ²)`, `δ = γ + 2 ε r`,

`d = #ι`. In Bałaban's scaling on `Ω_j` (`Y = η A`, `ξ = η`, `r = α₂ η (L^j η)⁻¹`,
`γ = α₂ η² (L^j η)⁻²`, `ε = α₀ η² (L^j η)⁻²`) the right side is
`O(α₂ |∇ A| + α₂³ + α₀ α₂) (L^j η)⁻³`, the error terms of (1.54); the term `α₂²` that a
first-order bound would give is absent because the commutators of the two staples along `±ν`
cancel up to a covariant difference (`norm_imaginaryPart_staplePair_sub_le`). -/
theorem norm_current_twistField_sub_sub_le (proj : A →L[ℂ] A) {ξ : ℝ} (hξ : ξ ≠ 0)
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
    (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    {r γ ε : ℝ} (hr : 4 * r ≤ 1) (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖(Y l' : A)‖ ≤ r)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      |ξ| * ‖covariantGrad e ξ W (fun l ↦ (Y l : A)) ν l'‖ ≤ γ)
    (hS : ∀ ν b, ‖((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤ ε) :
    ‖current e proj ξ (twistField W Y) l - current e proj ξ W l -
        proj (covariantCurlCurl e ξ W Y l)‖ ≤
      |ξ ^ 3|⁻¹ * (‖proj‖ * (Fintype.card ι * (256 / 9 * r ^ 3 + 16 * r * ε + 2 * r * γ +
        14 * r * (γ + 2 * ε * r) + 6 * (γ + 2 * ε * r) ^ 2))) := by
  set K := 256 / 9 * r ^ 3 + 16 * r * ε + 2 * r * γ + 14 * r * (γ + 2 * ε * r) +
    6 * (γ + 2 * ε * r) ^ 2
  have key : current e proj ξ (twistField W Y) l - current e proj ξ W l -
      proj (covariantCurlCurl e ξ W Y l) = (ξ ^ 3)⁻¹ • ∑ ν, proj (∑ b : Bool,
        ((ℑ ((pathHolonomy e (twistField W Y) l.site (stapleWord l.dir ν b) : unitary A) : A) :
          A) - ℑ ((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) -
          pathHolonomyDeriv W e Y l.site (stapleWord l.dir ν b))) := by
    simp only [current_unitary, covariantCurlCurl, ContinuousLinearMap.map_smul_of_tower, map_sum,
      map_sub, Finset.sum_sub_distrib, smul_sub]
  rw [key, norm_smul, norm_inv, Real.norm_eq_abs]
  gcongr
  refine (norm_sum_le _ _).trans ?_
  have hν (ν : ι) : ‖proj (∑ b : Bool,
      ((ℑ ((pathHolonomy e (twistField W Y) l.site (stapleWord l.dir ν b) : unitary A) : A) :
        A) - ℑ ((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) -
        pathHolonomyDeriv W e Y l.site (stapleWord l.dir ν b)))‖ ≤ ‖proj‖ * K :=
    (proj.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_staplePair_twistField_sub_le e hξ W Y l.site l.dir ν (hΞ ν) hr hY hg (hS ν))
      (norm_nonneg _))
  refine (Finset.sum_le_sum fun ν _ ↦ hν ν).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

/-- **The a priori bound (1.55) on the covariant curl-curl** (CMP 99 (1985), 75, (1.55)): by the
basic estimate, `π ξ⁻³ ∑ h(Y)` (Bałaban's `D⋆_{U₀} D_{U₀} A = J`) is bounded by the currents of
`W` and of `exp (i Y) W` up to the error of `norm_current_twistField_sub_sub_le`; for `W` and
`exp (i Y) W` in `𝔘_k({Ω_j}, α₀)` this is (1.55). -/
theorem norm_proj_covariantCurlCurl_le (proj : A →L[ℂ] A) {ξ : ℝ} (hξ : ξ ≠ 0)
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
    (l : LatticeLink X ι) {Ξ : Set X}
    (hΞ : ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧ l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧
      l.site + e l.dir - e ν ∈ Ξ)
    {r γ ε : ℝ} (hr : 4 * r ≤ 1) (hY : ∀ l' : LatticeLink X ι, l'.site ∈ Ξ → ‖(Y l' : A)‖ ≤ r)
    (hg : ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ →
      |ξ| * ‖covariantGrad e ξ W (fun l ↦ (Y l : A)) ν l'‖ ≤ γ)
    (hS : ∀ ν b, ‖((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤ ε) :
    ‖proj (covariantCurlCurl e ξ W Y l)‖ ≤
      ‖current e proj ξ (twistField W Y) l‖ + ‖current e proj ξ W l‖ +
        |ξ ^ 3|⁻¹ * (‖proj‖ * (Fintype.card ι * (256 / 9 * r ^ 3 + 16 * r * ε + 2 * r * γ +
          14 * r * (γ + 2 * ε * r) + 6 * (γ + 2 * ε * r) ^ 2))) := by
  have h := norm_current_twistField_sub_sub_le e proj hξ W Y l hΞ hr hY hg hS
  have e₁ : proj (covariantCurlCurl e ξ W Y l) = current e proj ξ (twistField W Y) l -
      current e proj ξ W l - (current e proj ξ (twistField W Y) l - current e proj ξ W l -
        proj (covariantCurlCurl e ξ W Y l)) := by abel
  rw [e₁]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_sub_le (current e proj ξ (twistField W Y) l) (current e proj ξ W l)]

end Current

/-! ### The regularity class of a domain sequence -/

section Domain

variable {X ι : Type*} [AddCommGroup X] (e : ι → X) [Fintype ι] [LinearOrder ι]

theorem scaled_basicEstimate_le {α₀ α₂ q : ℝ} (hα₂ : 0 ≤ α₂) (hα₀ : 0 ≤ α₀) (hα₀' : α₀ ≤ 1 / 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    256 / 9 * (α₂ * q) ^ 3 + 16 * (α₂ * q) * (α₀ * q ^ 2) + 2 * (α₂ * q) * (α₂ * q ^ 2) +
        14 * (α₂ * q) * (α₂ * q ^ 2 + 2 * (α₀ * q ^ 2) * (α₂ * q)) +
        6 * (α₂ * q ^ 2 + 2 * (α₀ * q ^ 2) * (α₂ * q)) ^ 2 ≤
      q ^ 3 * (α₂ * (29 * α₂ ^ 2 + 54 * α₂ + 16 * α₀)) := by
  set δ := α₂ * q ^ 2 + 2 * (α₀ * q ^ 2) * (α₂ * q) with hδ
  have hαq : 2 * α₀ * q ≤ 1 := by nlinarith
  have hδ1 : δ ≤ 2 * (α₂ * q ^ 2) := by
    have : 2 * (α₀ * q ^ 2) * (α₂ * q) ≤ α₂ * q ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hαq (mul_nonneg hα₂ (sq_nonneg q))
      nlinarith
    linarith
  have hδ0 : 0 ≤ δ := by positivity
  have hq43 : q ^ 4 ≤ q ^ 3 := pow_le_pow_of_le_one hq0 hq1 (by norm_num)
  have t₁ : 14 * (α₂ * q) * δ ≤ 14 * (α₂ * q) * (2 * (α₂ * q ^ 2)) :=
    mul_le_mul_of_nonneg_left hδ1 (by positivity)
  have t₂ : 6 * δ ^ 2 ≤ 6 * (2 * (α₂ * q ^ 2)) ^ 2 := by gcongr
  have t₃ : α₂ ^ 2 * q ^ 4 ≤ α₂ ^ 2 * q ^ 3 := mul_le_mul_of_nonneg_left hq43 (sq_nonneg _)
  have t₄ : 0 ≤ α₂ ^ 3 * q ^ 3 := by positivity
  nlinarith

omit [Fintype ι] in
/-- **The first three corners of a plaquette meeting `Ω`** lie in every set `Ξ` containing the
end points and the staple sites `x ± e ν`, `x + e μ - e ν` of the links `⟨x, μ⟩` meeting `Ω`: a
corner of the plaquette in `Ω` is an end point of one of its links. -/
theorem LatticePlaquette.Meets.mem_of_staples {Ω Ξ : Set X}
    (hΞ : ∀ l : LatticeLink X ι, l.Meets e Ω → ∀ ν, l.site ∈ Ξ ∧ l.site + e l.dir ∈ Ξ ∧
      l.site + e ν ∈ Ξ ∧ l.site - e ν ∈ Ξ ∧ l.site + e l.dir - e ν ∈ Ξ)
    {p : LatticePlaquette X ι} (hp : p.Meets e Ω) :
    p.site ∈ Ξ ∧ p.site + e p.dir1 ∈ Ξ ∧ p.site + e p.dir2 ∈ Ξ := by
  rcases hp with h | h | h | h
  · obtain ⟨h₁, h₂, h₃, -, -⟩ := hΞ ⟨p.site, p.dir1⟩ (Or.inl h) p.dir2
    exact ⟨h₁, h₂, h₃⟩
  · obtain ⟨h₁, h₂, h₃, -, -⟩ := hΞ ⟨p.site, p.dir1⟩ (Or.inr h) p.dir2
    exact ⟨h₁, h₂, h₃⟩
  · obtain ⟨h₁, h₂, h₃, -, -⟩ := hΞ ⟨p.site, p.dir2⟩ (Or.inr h) p.dir1
    exact ⟨h₁, h₃, h₂⟩
  · obtain ⟨h₁, -, -, h₄, h₅⟩ := hΞ ⟨p.site + e p.dir1, p.dir2⟩ (Or.inr h) p.dir1
    have s₁ : p.site + e p.dir1 - e p.dir1 = p.site := by abel
    have s₂ : p.site + e p.dir1 + e p.dir2 - e p.dir1 = p.site + e p.dir2 := by abel
    exact ⟨s₁ ▸ h₄, h₁, s₂ ▸ h₅⟩

/-- **Proposition 7 of CMP 99 (1985), 75 (§G), the regularity half of (1.144)**: a background in
the class `𝔘_k({Ω_j}, α₀)` on a region `R ⊆ Ω_0` twisted by a field `Y = η A` regular at the
scales of the domains, (1.140), is in `𝔘_k({Ω_j}, α₀ + 3 α₂)` on `R` (read in CMP 99's form "for
every `j ≤ k`", `mem_domainRegularSet_iff`). Here the bounds on `W` and `Y` are taken on sets
`Ξ_j` containing the staple sites of the links meeting `Ω_j` (`hΞ`): on `Ξ_j`,
`‖Y‖ ≤ α₂ L^{-j}` (`L^j η |A| ≤ α₂`), `|η| ‖∇_W^η Y‖ ≤ α₂ L^{-2j}` (`(L^j η)² |∇ A| ≤ α₂`) and
the plaquettes of `W` within `α₀ L^{-2j}` of `1`, and on the links meeting `Ω_j` the covariant
curl-curl `‖π ξ⁻³ ∑ h(Y)‖ ≤ α₂ (L^j η)⁻³` (`(L^j η)³ |D⋆ D A| ≤ α₂`). The smallness conditions
are `α₀ ≤ 1/2`, `4 α₀ + 12 α₂ ≤ 1` and `‖π‖ d (29 α₂² + 54 α₂ + 16 α₀) ≤ 1`.

Proof: the plaquettes by (1.141) at the background (`norm_plaquetteHolonomy_twistField_sub_one_le`,
`norm_pathHolonomyDeriv_squareWord_le`), `α₀ + 2 α₂ + 4 α₀ α₂ + 12 α₂²`; the current by the basic
estimate (1.54) (`norm_current_twistField_sub_sub_le`), `α₀ + 2 α₂`; Bałaban has
`α₀ + 2 α₂ + 8 α₂²` and `α₀ + α₂ + 36 d α₂² + 50 d α₂³ + 10 d α₀ α₂`, (1.141)–(1.142). The
paper reads (1.139)–(1.140) on `Ω_j` itself; the staples of a link at the boundary of `Ω_j` reach
outside it, which is why the bounds are asked on `Ξ_j`. -/
theorem twistField_mem_domainRegularSet [DecidableEq X] (proj : A →L[ℂ] A) {η : ℝ} (hη : 0 < η)
    {L k : ℕ} (hL : 1 ≤ L) {Ω : ℕ → Finset X} {R : Set X} (hR : R ⊆ (Ω 0 : Set X))
    {Ξ : ℕ → Set X}
    (hΞ : ∀ j ≤ k, ∀ l : LatticeLink X ι, l.Meets e (Ω j : Set X) → ∀ ν, l.site ∈ Ξ j ∧
      l.site + e l.dir ∈ Ξ j ∧ l.site + e ν ∈ Ξ j ∧ l.site - e ν ∈ Ξ j ∧
      l.site + e l.dir - e ν ∈ Ξ j)
    {W : LatticeLink X ι → unitary A} {Y : LatticeLink X ι → selfAdjoint A} {α₀ α₂ : ℝ}
    (hW : W ∈ domainRegularSet e (current e proj 1) L (fun _ ↦ α₀) (fun _ ↦ α₀) Ω k R)
    (hWΞ : ∀ j ≤ k, ∀ p : LatticePlaquette X ι, p.site ∈ Ξ j →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ α₀ * ((L : ℝ) ^ j)⁻¹ ^ 2)
    (hY : ∀ j ≤ k, ∀ l' : LatticeLink X ι, l'.site ∈ Ξ j →
      ‖(Y l' : A)‖ ≤ α₂ * ((L : ℝ) ^ j)⁻¹)
    (hg : ∀ j ≤ k, ∀ (ν : ι) (l' : LatticeLink X ι), l'.site ∈ Ξ j →
      |η| * ‖covariantGrad e η W (fun l ↦ (Y l : A)) ν l'‖ ≤ α₂ * ((L : ℝ) ^ j)⁻¹ ^ 2)
    (hc : ∀ j ≤ k, ∀ l : LatticeLink X ι, l.Meets e (Ω j : Set X) →
      ‖proj (covariantCurlCurl e η W Y l)‖ ≤ α₂ * ((L : ℝ) ^ j * η)⁻¹ ^ 3)
    (hα₀ : 0 ≤ α₀) (hα₀' : α₀ ≤ 1 / 2) (hα₂ : 0 < α₂) (h₁ : 4 * α₀ + 12 * α₂ ≤ 1)
    (h₂ : ‖proj‖ * Fintype.card ι * (29 * α₂ ^ 2 + 54 * α₂ + 16 * α₀) ≤ 1) :
    twistField W Y ∈ domainRegularSet e
        (current e proj 1) L (fun _ ↦ α₀ + 3 * α₂) (fun _ ↦ α₀ + 3 * α₂) Ω k
      R := by
  have hL0 : 0 < L := hL
  have hW' := (mem_domainRegularSet_iff
    ((antitone_const_mul_levelSpacing_pow hL hα₀ 2).antitoneOn _)
    ((antitone_const_mul_levelSpacing_pow hL hα₀ 3).antitoneOn _) W).1 hW
  refine mem_domainRegularSet_of_forall fun j hj ↦ ?_
  set q : ℝ := ((L : ℝ) ^ j)⁻¹ with hq
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast hL)
  have hq0 : 0 < q := inv_pos.2 (lt_of_lt_of_le one_pos hL1)
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ hL1
  have hr : 4 * (α₂ * q) ≤ 1 := by nlinarith
  refine ⟨fun p hpR hpj ↦ ?_, fun l hlR hlj ↦ ?_⟩
  · -- the plaquettes: (1.141) at the background
    have hp : p.Meets e (Ω j : Set X) := by
      rcases hpj with rfl | hpj
      · exact hpR.mono hR
      · exact hpj
    change _ < (α₀ + 3 * α₂) * q ^ 2
    obtain ⟨hx, hx₁, hx₂⟩ := LatticePlaquette.Meets.mem_of_staples e (hΞ j hj) hp
    have h₀ := norm_plaquetteHolonomy_twistField_sub_one_le e W Y p
    have hW₀ : ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ < α₀ * q ^ 2 :=
      (hW' j hj).1 p hpR (Or.inr hp)
    have hcurl := norm_pathHolonomyDeriv_squareWord_le e hη.ne' W Y p hx hx₂ (hY j hj)
      (hg j hj) (hWΞ j hj p hx)
    have hs : ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖(Y l : A)‖).sum ≤
        4 * (α₂ * q) := by
      have s₁ : p.site + e p.dir1 + e p.dir2 - e p.dir1 = p.site + e p.dir2 := by abel
      have s₂ : p.site + e p.dir2 - e p.dir2 = p.site := by abel
      simp only [squareWord, pathLinks_cons, pathLinks_nil, stepLink, stepTarget, ↓reduceIte,
        Bool.false_eq_true, s₁, s₂, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      linarith [hY j hj ⟨p.site, p.dir1⟩ hx, hY j hj ⟨p.site + e p.dir1, p.dir2⟩ hx₁,
        hY j hj ⟨p.site + e p.dir2, p.dir1⟩ hx₂, hY j hj ⟨p.site, p.dir2⟩ hx]
    have hs0 : 0 ≤ ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖(Y l : A)‖).sum :=
      List.sum_nonneg (by simp)
    have hexp := real_exp_sub_one_sub_le hs0 (hs.trans hr)
    have hsq := pow_le_pow_left₀ hs0 hs 2
    have hq32 : q ^ 3 ≤ q ^ 2 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
    have k₁ : α₀ * α₂ * q ^ 3 ≤ α₀ * α₂ * q ^ 2 :=
      mul_le_mul_of_nonneg_left hq32 (mul_nonneg hα₀ hα₂.le)
    have k₂ : (4 * α₀ + 12 * α₂) * (α₂ * q ^ 2) ≤ 1 * (α₂ * q ^ 2) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    have he : Real.exp ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖(Y l : A)‖).sum - 1 -
        ((pathLinks e p.site (squareWord p)).map fun l ↦ ‖(Y l : A)‖).sum ≤
        3 / 4 * (4 * (α₂ * q)) ^ 2 := by linarith
    have hfin : α₀ * q ^ 2 + (2 * (α₂ * q ^ 2) + 4 * (α₀ * q ^ 2) * (α₂ * q)) +
        3 / 4 * (4 * (α₂ * q)) ^ 2 ≤ (α₀ + 3 * α₂) * q ^ 2 := by nlinarith
    linarith
  · -- the current: the basic estimate (1.54)
    have hl : l.Meets e (Ω j : Set X) := by
      rcases hlj with rfl | hlj
      · exact hlR.mono hR
      · exact hlj
    refine (norm_current_levelSpacing_lt_iff hL0 e proj hη _ j _ l).2 ?_
    have hS : ∀ ν b, ‖((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤
        α₀ * q ^ 2 := fun ν b ↦
      norm_pathHolonomy_stapleWord_sub_one_le e W l.site l.dir ν (by positivity)
        (fun p hp ↦ hWΞ j hj p (by
          obtain ⟨h₁, -, -, h₄, -⟩ := hΞ j hj l hl ν
          rcases hp with hp | hp <;> rw [hp] <;> assumption)) b
    have hb := norm_current_twistField_sub_sub_le e proj hη.ne' W Y l (Ξ := Ξ j)
      (hΞ j hj l hl) hr (hY j hj) (hg j hj) hS
    have hJ := (norm_current_levelSpacing_lt_iff hL0 e proj hη α₀ j W l).1
      ((hW' j hj).2 l hlR (Or.inr hl))
    have hcc := hc j hj l hl
    have hK := scaled_basicEstimate_le hα₂.le hα₀ hα₀' hq0.le hq1
    have hη3 : |η ^ 3|⁻¹ = (η⁻¹) ^ 3 := by
      rw [abs_of_pos (by positivity), inv_pow]
    have hLη : ((L : ℝ) ^ j * η)⁻¹ = q * η⁻¹ := by rw [mul_inv]
    rw [hLη] at hJ hcc ⊢
    rw [hη3] at hb
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hπ := norm_nonneg proj
    have hb' : (η⁻¹) ^ 3 * (‖proj‖ * (Fintype.card ι * (256 / 9 * (α₂ * q) ^ 3 +
        16 * (α₂ * q) * (α₀ * q ^ 2) + 2 * (α₂ * q) * (α₂ * q ^ 2) +
        14 * (α₂ * q) * (α₂ * q ^ 2 + 2 * (α₀ * q ^ 2) * (α₂ * q)) +
        6 * (α₂ * q ^ 2 + 2 * (α₀ * q ^ 2) * (α₂ * q)) ^ 2))) ≤ α₂ * (q * η⁻¹) ^ 3 := by
      have hηi : 0 ≤ (η⁻¹) ^ 3 := by positivity
      have k : ‖proj‖ * (Fintype.card ι * (q ^ 3 * (α₂ * (29 * α₂ ^ 2 + 54 * α₂ + 16 * α₀)))) ≤
          α₂ * q ^ 3 := by
        have := mul_le_mul_of_nonneg_right h₂ (by positivity : (0 : ℝ) ≤ α₂ * q ^ 3)
        nlinarith
      calc _ ≤ (η⁻¹) ^ 3 * (‖proj‖ * (Fintype.card ι *
            (q ^ 3 * (α₂ * (29 * α₂ ^ 2 + 54 * α₂ + 16 * α₀))))) := by gcongr
        _ ≤ (η⁻¹) ^ 3 * (α₂ * q ^ 3) := mul_le_mul_of_nonneg_left k hηi
        _ = α₂ * (q * η⁻¹) ^ 3 := by ring
    have htri := norm_add₃_le (a := current e proj η W l) (b := proj (covariantCurlCurl e η W Y l))
      (c := current e proj η (twistField W Y) l - current e proj η W l -
        proj (covariantCurlCurl e η W Y l))
    have e₃ : current e proj η W l + proj (covariantCurlCurl e η W Y l) +
        (current e proj η (twistField W Y) l - current e proj η W l -
          proj (covariantCurlCurl e η W Y l)) = current e proj η (twistField W Y) l := by abel
    rw [e₃] at htri
    have hpos : 0 ≤ α₂ * (q * η⁻¹) ^ 3 := by positivity
    nlinarith

end Domain

/-! ### Bałaban's `D⋆ ∂U` and the current -/

section Divergence

variable {X ι : Type*} [AddCommGroup X] (e : ι → X) [Fintype ι] [LinearOrder ι]

/-- **Bałaban's `D⋆_U ∂U`** (T. Bałaban, CMP 99 (1985), 75, (1.1)–(1.2), the quantity of (1.9)) at
the link `⟨x, μ⟩`, spacing `η`: `∑_{ν<μ} (D⋆_ν F_{νμ})(x) - ∑_{ν>μ} (D⋆_ν F_{μν})(x)` for the
plaquette field `F_{μν}(y) = U(∂p_{μν}(y))` (`squareHolonomy e U y μ ν`) and the backward covariant
difference `(D⋆_ν G)(x) = η⁻¹ (R(U(x, x - e ν)) G(x - e ν) - G(x))`,
`U(x, x - e ν) = U(x - e ν, ν)⁻¹`. -/
noncomputable def plaquetteDivergence (η : ℝ) (U : LatticeLink X ι → unitary A)
    (l : LatticeLink X ι) : A :=
  η⁻¹ • CubicalCochain.covariantCodiff e
    (fun c ↦ (Unitary.conjStarAlgAut ℂ A
      (U (LatticeLink.equivCubicalCell.symm c))).toAlgEquiv.toLinearEquiv) 1
    (fun c ↦ ((plaquetteHolonomy e U (LatticePlaquette.equivCubicalCell.symm c) : unitary A) : A))
    l.equivCubicalCell

theorem plaquetteDivergence_apply (η : ℝ) (U : LatticeLink X ι → unitary A)
    (l : LatticeLink X ι) :
    plaquetteDivergence e η U l = η⁻¹ • ∑ ν, if ν < l.dir then
      (((U ⟨l.site - e ν, ν⟩)⁻¹ * squareHolonomy e U (l.site - e ν) ν l.dir *
        U ⟨l.site - e ν, ν⟩ : unitary A) : A) -
        ((squareHolonomy e U l.site ν l.dir : unitary A) : A)
    else if l.dir < ν then
      -((((U ⟨l.site - e ν, ν⟩)⁻¹ * squareHolonomy e U (l.site - e ν) l.dir ν *
        U ⟨l.site - e ν, ν⟩ : unitary A) : A) -
        ((squareHolonomy e U l.site l.dir ν : unitary A) : A))
    else 0 := by
  change η⁻¹ • CubicalCochain.covariantCodiff e _ 1 _ l.equivCubicalCell = _
  congr 1
  rw [LatticeLink.equivCubicalCell_apply, CubicalCochain.covariantCodiff_one_apply]
  simp only [LatticePlaquette.equivCubicalCell_symm_plaquetteEquiv,
    LatticeLink.equivCubicalCell_symm_linkEquiv, inv_conjStarAlgAut_smul, plaquetteHolonomy]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rcases lt_trichotomy ν l.dir with h | rfl | h
  · simp [h, unitaryConj_apply, ← Unitary.star_eq_inv,
      Submonoid.coe_mul, Unitary.coe_star]
  · simp
  · simp [h, h.not_gt, unitaryConj_apply, ← Unitary.star_eq_inv,
      Submonoid.coe_mul, Unitary.coe_star]

/-- **`D⋆ ∂U` through the staples**:
`η D⋆ ∂U(⟨x, μ⟩) = ∑_{ν<μ} (S₋ - S₊⁻¹) + ∑_{ν>μ} (S₊ - S₋⁻¹)`, `S_±` the transports of `U`
around the staples of the link along `±ν` (`stapleWord`), the loops of the current. -/
theorem smul_plaquetteDivergence {η : ℝ} (hη : η ≠ 0) (U : LatticeLink X ι → unitary A)
    (l : LatticeLink X ι) :
    η • plaquetteDivergence e η U l = ∑ ν, if ν < l.dir then
      ((pathHolonomy e U l.site (stapleWord l.dir ν false) : unitary A) : A) -
        (((pathHolonomy e U l.site (stapleWord l.dir ν true))⁻¹ : unitary A) : A)
    else if l.dir < ν then
      ((pathHolonomy e U l.site (stapleWord l.dir ν true) : unitary A) : A) -
        (((pathHolonomy e U l.site (stapleWord l.dir ν false))⁻¹ : unitary A) : A)
    else 0 := by
  rw [plaquetteDivergence_apply, smul_smul, mul_inv_cancel₀ hη, one_smul]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  obtain ⟨ht, hf⟩ := pathHolonomy_stapleWord e U l.site l.dir ν
  have hsq : squareHolonomy e U l.site ν l.dir = (squareHolonomy e U l.site l.dir ν)⁻¹ := by
    simp only [squareHolonomy]; group
  have hsq' : squareHolonomy e U (l.site - e ν) ν l.dir =
      (squareHolonomy e U (l.site - e ν) l.dir ν)⁻¹ := by
    simp only [squareHolonomy]; group
  rw [ht, hf]
  split_ifs with h₁ h₂
  · rw [hsq, hsq']
  · rw [neg_sub]
    congr 2
    group
  · rfl

omit [Fintype ι] [LinearOrder ι] in
/-- The staples of a link along its own direction are trivial, for a field in any group. -/
theorem pathHolonomy_stapleWord_self {G : Type*} [Group G] (U : LatticeLink X ι → G) (x : X)
    (μ : ι) (b : Bool) : pathHolonomy e U x (stapleWord μ μ b) = 1 := by
  obtain ⟨ht, hf⟩ := pathHolonomy_stapleWord e U x μ μ
  have h1 (y : X) : squareHolonomy e U y μ μ = 1 := by simp [squareHolonomy]
  cases b
  · rw [hf, h1, inv_one, mul_one, inv_mul_cancel]
  · rw [ht, h1]

/-- **The imaginary part of `η D⋆ ∂U` is `η³` times the current, its real part is second order**:
`‖η D⋆ ∂U - i η³ J‖ ≤ d ε²` for the current `J` with `π = id` (`current`) and staple transports
within `ε` of `1`. The imaginary parts of `S₋ - S₊⁻¹` and `S₊ - S₋⁻¹` are both `Im S₋ + Im S₊`
(`Im u⁻¹ = -Im u` for a unitary), and the real parts are differences of `Re S - 1`, each at most
`ε² / 2` (`norm_coe_realPart_sub_one_le`). -/
theorem norm_smul_plaquetteDivergence_sub_le {η : ℝ} (hη : η ≠ 0)
    (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) {ε : ℝ}
    (hS : ∀ ν b, ‖((pathHolonomy e U l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤ ε) :
    ‖η • plaquetteDivergence e η U l -
        I • (η ^ 3 • current e (ContinuousLinearMap.id ℂ A) η U l)‖ ≤
      Fintype.card ι * ε ^ 2 := by
  have hT := smul_plaquetteDivergence e hη U l
  set S : ι → Bool → unitary A := fun ν b ↦ pathHolonomy e U l.site (stapleWord l.dir ν b)
  set T := η • plaquetteDivergence e η U l
  have hJ : η ^ 3 • current e (ContinuousLinearMap.id ℂ A) η U l =
      ∑ ν, ∑ b : Bool, (ℑ ((S ν b : unitary A) : A) : A) := by
    rw [current_unitary, smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 hη), one_smul]
    rfl
  -- the imaginary part
  have hinv (u : unitary A) : ((u⁻¹ : unitary A) : A) = star (u : A) := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
  have hIm : (ℑ T : A) = ∑ ν, ∑ b : Bool, (ℑ ((S ν b : unitary A) : A) : A) := by
    rw [hT, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Fintype.sum_bool]
    split_ifs with h₁ h₂
    · rw [map_sub, AddSubgroupClass.coe_sub, hinv, coe_imaginaryPart_star]
      abel
    · rw [map_sub, AddSubgroupClass.coe_sub, hinv, coe_imaginaryPart_star]
      abel
    · have hν : ν = l.dir := le_antisymm (not_lt.1 h₂) (not_lt.1 h₁)
      subst hν
      have h0 : (ℑ (1 : A) : A) = 0 := by
        rw [imaginaryPart_eq_zero_iff.2 (IsSelfAdjoint.one A), ZeroMemClass.coe_zero]
      simp [S, pathHolonomy_stapleWord_self, h0]
  -- the real part
  have hRe : ‖(ℜ T : A)‖ ≤ Fintype.card ι * ε ^ 2 := by
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hS l.dir true)
    have hb (ν : ι) (b : Bool) : ‖(ℜ ((S ν b : unitary A) : A) : A) - 1‖ ≤ 2⁻¹ * ε ^ 2 :=
      (norm_coe_realPart_sub_one_le _).trans (by gcongr; exact hS ν b)
    rw [hT, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine (norm_sum_le _ _).trans ?_
    have hc : (Fintype.card ι : ℝ) * ε ^ 2 = ∑ _ν : ι, ε ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hc]
    refine Finset.sum_le_sum fun ν _ ↦ ?_
    split_ifs with h₁ h₂
    · rw [map_sub, AddSubgroupClass.coe_sub, hinv, coe_realPart_star]
      have e₁ : (ℜ ((S ν false : unitary A) : A) : A) - (ℜ ((S ν true : unitary A) : A) : A) =
          ((ℜ ((S ν false : unitary A) : A) : A) - 1) -
            ((ℜ ((S ν true : unitary A) : A) : A) - 1) := by abel
      rw [e₁]
      linarith [norm_sub_le ((ℜ ((S ν false : unitary A) : A) : A) - 1)
        ((ℜ ((S ν true : unitary A) : A) : A) - 1), hb ν false, hb ν true]
    · rw [map_sub, AddSubgroupClass.coe_sub, hinv, coe_realPart_star]
      have e₁ : (ℜ ((S ν true : unitary A) : A) : A) - (ℜ ((S ν false : unitary A) : A) : A) =
          ((ℜ ((S ν true : unitary A) : A) : A) - 1) -
            ((ℜ ((S ν false : unitary A) : A) : A) - 1) := by abel
      rw [e₁]
      linarith [norm_sub_le ((ℜ ((S ν true : unitary A) : A) : A) - 1)
        ((ℜ ((S ν false : unitary A) : A) : A) - 1), hb ν false, hb ν true]
    · simp only [map_zero, ZeroMemClass.coe_zero, norm_zero]
      positivity
  have hdec : T - I • (η ^ 3 • current e (ContinuousLinearMap.id ℂ A) η U l) = (ℜ T : A) := by
    rw [hJ, ← hIm]
    nth_rw 1 [← realPart_add_I_smul_imaginaryPart T]
    abel
  rw [hdec]
  exact hRe

/-- **`D⋆ ∂U` and the current**: `‖D⋆ ∂U - i η² J‖ ≤ η⁻¹ d ε²`. -/
theorem norm_plaquetteDivergence_sub_le {η : ℝ} (hη : 0 < η)
    (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) {ε : ℝ}
    (hS : ∀ ν b, ‖((pathHolonomy e U l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤ ε) :
    ‖plaquetteDivergence e η U l - I • (η ^ 2 • current e (ContinuousLinearMap.id ℂ A) η U l)‖ ≤
      η⁻¹ * (Fintype.card ι * ε ^ 2) := by
  have h := norm_smul_plaquetteDivergence_sub_le e hη.ne' U l hS
  have e₁ : η • plaquetteDivergence e η U l -
      I • (η ^ 3 • current e (ContinuousLinearMap.id ℂ A) η U l) =
      η • (plaquetteDivergence e η U l -
        I • (η ^ 2 • current e (ContinuousLinearMap.id ℂ A) η U l)) := by
    rw [smul_sub, smul_comm η I, smul_smul, pow_succ', mul_comm]
  rw [e₁, norm_smul, Real.norm_of_nonneg hη.le] at h
  rw [inv_mul_eq_div, le_div_iff₀ hη, mul_comm]
  exact h

/-- **The class with `D⋆ ∂U` is in the class with the current** (CMP 99 (1985), 75, (1.9)):
under (1.9) for `α₀` on the plaquettes and links of a region `R ⊆ Ω_0` meeting `Ω_j`, the current
is below `α₀ (1 + d α₀) (L^j η)⁻³`, i.e. at the spacing `L^{-j}` below `α₀ (1 + d α₀)`
(`norm_current_levelSpacing_lt_iff`). -/
theorem mem_domainRegularSet_of_plaquetteDivergence [DecidableEq X] {η : ℝ} (hη : 0 < η)
    {L k : ℕ} (hL : 1 ≤ L) {Ω : ℕ → Finset X} {R : Set X} (hR : R ⊆ (Ω 0 : Set X)) {α₀ : ℝ}
    (hα₀ : 0 ≤ α₀) {U : LatticeLink X ι → unitary A}
    (hp : ∀ j ≤ k, ∀ p : LatticePlaquette X ι, p.Meets e (Ω j : Set X) →
      ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ < α₀ * ((L : ℝ) ^ j)⁻¹ ^ 2)
    (hD : ∀ j ≤ k, ∀ l : LatticeLink X ι, l.Meets e (Ω j : Set X) →
      ‖plaquetteDivergence e η U l‖ < α₀ * ((L : ℝ) ^ j)⁻¹ ^ 2 * ((L : ℝ) ^ j * η)⁻¹)
    (hS : ∀ j ≤ k, ∀ l : LatticeLink X ι, l.Meets e (Ω j : Set X) → ∀ ν b,
      ‖((pathHolonomy e U l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤
        α₀ * ((L : ℝ) ^ j)⁻¹ ^ 2) :
    U ∈ domainRegularSet e
        (current e (ContinuousLinearMap.id ℂ A) 1) L (fun _ ↦ α₀ * (1 + Fintype.card ι * α₀))
      (fun _ ↦ α₀ * (1 + Fintype.card ι * α₀)) Ω k R := by
  have hL0 : 0 < L := hL
  refine mem_domainRegularSet_of_forall fun j hj ↦ ?_
  set q : ℝ := ((L : ℝ) ^ j)⁻¹ with hq
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast hL)
  have hq0 : 0 < q := inv_pos.2 (lt_of_lt_of_le one_pos hL1)
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ hL1
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hdα : 0 ≤ (Fintype.card ι : ℝ) * α₀ := mul_nonneg hd hα₀
  refine ⟨fun p hpR hpj ↦ (hp j hj p ?_).trans_le ?_, fun l hlR hlj ↦ ?_⟩
  · rcases hpj with rfl | hpj
    · exact hpR.mono hR
    · exact hpj
  · have : α₀ * q ^ 2 ≤ α₀ * (1 + Fintype.card ι * α₀) * q ^ 2 := by
      have h1 : α₀ ≤ α₀ * (1 + Fintype.card ι * α₀) := by nlinarith
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg q)
    exact this
  · have hl : l.Meets e (Ω j : Set X) := by
      rcases hlj with rfl | hlj
      · exact hlR.mono hR
      · exact hlj
    refine (norm_current_levelSpacing_lt_iff hL0 e _ hη _ j U l).2 ?_
    have hb := norm_plaquetteDivergence_sub_le e hη U l (hS j hj l hl)
    have hDl := hD j hj l hl
    rw [show ((L : ℝ) ^ j * η)⁻¹ = q * η⁻¹ by rw [mul_inv]] at hDl ⊢
    set J := current e (ContinuousLinearMap.id ℂ A) η U l
    set D := plaquetteDivergence e η U l
    have hIJ : ‖I • (η ^ 2 • J)‖ = η ^ 2 * ‖J‖ := by
      rw [norm_smul, Complex.norm_I, one_mul, norm_smul, Real.norm_of_nonneg (by positivity)]
    have htri : η ^ 2 * ‖J‖ ≤ ‖D‖ + η⁻¹ * (Fintype.card ι * (α₀ * q ^ 2) ^ 2) := by
      rw [← hIJ]
      have := norm_sub_le D (D - I • (η ^ 2 • J))
      rw [sub_sub_cancel] at this
      linarith
    -- the scales
    have hηi : 0 < η⁻¹ := inv_pos.2 hη
    have key : η⁻¹ * (Fintype.card ι * (α₀ * q ^ 2) ^ 2) ≤
        Fintype.card ι * α₀ * (α₀ * q ^ 2 * (q * η⁻¹)) := by
      have hq3 : q ^ 4 ≤ q ^ 3 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
      have : η⁻¹ * (Fintype.card ι * (α₀ * q ^ 2) ^ 2) =
          (Fintype.card ι * α₀ ^ 2 * η⁻¹) * q ^ 4 := by ring
      rw [this]
      have h2 : (Fintype.card ι * α₀ ^ 2 * η⁻¹) * q ^ 4 ≤ (Fintype.card ι * α₀ ^ 2 * η⁻¹) * q ^ 3 :=
        mul_le_mul_of_nonneg_left hq3 (by positivity)
      linarith [show (Fintype.card ι * α₀ ^ 2 * η⁻¹) * q ^ 3 =
        Fintype.card ι * α₀ * (α₀ * q ^ 2 * (q * η⁻¹)) by ring]
    have hlt : η ^ 2 * ‖J‖ < α₀ * (1 + Fintype.card ι * α₀) * (q * η⁻¹) ^ 3 * η ^ 2 := by
      have e₂ : α₀ * (1 + Fintype.card ι * α₀) * (q * η⁻¹) ^ 3 * η ^ 2 =
          α₀ * q ^ 2 * (q * η⁻¹) + Fintype.card ι * α₀ * (α₀ * q ^ 2 * (q * η⁻¹)) := by
        field_simp
      rw [e₂]
      linarith
    have hη2 : 0 < η ^ 2 := by positivity
    nlinarith

/-- **The class with the current is in the class with `D⋆ ∂U`** (CMP 99 (1985), 75, (1.9)): in
`𝔘_k({Ω_j}, α₀)` with the current on a region `R`, `‖D⋆ ∂U‖ < α₀ (1 + d α₀) L^{-2j} (L^j η)⁻¹` on
the links meeting `R` and `Ω_j` (the link's layer is at least `j`). -/
theorem norm_plaquetteDivergence_lt_of_mem_domainRegularSet [DecidableEq X] {η : ℝ}
    (hη : 0 < η) {L k : ℕ} (hL : 1 ≤ L) {Ω : ℕ → Finset X} {R : Set X} {α₀ : ℝ}
    {U : LatticeLink X ι → unitary A}
    (hU : U ∈ domainRegularSet e
        (current e (ContinuousLinearMap.id ℂ A) 1) L (fun _ ↦ α₀) (fun _ ↦ α₀) Ω k R)
    (hS : ∀ j ≤ k, ∀ l : LatticeLink X ι, l.Meets e (Ω j : Set X) → ∀ ν b,
      ‖((pathHolonomy e U l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤
        α₀ * ((L : ℝ) ^ j)⁻¹ ^ 2)
    {j : ℕ} (hj : j ≤ k) {l : LatticeLink X ι} (hlR : l.Meets e R)
    (hl : l.Meets e (Ω j : Set X)) :
    ‖plaquetteDivergence e η U l‖ <
      α₀ * (1 + Fintype.card ι * α₀) * ((L : ℝ) ^ j)⁻¹ ^ 2 * ((L : ℝ) ^ j * η)⁻¹ := by
  set q : ℝ := ((L : ℝ) ^ j)⁻¹ with hq
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast hL)
  have hq0 : 0 < q := inv_pos.2 (lt_of_lt_of_le one_pos hL1)
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ hL1
  have hb := norm_plaquetteDivergence_sub_le e hη U l (hS j hj l hl)
  have hL0 : 0 < L := hL
  have hα₀ : 0 ≤ α₀ := by
    by_contra h
    have h1 := (norm_nonneg _).trans_lt (hU.2 l hlR)
    have h2 : 0 < levelSpacing L (linkLayer e k Ω l) ^ 3 := pow_pos (levelSpacing_pos hL0 _) 3
    simp only at h1
    nlinarith
  have hJ := (norm_current_levelSpacing_lt_iff hL0 e _ hη α₀ j U l).1
    ((hU.2 l hlR).trans_le
      (antitone_const_mul_levelSpacing_pow hL hα₀ 3 (le_linkLayer_of_mem e hj hl)))
  rw [show ((L : ℝ) ^ j * η)⁻¹ = q * η⁻¹ by rw [mul_inv]] at hJ ⊢
  set J := current e (ContinuousLinearMap.id ℂ A) η U l
  set D := plaquetteDivergence e η U l
  have hIJ : ‖I • (η ^ 2 • J)‖ = η ^ 2 * ‖J‖ := by
    rw [norm_smul, Complex.norm_I, one_mul, norm_smul, Real.norm_of_nonneg (by positivity)]
  have htri : ‖D‖ ≤ η ^ 2 * ‖J‖ + η⁻¹ * (Fintype.card ι * (α₀ * q ^ 2) ^ 2) := by
    rw [← hIJ]
    have := norm_add_le (D - I • (η ^ 2 • J)) (I • (η ^ 2 • J))
    rw [sub_add_cancel] at this
    linarith
  have hηi : 0 < η⁻¹ := inv_pos.2 hη
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have key : η⁻¹ * (Fintype.card ι * (α₀ * q ^ 2) ^ 2) ≤
      Fintype.card ι * α₀ * (α₀ * q ^ 2 * (q * η⁻¹)) := by
    have hq3 : q ^ 4 ≤ q ^ 3 := pow_le_pow_of_le_one hq0.le hq1 (by norm_num)
    have h2 : (Fintype.card ι * α₀ ^ 2 * η⁻¹) * q ^ 4 ≤ (Fintype.card ι * α₀ ^ 2 * η⁻¹) * q ^ 3 :=
      mul_le_mul_of_nonneg_left hq3 (by positivity)
    have e₁ : η⁻¹ * (Fintype.card ι * (α₀ * q ^ 2) ^ 2) =
        (Fintype.card ι * α₀ ^ 2 * η⁻¹) * q ^ 4 := by ring
    have e₂ : (Fintype.card ι * α₀ ^ 2 * η⁻¹) * q ^ 3 =
        Fintype.card ι * α₀ * (α₀ * q ^ 2 * (q * η⁻¹)) := by ring
    linarith
  have hη2 : 0 < η ^ 2 := by positivity
  have hJ' : η ^ 2 * ‖J‖ < α₀ * q ^ 2 * (q * η⁻¹) := by
    have := mul_lt_mul_of_pos_left hJ hη2
    have e₃ : η ^ 2 * (α₀ * (q * η⁻¹) ^ 3) = α₀ * q ^ 2 * (q * η⁻¹) := by
      field_simp
    linarith
  have e₄ : α₀ * (1 + Fintype.card ι * α₀) * q ^ 2 * (q * η⁻¹) =
      α₀ * q ^ 2 * (q * η⁻¹) + Fintype.card ι * α₀ * (α₀ * q ^ 2 * (q * η⁻¹)) := by ring
  linarith

end Divergence

end LatticeGauge
